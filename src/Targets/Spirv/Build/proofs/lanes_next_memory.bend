# The memory of a lane at its next call
# =====================================
#
# The walk of ./lanes_walk_turn.bend knows the memory in the buffers of the walk; the lane has the slice of the state. What is shown and the notes (ps) may have got words of others since, which the state says (m1); the lane's own places
# (os) have the words of the walk, with what it noted (m2). Mem is one memory with both, and the buffer has all its words.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/arr_dir.bend as Ad
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as Ar
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Link/proofs/rel.bend as Lr
import ../../Model/shared/memory.bend as Mm
import ./lanes_apart.bend as Ap
import ./lanes_back_state.bend as Bs
import ./lanes_first_step.bend as Fs
import ./lanes_gather.bend as Ga
import ./lanes_ground.bend as Gm
import ./lanes_holds.bend as H
import ./lanes_mixed.bend as Mx
import ./lanes_next_frames.bend as Nf
import ./lanes_now.bend as N
import ./lanes_records_stay.bend as Rs
import ./lanes_rest.bend as Re
import ./lanes_rest_cells_told.bend as Td
import ./lanes_sees.bend as Se
import ./lanes_state.bend as S
import ./lanes_watch.bend as Wa
import ./lanes_words.bend as Lw

def T(+q: Nat) -> Nat:
  Q.times2(13n, q)

def Mixed(+ps: H.Spots(), +m1: H.Mem(), +m2: H.Mem()) -> H.Mem():
  Mx.Mix(ps, m1, m2)

# q: the pages of the buffer
def Mem(+q: Nat, +ps: H.Spots(), +os: H.Spots(), +m1: H.Mem(), +m2: H.Mem()) -> H.Mem():
  Ga.Whole(q, Mixed(ps, m1, m2), Ap.app(ps, os))

# where the places are
def Lie(+q: Nat, +ps: H.Spots(), +os: H.Spots()) -> Data:
  Gc.And(Gc.And(Ap.Within(ps, 2n, T(q)), Ap.Within(os, 2n, T(q))), Ap.Apart(os, ps))

def chain(ps: H.Spots(), +a: H.Mem(), +b: H.Mem(), +c: H.Mem(), h: Hp.Spots.same(ps, a, b), g: Hp.Spots.same(ps, b, c)) -> Hp.Spots.same(ps, a, c):
  match ps h g:
    case Nil{} _ _:
      Unit{}
    case Con{Gc.Spot{+a0, +n}, +rest} Tuple{x, r} Tuple{y, t}:
      (Equal.trans(H.Mem(), Hp.Mem.words(n, c, a0), Hp.Mem.words(n, b, a0), Hp.Mem.words(n, a, a0), y, x), chain(rest, a, b, c, r, t))

def had.right(ps: H.Spots(), +os: H.Spots(), +rs: H.Spots(), h: Re.All.had(rs, os)) -> Re.All.had(rs, Ap.app(ps, os)):
  match ps:
    case Nil{}:
      h
    case Con{+x, +rest}:
      Fs.had.con(rs, Ap.app(rest, os), x, had.right(rest, os, rs, h))

def mixed.open(+ps: H.Spots(), +m1: H.Mem(), +m2: H.Mem()) -> Hp.Spots.same(ps, m1, Mixed(ps, m1, m2)):
  Rs.same(ps, Mixed(ps, m1, m2), m1, Mx.stay(ps, m1)(m2))

def mixed.own(+ps: H.Spots(), +os: H.Spots(), +m1: H.Mem(), +m2: H.Mem(), ap: Ap.Apart(os, ps)) -> Hp.Spots.same(os, m2, Mixed(ps, m1, m2)):
  Ap.puts.spots(os, Mx.Copies(ps, m1), m2, ps, ap, Mx.in.copies(ps, m1))

# LEMMA: what is shown and the notes are as in the state
def open(+q: Nat, +ps: H.Spots(), +os: H.Spots(), +m1: H.Mem(), +m2: H.Mem(), l: Lie(q, ps, os)) -> Hp.Spots.same(ps, m1, Mem(q, ps, os, m1, m2)):
  ((a, _), _) = l
  chain(ps, m1, Mixed(ps, m1, m2), Mem(q, ps, os, m1, m2), mixed.open(ps, m1, m2), Ga.same(ps, q, Mixed(ps, m1, m2), Ap.app(ps, os), Fs.had.app(ps, os), a))

# LEMMA: the own places are as in the walk
def own(+q: Nat, +ps: H.Spots(), +os: H.Spots(), +m1: H.Mem(), +m2: H.Mem(), l: Lie(q, ps, os)) -> Hp.Spots.same(os, m2, Mem(q, ps, os, m1, m2)):
  ((_, b), ap) = l
  chain(os, m2, Mixed(ps, m1, m2), Mem(q, ps, os, m1, m2), mixed.own(ps, os, m1, m2, ap), Ga.same(os, q, Mixed(ps, m1, m2), Ap.app(ps, os), had.right(ps, os, os, Fs.had.self(os)), b))

def low(ps: H.Spots(), +hi: Nat, h: Ap.Within(ps, 2n, hi)) -> Ap.Within(ps, 0n, hi):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{Tuple{_, r}, t}:
      ((K.le.of_zero(a), r), low(rest, hi, t))

# LEMMA: the buffer has all its words
def words(+q: Nat, +ps: H.Spots(), +os: H.Spots(), +m1: H.Mem(), +m2: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), l: Lie(q, ps, os), a: Se.Spots.told(ps, n, ms, m1, v), b: Se.Spots.told(os, n, ms, m2, v)) -> Lw.Words(Mem(q, ps, os, m1, m2), n, ms, v, 1, 0n):
  ((i, j), ap) = l
  +x = Mixed(ps, m1, m2)
  Ga.whole(q, x, Ap.app(ps, os), n, ms, v, fq, pg, Td.told.app(ps, os, n, ms, x, v,
    Bs.spots.mem(ps, n, ms, m1, x, v, q, fq, pg, Bs.ends.of(ps, q, low(ps, T(q), i)), mixed.open(ps, m1, m2), a),
    Bs.spots.mem(os, n, ms, m2, x, v, q, fq, pg, Bs.ends.of(os, q, low(os, T(q), j)), mixed.own(ps, os, m1, m2, ap), b)))

# The arrays
# ----------

# the word 1 is before all places
def misses(ps: H.Spots(), +hi: Nat, h: Ap.Within(ps, 2n, hi)) -> Hp.Spots.apart(ps, 1n, 1n):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{Tuple{x, _}, t}:
      (Inl{x}, misses(rest, hi, t))

def one(+x: Nt.Wd, +y: Nt.Wd, h: {Con{x, Nil{}} == Con{y, Nil{}} : H.Mem()}) -> {x == y : Nt.Wd}:
  Equal.cong(H.Mem(), Nt.Wd, xs => Nt.Mem.get(xs, 0n), Con{x, Nil{}}, Con{y, Nil{}}, h)

def fst(-A: Data, -B: Data, h: Gc.And(A, B)) -> A:
  (a, _) = h
  a

def snd(-A: Data, -B: Data, h: Gc.And(A, B)) -> B:
  (_, b) = h
  b

# LEMMA: the word of the arrays says the arrays that it said
def flat(+q: Nat, +ps: H.Spots(), +os: H.Spots(), +m1: H.Mem(), +m2: H.Mem(), +two: Gc.Le(2n, T(q)), l: Lie(q, ps, os)) -> {Nt.Mem.get(Mem(q, ps, os, m1, m2), Nt.Flat.at()) == Ga.Arr(Nt.Mem.get(m2, Nt.Flat.at())) : Nt.Wd}:
  ((i, _), _) = l
  +x = Mixed(ps, m1, m2)
  +e = {one(Nt.Mem.get(x, 1n), Nt.Mem.get(m2, 1n), fst({Hp.Mem.words(1n, x, 1n) == Hp.Mem.words(1n, m2, 1n) : H.Mem()}, Unit,
    Ap.puts.spots([Gc.Spot{1n, 1n}], Mx.Copies(ps, m1), m2, ps, (misses(ps, T(q), i), Unit{}), Mx.in.copies(ps, m1)))) : {Nt.Mem.get(x, 1n) == Nt.Mem.get(m2, 1n) : Nt.Wd}}
  %e : {Nt.Mem.get(Mem(q, ps, os, m1, m2), 1n) == Ga.Arr(_) : Nt.Wd}
  Ga.at(q, x, Ap.app(ps, os), 1n, two)

def flats.of(+m: H.Mem(), +k: H.Mem(), +max: Nat, +e: {Nt.Mem.get(k, Nt.Flat.at()) == Ga.Arr(Nt.Mem.get(m, Nt.Flat.at())) : Nt.Wd}, h: Ah.Flats(m, max)) -> Ah.Flats(k, max):
  (+ds, d) = h
  (ds, (%Equal.sym(Nt.Wd, Nt.Mem.get(k, Nt.Flat.at()), Ga.Arr(Nt.Mem.get(m, Nt.Flat.at())), e) : Ar.Flat.is(_, ds, max); d))

# LEMMA: so a tree with arrays is there still
def grows(+m: H.Mem(), +k: H.Mem(), +e: {Nt.Mem.get(k, Nt.Flat.at()) == Ga.Arr(Nt.Mem.get(m, Nt.Flat.at())) : Nt.Wd}, h: Ah.Flats(m, N.Pages.most())) -> Ah.Grows(m, k):
  (+ds, +d) = h
  +le = K.le.refl(N.Pages.most())
  Ah.grows.of(m, k, ds, Ah.dir.in(m, ds, N.Pages.most(), le, d), (ds, (Ah.dir.in(k, ds, N.Pages.most(), le, (%Equal.sym(Nt.Wd, Nt.Mem.get(k, Nt.Flat.at()), Ga.Arr(Nt.Mem.get(m, Nt.Flat.at())), e) : Ar.Flat.is(_, ds, N.Pages.most()); d)), Ad.after.refl(ds))))

# What the lane holds
# -------------------

def left(ps: H.Spots(), +qs: H.Spots(), +m: H.Mem(), +k: H.Mem(), h: Hp.Spots.same(Ap.app(ps, qs), m, k)) -> Hp.Spots.same(ps, m, k):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{x, t}:
      (x, left(rest, qs, m, k, t))

def back(+ps: H.Spots(), +m: H.Mem(), +k: H.Mem(), h: Hp.Spots.same(ps, m, k)) -> Hp.Spots.same(ps, k, m):
  Rs.same(ps, m, k, Mx.back(ps, m, k, h))

# of the shown cells the lane knows some
def known(+ks: H.Spots(), +shown: H.Spots(), +notes: H.Spots(), +m: H.Mem(), +k: H.Mem(), o: Hp.Spots.more(ks, shown), h: Hp.Spots.same(Ap.app(shown, notes), m, k)) -> Hp.Spots.same(ks, m, k):
  (+js, +e) = o
  Se.same.end(js, ks, m, k, (%e : Hp.Spots.same(_, m, k); left(shown, notes, m, k, h)))

# the cells of the lane are in its places. m0: the memory of the walk, m2: with the notes
def cells.same(+y: Rt.Layout, s: S.Space, +m0: H.Mem(), +m2: H.Mem(), +k: H.Mem(), +fit: S.Space.fit(y, s), +ar: Ap.Apart(Wa.Room(y, s), Wa.Area(s)), +vs: List<&2, S.Put>, +e: {m2 == S.Puts.on(vs, m0) : H.Mem()}, +vi: S.Puts.in(vs, Wa.Area(s)), h: Hp.Spots.same(S.Space.spans(y, s), m2, k)) -> Nf.Sames(m0, k, S.Space.lay(s)):
  match s h:
    case S.Space{+start, +lim, +base, +old, +r, S.Lay{+new, +olds}} Tuple{_, Tuple{+a, Tuple{+b, _}}}:
      +s0 = {S.Space{start, lim, base, old, r, S.Lay{new, olds}} : S.Space}
      +w = Ap.inside(y, s0, fit)
      +p = Wa.cells(y, s0, fit, ar)
      +n1 = {(%Equal.sym(H.Mem(), m2, S.Puts.on(vs, m0), e) : Hp.Spots.same(new, m0, _); Ap.puts.spots(new, vs, m0, Wa.Area(s0), fst(Ap.Apart(new, Wa.Area(s0)), Ap.Apart(olds, Wa.Area(s0)), p), vi)) : Hp.Spots.same(new, m0, m2)}
      +o1 = {(%Equal.sym(H.Mem(), m2, S.Puts.on(vs, m0), e) : Hp.Spots.same(olds, m0, _); Ap.puts.spots(olds, vs, m0, Wa.Area(s0), snd(Ap.Apart(new, Wa.Area(s0)), Ap.Apart(olds, Wa.Area(s0)), p), vi)) : Hp.Spots.same(olds, m0, m2)}
      (chain(new, m0, m2, k, n1, Gm.spots.same(new, m2, k, start, Ap.Space.near(y, s0), a, fst(Ap.Within(new, start, Ap.Space.near(y, s0)), Ap.Within(olds, old, Ap.Space.end(s0)), w))),
        chain(olds, m0, m2, k, o1, Gm.spots.same(olds, m2, k, old, Ap.Space.end(s0), b, snd(Ap.Within(new, start, Ap.Space.near(y, s0)), Ap.Within(olds, old, Ap.Space.end(s0)), w))))

def keeps.of(y: S.Lay, +ks: H.Spots(), +shown: H.Spots(), +m0: H.Mem(), +k: H.Mem(), q: Nf.Sames(m0, k, y), +bo: {Hp.Mem.words(2n, k, 2n) == Hp.Mem.words(2n, m0, 2n) : H.Mem()}, ss: Hp.Spots.same(ks, m0, k), mo: Hp.Spots.more(ks, shown)) -> H.Keeps(m0, y, ks, k, y, shown):
  match y q:
    case S.Lay{+new, +old} Tuple{a, b}:
      ((a, (b, ((Nil{}, {==}), ((Nil{}, {==}), bo)))), (ss, mo))

# WHERE THE LANE STANDS, as the state says it. m1: the memory of the state, m0: that of the walk at the call, which knows the shown cells ks; vs: what the lane noted
def Stood(+q: Nat, +y: Rt.Layout, +s: S.Space, +ks: H.Spots(), +shown: H.Spots(), +notes: H.Spots(), +m1: H.Mem(), +m0: H.Mem(), +vs: List<&2, S.Put>) -> Data:
  Gc.And(Gc.And(S.Space.fit(y, s), Ap.Apart(Wa.Room(y, s), Wa.Area(s))), Gc.And(Gc.And(S.Puts.in(vs, Wa.Area(s)), Hp.Spots.apart(Wa.Area(s), 0n, 4n)), Gc.And(Lie(q, Con{Se.Bottom(), Ap.app(shown, notes)}, S.Space.spans(y, s)), Gc.And(Hp.Spots.same(Con{Se.Bottom(), ks}, m1, m0), Hp.Spots.more(ks, shown)))))

def Open(+shown: H.Spots(), +notes: H.Spots()) -> H.Spots():
  Con{Se.Bottom(), Ap.app(shown, notes)}

# the memory
def Now(+q: Nat, +y: Rt.Layout, +s: S.Space, +shown: H.Spots(), +notes: H.Spots(), +m1: H.Mem(), +m0: H.Mem(), +vs: List<&2, S.Put>) -> H.Mem():
  Mem(q, Open(shown, notes), S.Space.spans(y, s), m1, S.Puts.on(vs, m0))

# what the walk held in m0, the lane holds in k
def Kept(+m0: H.Mem(), +k: H.Mem(), +y: S.Lay, +ks: H.Spots(), +shown: H.Spots()) -> Data:
  Gc.And(Gc.And(Nf.Sames(m0, k, y), Hp.Spots.same(ks, m0, k)), H.Keeps(m0, y, ks, k, y, shown))

# LEMMA
def kept(+q: Nat, +y: Rt.Layout, +s: S.Space, +ks: H.Spots(), +shown: H.Spots(), +notes: H.Spots(), +m1: H.Mem(), +m0: H.Mem(), +vs: List<&2, S.Put>, h: Stood(q, y, s, ks, shown, notes, m1, m0, vs)) -> Kept(m0, Now(q, y, s, shown, notes, m1, m0, vs), S.Space.lay(s), ks, shown):
  match h:
    case Tuple{Tuple{+fit, +ar}, Tuple{Tuple{+vi, _}, Tuple{+l, Tuple{Tuple{+b0, +k0}, +mo}}}}:
      +m2 = S.Puts.on(vs, m0)
      +ps = Open(shown, notes)
      +os = S.Space.spans(y, s)
      +k = Mem(q, ps, os, m1, m2)
      +o = {open(q, ps, os, m1, m2, l) : Hp.Spots.same(ps, m1, k)}
      +b1 = {fst({Hp.Mem.words(2n, k, 2n) == Hp.Mem.words(2n, m1, 2n) : H.Mem()}, Hp.Spots.same(Ap.app(shown, notes), m1, k), o) : {Hp.Mem.words(2n, k, 2n) == Hp.Mem.words(2n, m1, 2n) : H.Mem()}}
      +kk = {known(ks, shown, notes, m1, k, mo, snd({Hp.Mem.words(2n, k, 2n) == Hp.Mem.words(2n, m1, 2n) : H.Mem()}, Hp.Spots.same(Ap.app(shown, notes), m1, k), o)) : Hp.Spots.same(ks, m1, k)}
      +ss = {chain(ks, m0, m1, k, back(ks, m1, m0, k0), kk) : Hp.Spots.same(ks, m0, k)}
      +bo = {Equal.trans(H.Mem(), Hp.Mem.words(2n, k, 2n), Hp.Mem.words(2n, m1, 2n), Hp.Mem.words(2n, m0, 2n), b1, Equal.sym(H.Mem(), Hp.Mem.words(2n, m0, 2n), Hp.Mem.words(2n, m1, 2n), b0)) : {Hp.Mem.words(2n, k, 2n) == Hp.Mem.words(2n, m0, 2n) : H.Mem()}}
      +sa = cells.same(y, s, m0, m2, k, fit, ar, vs, {==}, vi, own(q, ps, os, m1, m2, l))
      ((sa, ss), keeps.of(S.Space.lay(s), ks, shown, m0, k, sa, bo, ss, mo))

# LEMMA: the arrays of the walk
def arrays(+q: Nat, +y: Rt.Layout, +s: S.Space, +ks: H.Spots(), +shown: H.Spots(), +notes: H.Spots(), +m1: H.Mem(), +m0: H.Mem(), +vs: List<&2, S.Put>, +two: Gc.Le(2n, T(q)), h: Stood(q, y, s, ks, shown, notes, m1, m0, vs)) ->
  {Nt.Mem.get(Now(q, y, s, shown, notes, m1, m0, vs), Nt.Flat.at()) == Ga.Arr(Nt.Mem.get(m0, Nt.Flat.at())) : Nt.Wd}:
  match h:
    case Tuple{_, Tuple{Tuple{+vi, +lo}, Tuple{+l, _}}}:
      +m2 = S.Puts.on(vs, m0)
      +e = {one(Nt.Mem.get(m2, 1n), Nt.Mem.get(m0, 1n), fst({Hp.Mem.words(1n, m2, 1n) == Hp.Mem.words(1n, m0, 1n) : H.Mem()}, Unit,
        Ap.puts.spots([Gc.Spot{1n, 1n}], vs, m0, Wa.Area(s), (Ap.one.within(0n, 4n, 4n, 1n, 1n, Wa.Area(s), {==}, {==}, {==}, lo), Unit{}), vi))) : {Nt.Mem.get(m2, 1n) == Nt.Mem.get(m0, 1n) : Nt.Wd}}
      %e : {Nt.Mem.get(Now(q, y, s, shown, notes, m1, m0, vs), 1n) == Ga.Arr(_) : Nt.Wd}
      flat(q, Open(shown, notes), S.Space.spans(y, s), m1, m2, two, l)
