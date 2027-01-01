# What a lane sees of the others, and the memory of the state
# ===========================================================
#
# The memory m that a lane sees at a call has all words of the buffer. That of the state has those of each lane as they were at its call. So of the places of another lane nothing ties the two: a pass in the call writes there, and leaves the
# cells of the state. They are the same at the places where more than one lane looks (Open of ./lanes_sees.bend). LEMMA back: a turn that gives cells from m gives some from the memory of the state too, which take its words at the places of the others (Mix).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ssp
import ../../Model/shared/memory.bend as Mm
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_sees.bend as Se
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_shows_next.bend as Nx
import ./lanes_next_call.bend as Nc
import ./lanes_enter_step.bend as Es
import ./lanes_records_stay.bend as Rs
import ./lanes_lane_call.bend as Lc

# The writes that give the words of m0
# ------------------------------------

def Copy(n: Nat, +m0: H.Mem(), +a: Nat, us: List<&2, S.Put>) -> List<&2, S.Put>:
  match n:
    case 0n:
      us
    case 1n+p:
      Con{S.Put{a, Nt.Mem.get(m0, a)}, Copy(p, m0, 1n+a, us)}

def Copies(ps: H.Spots(), +m0: H.Mem()) -> List<&2, S.Put>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{Gc.Spot{+a, +n}, rest}:
      Copy(n, m0, a, Copies(rest, m0))

# each of them gives a word of m0
def True.all(us: List<&2, S.Put>, +m0: H.Mem()) -> Data:
  match us:
    case Nil{}:
      Unit
    case Con{S.Put{+a, +w}, rest}:
      Gc.And({w == Nt.Mem.get(m0, a) : Nt.Wd}, True.all(rest, m0))

def true.copy(n: Nat, +m0: H.Mem(), +a: Nat, +us: List<&2, S.Put>, h: True.all(us, m0)) -> True.all(Copy(n, m0, a, us), m0):
  match n:
    case 0n:
      h
    case 1n+p:
      ({==}, true.copy(p, m0, 1n+a, us, h))

def true.copies(ps: H.Spots(), +m0: H.Mem()) -> True.all(Copies(ps, m0), m0):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest}:
      true.copy(n, m0, a, Copies(rest, m0), true.copies(rest, m0))

def set.keeps(b: Bool, +m: H.Mem(), +m0: H.Mem(), +a: Nat, +w: Nt.Wd, +x: Nat, +e: {Nat.is_eq(a, x) == b : Bool}, +ew: {w == Nt.Mem.get(m0, a) : Nt.Wd}, h: {Nt.Mem.get(m, x) == Nt.Mem.get(m0, x) : Nt.Wd}) -> {Nt.Mem.get(Nt.Wds.set(m, a, w), x) == Nt.Mem.get(m0, x) : Nt.Wd}:
  match b:
    case True{}:
      %K.eq.nat(a, x, e) : {Nt.Mem.get(Nt.Wds.set(m, a, w), _) == Nt.Mem.get(m0, _) : Nt.Wd}
      Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Wds.set(m, a, w), a), w, Nt.Mem.get(m0, a), M.get.same(m, a, w), ew)
    case False{}:
      Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Wds.set(m, a, w), x), Nt.Mem.get(m, x), Nt.Mem.get(m0, x), M.get.other(m, a, x, w, e), h)

# a word that is that of m0 stays so
def keeps(us: List<&2, S.Put>, +m: H.Mem(), +m0: H.Mem(), +x: Nat, t: True.all(us, m0), +h: {Nt.Mem.get(m, x) == Nt.Mem.get(m0, x) : Nt.Wd}) -> {Nt.Mem.get(S.Puts.on(us, m), x) == Nt.Mem.get(m0, x) : Nt.Wd}:
  match us t:
    case Nil{} _:
      h
    case Con{S.Put{+a, +w}, rest} Tuple{+e, r}:
      keeps(rest, Nt.Wds.set(m, a, w), m0, x, r, set.keeps(Nat.is_eq(a, x), m, m0, a, w, x, {==}, e, h))

def words(n: Nat, +m: H.Mem(), +m0: H.Mem(), +a: Nat, +us: List<&2, S.Put>, +t: True.all(us, m0)) -> {Hp.Mem.words(n, S.Puts.on(Copy(n, m0, a, us), m), a) == Hp.Mem.words(n, m0, a) : H.Mem()}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +w = Nt.Mem.get(m0, a)
      +k = S.Puts.on(Copy(p, m0, 1n+a, us), Nt.Wds.set(m, a, w))
      %Equal.sym(Nt.Wd, Nt.Mem.get(k, a), w, keeps(Copy(p, m0, 1n+a, us), Nt.Wds.set(m, a, w), m0, a, true.copy(p, m0, 1n+a, us, t), M.get.same(m, a, w))) : {Con{_, Hp.Mem.words(p, k, 1n+a)} == Con{w, Hp.Mem.words(p, m0, 1n+a)} : H.Mem()}
      %Equal.sym(H.Mem(), Hp.Mem.words(p, k, 1n+a), Hp.Mem.words(p, m0, 1n+a), words(p, Nt.Wds.set(m, a, w), m0, 1n+a, us, t)) : {Con{w, _} == Con{w, Hp.Mem.words(p, m0, 1n+a)} : H.Mem()}
      {==}

def first(n: Nat, +m: H.Mem(), +m0: H.Mem(), +a: Nat, +us: List<&2, S.Put>) -> Hp.Ex(H.Mem(), k => {S.Puts.on(Copy(n, m0, a, us), m) == S.Puts.on(us, k) : H.Mem()}):
  match n:
    case 0n:
      (m, {==})
    case 1n+p:
      first(p, Nt.Wds.set(m, a, Nt.Mem.get(m0, a)), m0, 1n+a, us)

def stay.rest(+ps: H.Spots(), +us: List<&2, S.Put>, +m0: H.Mem(), +z: H.Mem(), f: @+k: H.Mem() -> N.Stay(ps, S.Puts.on(us, k), m0), h: Hp.Ex(H.Mem(), k => {z == S.Puts.on(us, k) : H.Mem()})) -> N.Stay(ps, z, m0):
  (+k, +e) = h
  %Equal.sym(H.Mem(), z, S.Puts.on(us, k), e) : N.Stay(ps, _, m0)
  f(k)

# LEMMA
def stay(ps: H.Spots(), +m0: H.Mem()) -> @+m: H.Mem() -> N.Stay(ps, S.Puts.on(Copies(ps, m0), m), m0):
  match ps:
    case Nil{}:
      +m => Unit{}
    case Con{Gc.Spot{+a, +n}, +rest}:
      +m => (words(n, m, m0, a, Copies(rest, m0), true.copies(rest, m0)), stay.rest(rest, Copies(rest, m0), m0, S.Puts.on(Copy(n, m0, a, Copies(rest, m0)), m), stay(rest, m0), first(n, m, m0, a, Copies(rest, m0))))

# Where they are
# --------------

def in.copy(n: Nat, +m0: H.Mem(), +a: Nat, +us: List<&2, S.Put>, +x: Nat, +k: Nat, +rest: H.Spots(), +lo: Gc.Le(x, a), +hi: Gc.Le(Nat.add(n, a), Nat.add(k, x)), h: S.Puts.in(us, Con{Gc.Spot{x, k}, rest})) -> S.Puts.in(Copy(n, m0, a, us), Con{Gc.Spot{x, k}, rest}):
  match n:
    case 0n:
      h
    case 1n+(+p):
      (Inl{(lo, K.le.trans(1n+a, 1n+Nat.add(p, a), Nat.add(k, x), K.le.right(p, a), hi))}, in.copy(p, m0, 1n+a, us, x, k, rest, K.le.trans(x, a, 1n+a, lo, K.le.right(1n, a)), (%Equal.sym(Nat, Nat.add(p, 1n+a), 1n+Nat.add(p, a), K.add.succ(p, a)) : Gc.Le(_, Nat.add(k, x)); hi), h))

def in.more(us: List<&2, S.Put>, +x: Gc.Spot, +rest: H.Spots(), h: S.Puts.in(us, rest)) -> S.Puts.in(us, Con{x, rest}):
  match us x h:
    case Nil{} _ _:
      Unit{}
    case Con{S.Put{+a, _}, us2} Gc.Spot{+x0, +k} Tuple{b, t}:
      (Inr{b}, in.more(us2, Gc.Spot{x0, k}, rest, t))

def in.copies(ps: H.Spots(), +m0: H.Mem()) -> S.Puts.in(Copies(ps, m0), ps):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest}:
      in.copy(n, m0, a, Copies(rest, m0), a, n, rest, K.le.refl(a), K.le.refl(Nat.add(n, a)), in.more(Copies(rest, m0), Gc.Spot{a, n}, rest, in.copies(rest, m0)))

# The cells
# ---------

# m with the words that m0 has at the places of the other lanes
def Mix(+os: H.Spots(), +m0: H.Mem(), +m: H.Mem()) -> H.Mem():
  S.Puts.on(Copies(os, m0), m)

def Others(+l: Nat, +y: Rt.Layout, +ss: List<&2, S.Lane>) -> H.Spots():
  S.Spaces.spans(P.Lanes.less(ss, l), y)

# m0: the memory of the state
def Cells.mix(+l: Nat, +y: Rt.Layout, +m0: H.Mem(), ds: S.Cells) -> S.Cells:
  match ds:
    case S.Cells{+m, +shown, +notes, +ss}:
      S.Cells{Mix(Others(l, y, ss), m0, m), shown, notes, ss}

# what is shown and the notes are as in m
def Same(+os: H.Spots(), +m0: H.Mem(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots()) -> Data:
  Gc.And(Hp.Spots.same([Se.Bottom()], m, Mix(os, m0, m)), Gc.And(Hp.Spots.same(shown, m, Mix(os, m0, m)), Hp.Spots.same(notes, m, Mix(os, m0, m))))

def open(+l: Nat, +y: Rt.Layout, +m0: H.Mem(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss})) -> Same(Others(l, y, ss), m0, m, shown, notes):
  +all = S.Spaces.spans(ss, y)
  +os = Others(l, y, ss)
  +us = Copies(os, m0)
  +i = {in.copies(os, m0) : S.Puts.in(us, os)}
  +r = {Ap.are.app(shown, Ap.app(notes, all), Ap.places.are(y, m, shown, notes, ss, fine)) : Gc.And(S.Yes(S.Spots.are_apart(Ap.app(notes, all))), Ap.Apart(shown, Ap.app(notes, all)))}
  +r2 = {L.fst(S.Yes(S.Spots.are_apart(Ap.app(notes, all))), Ap.Apart(shown, Ap.app(notes, all)), r) : S.Yes(S.Spots.are_apart(Ap.app(notes, all)))}
  +q = {Ap.are.app(notes, all, r2) : Gc.And(S.Yes(S.Spots.are_apart(all)), Ap.Apart(notes, all))}
  +a = {P.less.apart(ss, l, y, shown, L.snd(Ap.Apart(shown, notes), Ap.Apart(shown, all), Ap.apart.right(shown, notes, all, L.snd(S.Yes(S.Spots.are_apart(Ap.app(notes, all))), Ap.Apart(shown, Ap.app(notes, all)), r)))) : Ap.Apart(shown, os)}
  +b = {P.less.apart(ss, l, y, notes, L.snd(S.Yes(S.Spots.are_apart(all)), Ap.Apart(notes, all), q)) : Ap.Apart(notes, os)}
  +l0 = {Ap.apart.app(shown, Ap.app(notes, all), 0n, 4n, Ap.places.low(y, m, shown, notes, ss, fine)) : Gc.And(Hp.Spots.apart(shown, 0n, 4n), Hp.Spots.apart(Ap.app(notes, all), 0n, 4n))}
  +l1 = {Ap.apart.app(notes, all, 0n, 4n, L.snd(Hp.Spots.apart(shown, 0n, 4n), Hp.Spots.apart(Ap.app(notes, all), 0n, 4n), l0)) : Gc.And(Hp.Spots.apart(notes, 0n, 4n), Hp.Spots.apart(all, 0n, 4n))}
  +lo = {Ap.one.within(0n, 4n, 4n, 2n, 2n, os, {==}, {==}, {==}, P.less.low(ss, l, y, L.snd(Hp.Spots.apart(notes, 0n, 4n), Hp.Spots.apart(all, 0n, 4n), l1))) : Hp.Spots.apart(os, 2n, 2n)}
  (Ap.puts.spots([Se.Bottom()], us, m, os, (lo, Unit{}), i), (Ap.puts.spots(shown, us, m, os, a, i), Ap.puts.spots(notes, us, m, os, b, i)))

# what is shown, the notes, and the places of the other lanes are as in m0. s: the space of the lane after its turn
def rest.of(+l: Nat, +y: Rt.Layout, +m0: H.Mem(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, o: Same(Others(l, y, ss), m0, m, shown, notes), w: Gc.And(N.Stay(Con{Se.Bottom(), shown}, m, m0), N.Stay(notes, m, m0))) ->
  Gc.And(N.Stay(Nx.Rest(y, shown, ss, l), Mix(Others(l, y, P.Lanes.put(ss, l, s)), m0, m), m0), N.Stay(notes, Mix(Others(l, y, P.Lanes.put(ss, l, s)), m0, m), m0)):
  ((+b1, _), (+a, +n)) = o
  (w1, w2) = w
  +os = Others(l, y, ss)
  +k = Mix(os, m0, m)
  %Equal.sym(List<&2, S.Lane>, P.Lanes.less(P.Lanes.put(ss, l, s), l), P.Lanes.less(ss, l), Es.put.less(ss, l, s)) : Gc.And(N.Stay(Nx.Rest(y, shown, ss, l), Mix(S.Spaces.spans(_, y), m0, m), m0), N.Stay(notes, Mix(S.Spaces.spans(_, y), m0, m), m0))
  (Nx.both(shown, os, k, m0, Nx.stay.trans(Con{Se.Bottom(), shown}, k, m, m0, (b1, Nx.stay.of(shown, m, k, a)), w1), stay(os, m0)(m)), Nx.stay.trans(notes, k, m, m0, Nx.stay.of(notes, m, k, n), w2))

# LEMMA next. fine: the cells before the turn with the memory of now; f2: those after it. new, olds: what the lane showed, ns: its notes
def next(+l: Nat, +y: Rt.Layout, +m0: H.Mem(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +new: H.Spots(), +olds: H.Spots(), +ns: H.Spots(), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), w: Gc.And(N.Stay(Con{Se.Bottom(), shown}, m, m0), N.Stay(notes, m, m0)),
  f2: S.Cells.fine(y, S.Cells{m, H.Show.of(S.Lay{new, olds}, shown), Ap.app(ns, notes), P.Lanes.put(ss, l, s)})) -> Nc.Cells.next(l, y, S.Cells{m0, shown, notes, ss}, Cells.mix(l, y, m0, S.Cells{m, H.Show.of(S.Lay{new, olds}, shown), Ap.app(ns, notes), P.Lanes.put(ss, l, s)})):
  Nx.next(l, y, m0, Mix(Others(l, y, P.Lanes.put(ss, l, s)), m0, m), shown, notes, ss, s, new, olds, ns, rest.of(l, y, m0, m, shown, notes, ss, s, open(l, y, m0, m, shown, notes, ss, fine), w), f2)

def back(ps: H.Spots(), +m: H.Mem(), +k: H.Mem(), h: Hp.Spots.same(ps, m, k)) -> N.Stay(ps, m, k):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{x, t}:
      (Equal.sym(H.Mem(), Hp.Mem.words(n, k, a), Hp.Mem.words(n, m, a), x), back(rest, m, k, t))

def at.start(g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +y: Rt.Layout, +m0: H.Mem(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +k: Nt.Wd, +x: S.Cpu, +u: Mm.Buffers, +v: Mm.Buffers, +sm: Hp.Spots.same(Con{Se.Bottom(), shown}, Mix(Others(l, y, ss), m0, m), m),
  h: Nc.At.start(g, l, own, e, es, xs, S.Cells{m, shown, notes, ss}, s, m, shown, k, x, u, v)) -> Nc.At.start(g, l, own, e, es, xs, Cells.mix(l, y, m0, S.Cells{m, shown, notes, ss}), s, m, shown, k, x, u, v):
  match g h:
    case N.Prog{_, _, _, _, _, _} Tuple{a, Tuple{b, Tuple{Tuple{Tuple{c, _}, cp}, d}}}:
      (a, (b, (((c, sm), cp), d)))

def start.of(+g: N.Prog, +ep: U32, +said: List<&2, Nat>, +y: Rt.Layout, +m0: H.Mem(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +bs: Mm.Buffers, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, o: Same(Others(l, y, ss), m0, m, shown, notes),
  h: Nc.Task.now(g, ep, said, S.Cells{m, shown, notes, ss}, bs, l, own, e, es)) -> Lc.Start.now(g, ep, said, Cells.mix(l, y, m0, S.Cells{m, shown, notes, ss}), bs, l, own, e, es):
  ((+b1, _), (+a, +n)) = o
  (+re, (+v, (vo, (ek, (ow, (+s, (sp, (+xs, (+w, (+x, (+u, at))))))))))) = h
  +k = Mix(Others(l, y, ss), m0, m)
  +b2 = {Equal.sym(H.Mem(), Hp.Mem.words(2n, k, 2n), Hp.Mem.words(2n, m, 2n), b1) : {Hp.Mem.words(2n, m, 2n) == Hp.Mem.words(2n, k, 2n) : H.Mem()}}
  +ka = {back(shown, m, k, a) : N.Stay(shown, m, k)}
  +kn = {back(notes, m, k, n) : N.Stay(notes, m, k)}
  (Rs.all(es, shown, notes, ss, ss, k, m, (b1, (Nx.stay.of(shown, m, k, a), Nx.stay.of(notes, m, k, n))), re),
    (v, (vo, (ek, (ow, (s, (sp, (m, ((b2, Nx.stay.app(shown, notes, m, k, ka, kn)), (xs, (w, (x, (u, at.start(g, l, own, e, es, xs, y, m0, m, shown, notes, ss, s, w, x, u, v, (b2, Rs.same(shown, m, k, ka)), at))))))))))))))

# LEMMA start. The task of the lane goes on in the cells of the state too
def start(+g: N.Prog, +ep: U32, +said: List<&2, Nat>, +y: Rt.Layout, +m0: H.Mem(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +bs: Mm.Buffers, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}),
  h: Nc.Task.now(g, ep, said, S.Cells{m, shown, notes, ss}, bs, l, own, e, es)) -> Lc.Start.now(g, ep, said, Cells.mix(l, y, m0, S.Cells{m, shown, notes, ss}), bs, l, own, e, es):
  start.of(g, ep, said, y, m0, m, shown, notes, ss, bs, l, own, e, es, open(l, y, m0, m, shown, notes, ss, fine), h)
