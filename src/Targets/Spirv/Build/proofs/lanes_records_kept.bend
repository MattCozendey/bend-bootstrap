# lanes: a new record changes no cell
# ===================================
#
# The records lie in the free memory of the lane: in its nursery behind its cells, or behind those in the room at the end of its old space. So what the lane holds and what is shown stays, and the memory with the records
# (./lanes_records_all.bend) is the one before after some writes at the notes.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_show.bend as Shw
import ./lanes_records.bend as Rs
import ./lanes_records_memory.bend as Rm
import ./lanes_records_all.bend as Ra

# Writes in the places of the lane
# --------------------------------

# LEMMA: writes at ls, which are in the places of the lane and none of its cells, change nothing that it holds
def keeps(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +s: S.Space, +e: Ap.Of(ss, l, s), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), +ls: H.Spots(), +c: P.Cover(ls, S.Space.spans(y, s)),
  an: Ap.Apart(Ap.Lay.new(S.Space.lay(s)), ls), ao: Ap.Apart(Ap.Lay.old(S.Space.lay(s)), ls), +vs: List<&2, S.Put>, +g: S.Puts.in(vs, ls)) -> H.Keeps(m, S.Space.lay(s), shown, S.Puts.on(vs, m), S.Space.lay(s), shown):
  +all = S.Spaces.spans(ss, y)
  +qs = S.Space.spans(y, s)
  +r = Ap.are.app(shown, Ap.app(notes, all), Ap.places.are(y, m, shown, notes, ss, fine))
  +ba = L.snd(Ap.Apart(shown, notes), Ap.Apart(shown, all), Ap.apart.right(shown, notes, all, L.snd(S.Yes(S.Spots.are_apart(Ap.app(notes, all))), Ap.Apart(shown, Ap.app(notes, all)), r)))
  +sh = Ap.apart.sym(ls, shown, P.cover.apart(ls, qs, shown, c, Ap.apart.sym(shown, qs, Ap.spans.of(ss, y, l, s, shown, e, ba))))
  +lo = Ap.places.low(y, m, shown, notes, ss, fine)
  +l1 = L.snd(Hp.Spots.apart(shown, 0n, 4n), Hp.Spots.apart(Ap.app(notes, all), 0n, 4n), Ap.apart.app(shown, Ap.app(notes, all), 0n, 4n, lo))
  +l2 = L.snd(Hp.Spots.apart(notes, 0n, 4n), Hp.Spots.apart(all, 0n, 4n), Ap.apart.app(notes, all, 0n, 4n, l1))
  +lw = {[Gc.Spot{0n, 4n}] : H.Spots()}
  +b = Ap.apart.sym(ls, lw, P.cover.apart(ls, qs, lw, c, Ap.apart.sym(lw, qs, Ap.spans.of(ss, y, l, s, lw, e, (l2, Unit{})))))
  Ap.keeps.of(m, S.Space.lay(s), shown, shown, ls, (an, ao), sh, Ap.one.within(0n, 4n, 4n, Rt.Bottom.frame(), 2n, ls, {==}, {==}, {==}, L.fst(Hp.Spots.apart(ls, 0n, 4n), Unit, b)), Kp.more.refl(shown), vs, g)

# The free memory of the lane
# ---------------------------

# from hp up to p
def Free(+hp: Nat, +p: Nat) -> H.Spots():
  [Shw.Sub(hp, p)]

# a lane in its nursery
def small(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +p: Nat,
  +e: Ap.Of(ss, l, S.Space{start, lim, base, old, Gc.Regs{hp, lim, from, to, top, full, end, next}, S.Lay{new, olds}}), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), +fn: Gc.Spots.fit(new, start, hp), +fo: Gc.Spots.aged(olds, old, top, Gc.Wd.place(from)), +te: Gc.Le(top, end), +hs: Gc.Le(hp, p), +near: Gc.Le(p, Shw.Near(y, lim)),
  own: P.Are(S.Space.spans(y, S.Space{start, lim, base, old, Gc.Regs{hp, lim, from, to, top, full, end, next}, S.Lay{new, olds}})), +vs: List<&2, S.Put>, +g: S.Puts.in(vs, Free(hp, p))) -> H.Keeps(m, S.Lay{new, olds}, shown, S.Puts.on(vs, m), S.Lay{new, olds}, shown):
  ((_, _), ((+xz, _), _)) = own
  +ls = Free(hp, p)
  +nr = Shw.Near(y, lim)
  +x = {[Shw.Sub(start, nr)] : H.Spots()}
  +z = {[Shw.Sub(old, end)] : H.Spots()}
  +sh = Ap.fit.le(new, start, hp, fn)
  +sp = K.le.trans(start, hp, p, sh, hs)
  +sn = K.le.trans(start, p, nr, sp, near)
  +wl = Shw.sub.within(hp, hp, p, K.le.refl(hp), hs)
  +w2 = Ap.within.up(ls, start, p, nr, near, Shw.within.low(ls, start, hp, p, sh, wl))
  +wo = Ap.within.up(olds, old, top, end, te, Ap.aged.within(olds, old, top, Gc.Wd.place(from), fo))
  +oe = K.le.trans(old, top, end, Ap.aged.le(olds, old, top, Gc.Wd.place(from), fo), te)
  keeps(y, m, shown, notes, ss, l, S.Space{start, lim, base, old, Gc.Regs{hp, lim, from, to, top, full, end, next}, S.Lay{new, olds}}, e, fine, ls,
    Shw.sub.cover(ls, start, nr, [Shw.Watch(base), Shw.Sub(start, nr), Shw.Sub(old, end)], w2, sn, Shw.in.second(Nat.sub(base, S.Watch.words()), S.Watch.words(), start, Nat.sub(nr, start), z)),
    Shw.side(new, ls, start, hp, p, Ap.fit.within(new, start, hp, fn), wl),
    Shw.cross(olds, ls, z, x, Shw.sub.cover(olds, old, end, z, wo, oe, Shw.in.first(old, Nat.sub(end, old), Nil{})), Shw.sub.cover(ls, start, nr, x, w2, sn, Shw.in.first(start, Nat.sub(nr, start), Nil{})), Ap.apart.sym(x, z, ((xz, Unit{}), Unit{}))), vs, g)

# a lane in a room at the end of its old space
def room(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +r: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), +p: Nat,
  +e: Ap.Of(ss, l, S.Space{start, lim, base, old, Gc.Regs{hp, r, from, to, top, full, end, next}, S.Lay{Nil{}, olds}}), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), +fo: Gc.Spots.aged(olds, old, hp, Gc.Wd.place(from)), +hs: Gc.Le(hp, p), +pe: Gc.Le(p, end),
  +vs: List<&2, S.Put>, +g: S.Puts.in(vs, Free(hp, p))) -> H.Keeps(m, S.Lay{Nil{}, olds}, shown, S.Puts.on(vs, m), S.Lay{Nil{}, olds}, shown):
  +ls = Free(hp, p)
  +nr = Shw.Near(y, lim)
  +oh = Ap.aged.le(olds, old, hp, Gc.Wd.place(from), fo)
  +oe = K.le.trans(old, p, end, K.le.trans(old, hp, p, oh, hs), pe)
  +wl = Shw.sub.within(hp, hp, p, K.le.refl(hp), hs)
  +w2 = Ap.within.up(ls, old, p, end, pe, Shw.within.low(ls, old, hp, p, oh, wl))
  keeps(y, m, shown, notes, ss, l, S.Space{start, lim, base, old, Gc.Regs{hp, r, from, to, top, full, end, next}, S.Lay{Nil{}, olds}}, e, fine, ls,
    Shw.sub.cover(ls, old, end, [Shw.Watch(base), Shw.Sub(start, nr), Shw.Sub(old, end)], w2, oe, Shw.in.third(Nat.sub(base, S.Watch.words()), S.Watch.words(), start, Nat.sub(nr, start), old, Nat.sub(end, old))),
    Unit{}, Shw.side(olds, ls, old, hp, p, Ap.aged.within(olds, old, hp, Gc.Wd.place(from), fo), wl), vs, g)

# The records as writes
# ---------------------

def One.puts(e: Rs.One, +a: Nat, +w: Nt.Wd) -> List<&2, S.Put>:
  match e:
    case Rs.One{True{}, True{}, _, _, _, _, _}:
      [S.Put{Nat.add(1n, a), Rm.Any()}, S.Put{Nat.add(3n, a), Rm.Any()}, S.Put{Nat.add(4n, a), Rm.Any()}, S.Put{Nat.add(5n, a), Rm.Any()}, S.Put{a, w}]
    case Rs.One{True{}, False{}, _, _, _, _, _}:
      Nil{}
    case Rs.One{False{}, _, _, _, _, _, _}:
      Nil{}

def All.puts(es: Rs.Ones(), +a: Nat, +b: Nat, +m0: H.Mem()) -> List<&2, S.Put>:
  match es:
    case Nil{}:
      Nil{}
    case Con{+e, rest}:
      List.append(&2, S.Put, One.puts(e, a, Nt.Mem.get(m0, b)), All.puts(rest, Rs.Next(e, a), 1n+b, m0))

def puts.two(vs: List<&2, S.Put>, +ws: List<&2, S.Put>, +m: H.Mem()) -> {S.Puts.on(List.append(&2, S.Put, vs, ws), m) == S.Puts.on(ws, S.Puts.on(vs, m)) : H.Mem()}:
  match vs:
    case Nil{}:
      {==}
    case Con{S.Put{+a, +w}, rest}:
      puts.two(rest, ws, Nt.Wds.set(m, a, w))

def one.is(e: Rs.One, +m: H.Mem(), +a: Nat, +w: Nt.Wd) -> {Ra.One.mem(e, m, a, w) == S.Puts.on(One.puts(e, a, w), m) : H.Mem()}:
  match e:
    case Rs.One{True{}, True{}, _, _, _, _, _}:
      {==}
    case Rs.One{True{}, False{}, _, _, _, _, _}:
      {==}
    case Rs.One{False{}, _, _, _, _, _, _}:
      {==}

# LEMMA: the memory with the records is the one before after these writes
def all.is(es: Rs.Ones(), +a: Nat, +b: Nat, +m0: H.Mem(), +m: H.Mem()) -> {Ra.All.mem(es, a, b, m0, m) == S.Puts.on(All.puts(es, a, b, m0), m) : H.Mem()}:
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      +w = Nt.Mem.get(m0, b)
      +vs = One.puts(e, a, w)
      +ws = All.puts(rest, Rs.Next(e, a), 1n+b, m0)
      %Equal.sym(H.Mem(), S.Puts.on(List.append(&2, S.Put, vs, ws), m), S.Puts.on(ws, S.Puts.on(vs, m)), puts.two(vs, ws, m)) : {Ra.All.mem(rest, Rs.Next(e, a), 1n+b, m0, Ra.One.mem(e, m, a, w)) == _ : H.Mem()}
      %one.is(e, m, a, w) : {Ra.All.mem(rest, Rs.Next(e, a), 1n+b, m0, Ra.One.mem(e, m, a, w)) == S.Puts.on(ws, _) : H.Mem()}
      all.is(rest, Rs.Next(e, a), 1n+b, m0, Ra.One.mem(e, m, a, w))

def next.le(e: Rs.One, +a: Nat) -> Gc.Le(a, Rs.Next(e, a)):
  match e:
    case Rs.One{True{}, True{}, _, _, _, _, _}:
      K.le.right(6n, a)
    case Rs.One{True{}, False{}, _, _, _, _, _}:
      K.le.refl(a)
    case Rs.One{False{}, _, _, _, _, _, _}:
      K.le.refl(a)

def end.le(es: Rs.Ones(), +a: Nat) -> Gc.Le(a, Rs.All.end(es, a)):
  match es:
    case Nil{}:
      K.le.refl(a)
    case Con{+e, +rest}:
      K.le.trans(a, Rs.Next(e, a), Rs.All.end(rest, Rs.Next(e, a)), next.le(e, a), end.le(rest, Rs.Next(e, a)))

# one word between hp and p
def in.free(+hp: Nat, +p: Nat, +x: Nat, +hs: Gc.Le(hp, p), +a: Gc.Le(hp, x), +b: Gc.Le(1n+x, p)) -> S.In(Free(hp, p), x, 1n):
  Inl{(a, (%K.add.comm(hp, Nat.sub(p, hp)) : Gc.Le(1n+x, _); %Equal.sym(Nat, Nat.add(hp, Nat.sub(p, hp)), p, K.le.sub(hp, p, hs)) : Gc.Le(1n+x, _); b))}

def word(+hp: Nat, +p: Nat, +a: Nat, +k: Nat, +hs: Gc.Le(hp, p), +h: Gc.Le(hp, a), +e: Gc.Le(Nat.add(6n, a), p), +l: Gc.Le(1n+k, 6n)) -> S.In(Free(hp, p), Nat.add(k, a), 1n):
  in.free(hp, p, Nat.add(k, a), hs, K.le.trans(hp, a, Nat.add(k, a), h, K.le.right(k, a)),
    Li.le([a, k, p], [Li.Two{Li.E.a{Li.E.k{6n}, Li.E.v{0n}}, Li.E.v{2n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{6n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Li.E.v{2n}, (e, (l, Unit{})), {==}))

def in.app(vs: List<&2, S.Put>, +ws: List<&2, S.Put>, +ls: H.Spots(), h: S.Puts.in(vs, ls), g: S.Puts.in(ws, ls)) -> S.Puts.in(List.append(&2, S.Put, vs, ws), ls):
  match vs h:
    case Nil{} _:
      g
    case Con{S.Put{_, _}, rest} Tuple{a, t}:
      (a, in.app(rest, ws, ls, t, g))

def one.in(e: Rs.One, +hp: Nat, +p: Nat, +a: Nat, +w: Nt.Wd, +hs: Gc.Le(hp, p), +h: Gc.Le(hp, a), +n: Gc.Le(Rs.Next(e, a), p)) -> S.Puts.in(One.puts(e, a, w), Free(hp, p)):
  match e:
    case Rs.One{True{}, True{}, _, _, _, _, _}:
      (word(hp, p, a, 1n, hs, h, n, {==}), (word(hp, p, a, 3n, hs, h, n, {==}), (word(hp, p, a, 4n, hs, h, n, {==}), (word(hp, p, a, 5n, hs, h, n, {==}), (word(hp, p, a, 0n, hs, h, n, {==}), Unit{})))))
    case Rs.One{True{}, False{}, _, _, _, _, _}:
      Unit{}
    case Rs.One{False{}, _, _, _, _, _, _}:
      Unit{}

# LEMMA: they are in the free memory of the lane
def all.in(es: Rs.Ones(), +hp: Nat, +p: Nat, +a: Nat, +b: Nat, +m0: H.Mem(), +hs: Gc.Le(hp, p), +h: Gc.Le(hp, a), +n: Gc.Le(Rs.All.end(es, a), p)) -> S.Puts.in(All.puts(es, a, b, m0), Free(hp, p)):
  match es:
    case Nil{}:
      Unit{}
    case Con{+e, +rest}:
      +a1 = Rs.Next(e, a)
      in.app(One.puts(e, a, Nt.Mem.get(m0, b)), All.puts(rest, a1, 1n+b, m0), Free(hp, p), one.in(e, hp, p, a, Nt.Mem.get(m0, b), hs, h, K.le.trans(a1, Rs.All.end(rest, a1), p, end.le(rest, a1), n)), all.in(rest, hp, p, a1, 1n+b, m0, hs, K.le.trans(hp, a, a1, h, next.le(e, a)), n))

# The records as notes
# --------------------

def One.notes(e: Rs.One, +a: Nat, ns: H.Spots()) -> H.Spots():
  match e:
    case Rs.One{True{}, True{}, _, _, _, _, _}:
      Con{Gc.Spot{a, S.Record.words()}, ns}
    case Rs.One{True{}, False{}, _, _, _, _, _}:
      ns
    case Rs.One{False{}, _, _, _, _, _, _}:
      ns

# the places of the records, the last one first
def All.notes(es: Rs.Ones(), +a: Nat, ns: H.Spots()) -> H.Spots():
  match es:
    case Nil{}:
      ns
    case Con{+e, rest}:
      All.notes(rest, Rs.Next(e, a), One.notes(e, a, ns))

def one.fit(e: Rs.One, +lo: Nat, +a: Nat, +ns: H.Spots(), h: Gc.Spots.fit(ns, lo, a)) -> Gc.Spots.fit(One.notes(e, a, ns), lo, Rs.Next(e, a)):
  match e:
    case Rs.One{True{}, True{}, _, _, _, _, _}:
      ({==}, (K.le.refl(Nat.add(6n, a)), h))
    case Rs.One{True{}, False{}, _, _, _, _, _}:
      h
    case Rs.One{False{}, _, _, _, _, _, _}:
      h

# LEMMA: one after the other they fill the memory from lo up to where the nursery goes on. This is what show.small and show.room of lanes_show.bend ask for
def all.fit(es: Rs.Ones(), +lo: Nat, +a: Nat, +ns: H.Spots(), h: Gc.Spots.fit(ns, lo, a)) -> Gc.Spots.fit(All.notes(es, a, ns), lo, Rs.All.end(es, a)):
  match es:
    case Nil{}:
      h
    case Con{+e, +rest}:
      all.fit(rest, lo, Rs.Next(e, a), One.notes(e, a, ns), one.fit(e, lo, a, ns, h))

def fit(+es: Rs.Ones(), +a: Nat) -> Gc.Spots.fit(All.notes(es, a, Nil{}), a, Rs.All.end(es, a)):
  all.fit(es, a, a, Nil{}, K.le.refl(a))

# What the lane holds
# -------------------

# LAW: a lane in its nursery holds in the memory with the records what it held before
def nursery(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +es: Rs.Ones(), +b: Nat,
  +e: Ap.Of(ss, l, S.Space{start, lim, base, old, Gc.Regs{hp, lim, from, to, top, full, end, next}, S.Lay{new, olds}}), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), +fn: Gc.Spots.fit(new, start, hp), +fo: Gc.Spots.aged(olds, old, top, Gc.Wd.place(from)), +te: Gc.Le(top, end), +near: Gc.Le(Rs.All.end(es, hp), Shw.Near(y, lim)),
  own: P.Are(S.Space.spans(y, S.Space{start, lim, base, old, Gc.Regs{hp, lim, from, to, top, full, end, next}, S.Lay{new, olds}}))) -> H.Keeps(m, S.Lay{new, olds}, shown, Ra.All.mem(es, hp, b, m, m), S.Lay{new, olds}, shown):
  +p = Rs.All.end(es, hp)
  %Equal.sym(H.Mem(), Ra.All.mem(es, hp, b, m, m), S.Puts.on(All.puts(es, hp, b, m), m), all.is(es, hp, b, m, m)) : H.Keeps(m, S.Lay{new, olds}, shown, _, S.Lay{new, olds}, shown)
  small(y, m, shown, notes, ss, l, start, lim, base, old, hp, from, to, top, full, end, next, new, olds, p, e, fine, fn, fo, te, end.le(es, hp), near, own, All.puts(es, hp, b, m), all.in(es, hp, p, hp, b, m, end.le(es, hp), K.le.refl(hp), K.le.refl(p)))

# LAW: and so does a lane in a room at the end of its old space
def in.room(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +r: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), +es: Rs.Ones(), +b: Nat,
  +e: Ap.Of(ss, l, S.Space{start, lim, base, old, Gc.Regs{hp, r, from, to, top, full, end, next}, S.Lay{Nil{}, olds}}), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), +fo: Gc.Spots.aged(olds, old, hp, Gc.Wd.place(from)), +pe: Gc.Le(Rs.All.end(es, hp), end)) ->
  H.Keeps(m, S.Lay{Nil{}, olds}, shown, Ra.All.mem(es, hp, b, m, m), S.Lay{Nil{}, olds}, shown):
  +p = Rs.All.end(es, hp)
  %Equal.sym(H.Mem(), Ra.All.mem(es, hp, b, m, m), S.Puts.on(All.puts(es, hp, b, m), m), all.is(es, hp, b, m, m)) : H.Keeps(m, S.Lay{Nil{}, olds}, shown, _, S.Lay{Nil{}, olds}, shown)
  room(y, m, shown, notes, ss, l, start, lim, base, old, hp, r, from, to, top, full, end, next, olds, p, e, fine, fo, end.le(es, hp), pe, All.puts(es, hp, b, m), all.in(es, hp, p, hp, b, m, end.le(es, hp), K.le.refl(hp), K.le.refl(p)))
