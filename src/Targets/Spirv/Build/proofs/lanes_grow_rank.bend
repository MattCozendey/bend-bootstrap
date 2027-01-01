# How far the turn is, after the answer of the host
# =================================================
#
# The rank (./lanes_rank.bend) falls or stays when the host answers: no offer is lost by it, and the words of the first lane that count are as before. If the host gives pages, less pages are left to ask for.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bits.bend as B
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as Wr
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_digits.bend as D
import ./lanes_table.bend as T
import ./lanes_went.bend as W
import ./lanes_rank.bend as Rk
import ./lanes_sees.bend as Se
import ./lanes_areas.bend as Aa
import ./lanes_rest_off_low.bend as Ol
import ./lanes_rest_notes.bend as Rn
import ./lanes_rest_records.bend as Rr
import ./lanes_decide_rests.bend as Dr
import ./lanes_inside_lost.bend as Il
import ./lanes_room_rest.bend as Rm
import ./lanes_apart.bend as Ap
import ./lanes_host.bend as H
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ./lanes_grow.bend as Q
import ./lanes_grow_held.bend as He
import ./lanes_grow_loaded.bend as Lo
import ./lanes_done_grow.bend as Dg
import ../../Machine/proofs/group.bend as Sl
import ./lanes_like_host.bend as Lh
import ../../../../Shared/proofs/numop.bend as Ql
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm

def Mu() -> Data:
  Maybe<&2, U32>

# No offer is lost
# ----------------

def Rec(+v: Mm.Buffers, +u: Mm.Buffers, +id: Nat, +i: U32) -> Data:
  {Me.Read(v, 1, U32.add(Ls.At(id), i)) == Me.Read(u, 1, U32.add(Ls.At(id), i)) : Mu()}

def is.lost(+v: Mm.Buffers, +u: Mm.Buffers, +id: Nat, a: Rec(v, u, id, 2), b: Rec(v, u, id, 3)) -> {W.Is.lost(v, id) == W.Is.lost(u, id) : Bool}:
  %a : {W.Is.lost(v, id) == Bool.or(Nat.is_eq(U32.to_nat(Maybe.default(&2, U32, _, 0)), 3n), Nat.is_eq(W.Note.at(u, id, 3), 3n)) : Bool}
  %b : {W.Is.lost(v, id) == Bool.or(Nat.is_eq(W.Note.at(v, id, 2), 3n), Nat.is_eq(U32.to_nat(Maybe.default(&2, U32, _, 0)), 3n)) : Bool}
  {==}

def at(+v: Mm.Buffers, +u: Mm.Buffers, +id: Nat, +i: U32, h: {Me.Read(v, 1, Gr.U(Nat.add(Nat.double(id), U32.to_nat(i)))) == Me.Read(u, 1, Gr.U(Nat.add(Nat.double(id), U32.to_nat(i)))) : Mu()}) -> Rec(v, u, id, i):
  %Equal.sym(U32, U32.add(Ls.At(id), i), Gr.U(Nat.add(Nat.double(id), U32.to_nat(i))), Rn.index(id, i)) : {Me.Read(v, 1, _) == Me.Read(u, 1, _) : Mu()}
  h

def record(+v: Mm.Buffers, +u: Mm.Buffers, +id: Nat, h: S.Words.both(12n, v, 1, Nat.double(id), u, 1, Nat.double(id))) -> {W.Is.lost(v, id) == W.Is.lost(u, id) : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{c, Tuple{b, _}}}}}}}}}}:
      is.lost(v, u, id, at(v, u, id, 2, b), at(v, u, id, 3, c))

def losts(ids: W.Nats(), +cs: S.Cells, +v: Mm.Buffers, +u: Mm.Buffers, +b: Se.Spots.both(N.Cells.notes(cs), v, u), h: Rr.Noted(ids, cs)) -> {W.Lost.of(ids, v) == W.Lost.of(ids, u) : W.Nats()}:
  match ids h:
    case Nil{} _:
      {==}
    case Con{+j, +rest} Tuple{hm, hr}:
      %record(v, u, j, Ol.in.both(N.Cells.notes(cs), j, 6n, v, u, Aa.has.in(N.Cells.notes(cs), j, 6n, hm), b)) : {W.Lost.of(Con{j, rest}, v) == Bool.pick(W.Nats(), _, Con{j, W.Lost.of(rest, u)}, W.Lost.of(rest, u)) : W.Nats()}
      %losts(rest, cs, v, u, b, hr) : {W.Lost.of(Con{j, rest}, v) == Bool.pick(W.Nats(), W.Is.lost(v, j), Con{j, _}, _) : W.Nats()}
      {==}

def records(+y: Rt.Layout, +cs: S.Cells, +n: U32, +v: Mm.Buffers, +u: Mm.Buffers, +s: He.Same(n, v, u), h: Gc.And(Ap.Within(N.Cells.notes(cs), 0n, U32.to_nat(U32.shrn(n, 1n))), Ap.Within(S.Spaces.spans(N.Cells.lanes(cs), y), 0n, U32.to_nat(U32.shrn(n, 1n))))) -> Se.Spots.both(N.Cells.notes(cs), v, u):
  (a, _) = h
  He.spots(N.Cells.notes(cs), n, v, u, s, a)

def held(+y: Rt.Layout, +cs: S.Cells, +v: Mm.Buffers, +u: Mm.Buffers, +g: Q.Grows(v, u, 1), h: Hp.Ex(U32, n => Gc.And({Wr.Size(v, 1) == Some{n} : Mu()}, He.Ends(y, cs, n)))) -> Se.Spots.both(N.Cells.notes(cs), v, u):
  (+n, (+e, +d)) = h
  records(y, cs, n, v, u, He.same.n(n, v, u, e, He.same(v, u, g)), He.ends.rest(y, cs, n, d))

def told(+g: N.Prog, a: S.All, +cs: S.Cells, +v: Mm.Buffers, +u: Mm.Buffers, +gr: Q.Grows(v, u, 1), c: Dr.Cells(g, cs, v), h: Rr.Noted(S.Tasks.wants(N.All.tasks(a)), cs)) -> {W.Lost(a, v) == W.Lost(a, u) : W.Nats()}:
  match a c h:
    case S.All{+ts, _, _} Tuple{_, Tuple{+re, _}} h:
      losts(S.Tasks.wants(ts), cs, v, u, held(N.Prog.layout(g), cs, v, u, gr, He.ends(N.Prog.layout(g), v, cs, re)), h)

def told.by(+g: N.Prog, +a: S.All, +cs: S.Cells, +v: Mm.Buffers, +u: Mm.Buffers, +gr: Q.Grows(v, u, 1), h: Il.Told(g, a, cs, v)) -> {W.Lost(a, v) == W.Lost(a, u) : W.Nats()}:
  (c, no) = h
  told(g, a, cs, v, u, gr, c, Il.wants(a, cs, Rm.ids(a, cs, no)))

# LEMMA: what the lanes do has the same lost offers before and after the answer
def lost(t: N.Turn, +i: Maybe<&2, N.Far>, +a: S.All, +v: Mm.Buffers, +u: Mm.Buffers, +gr: Q.Grows(v, u, 1), h: N.Between.lanes.far(i, t, a, v)) -> {W.Lost(a, v) == W.Lost(a, u) : W.Nats()}:
  match t h:
    case N.Turn{+g, +q, +s, +r, +e, +w} Inl{Tuple{+cs, Tuple{+m, Tuple{+p, Tuple{+k, Tuple{+c, Tuple{Tuple{b, _}, _}}}}}}}:
      told.by(g, a, cs, v, u, gr, Il.told.others(i, g, q, s, r, e, w, w, a, N.All.tasks(a), cs, v, p, k, c, b))
    case N.Turn{+g, +q, +s, +r, +e, +w} Inr{Tuple{Tuple{Tuple{+c, Tuple{+ck, Tuple{+x, _}}}, _}, _}}:
      %Equal.sym(S.All, a, N.Alone(c, ck), x) : {W.Lost(_, v) == W.Lost(_, u) : W.Nats()}
      {==}

# The turns that are left
# -----------------------

def last(xs: W.Nats(), +q: Nat, +r: Nat, +b: Nat, +p: Nat, +le: T.Le(q, r)) -> T.Le(D.Num(Rk.On(xs, [q]), b, p), D.Num(Rk.On(xs, [r]), b, p)):
  match xs:
    case Nil{}:
      B.le.add2(q, Nat.mul(p, b), r, Nat.mul(p, b), le, K.le.refl(Nat.mul(p, b)))
    case Con{+x, +rest}:
      last(rest, q, r, b, Nat.add(x, Nat.mul(p, b)), le)

def tail(+two: Nat, +a: S.All, +o: Nat, +w: Nat, +q: Nat, +r: Nat, +bs: Mm.Buffers, +b: Nat, +le: T.Le(q, r)) -> T.Le(D.Num(Rk.Parts(two, a, o, w, q, bs), b, 0n), D.Num(Rk.Parts(two, a, o, w, r, bs), b, 0n)):
  last(Rk.On(W.Before(two, a, bs), Con{o, Rk.On(W.Place(two, a, bs), Con{w, [W.Hand.of(a, W.At(two, bs, G.At.idle())), W.Passes(N.All.tasks(a))]})}), q, r, b, 0n, le)

# FACT: with fewer turns left in the call the turn is not further from its end
def fewer(+t: N.Turn, +turns: Nat, +a: S.All, +r: Nat, +q: Nat, +bs: Mm.Buffers, +n: Nat, +le: T.Le(q, r), h: Rk.Rank(t, turns, a, r, bs, n)) -> Rk.Rank(t, turns, a, q, bs, n):
  match t h:
    case N.Turn{+g, +x0, +s, +r0, +e, +w0} Tuple{+most, Tuple{+o, Tuple{+ta, Tuple{st, Tuple{i, l}}}}}:
      +b = {Rk.Base(most, turns) : Nat}
      +two = {N.Prog.two(g) : Nat}
      (most, (o, (ta, (st, (i, K.le.trans(D.Num(Rk.Parts(two, a, o, T.Sum(ta), q, bs), b, 0n), D.Num(Rk.Parts(two, a, o, T.Sum(ta), r, bs), b, 0n), n, tail(two, a, o, T.Sum(ta), q, r, bs, b, le), l))))))

# What counts
# -----------

def Ids() -> Data:
  W.Nats()

# no number of ys is more than that of xs
def Less(xs: Ids(), ys: Ids()) -> Data:
  match xs ys:
    case Nil{} Nil{}:
      Unit
    case Con{+x, r} Con{+y, q}:
      Gc.And(Gc.Le(y, x), Less(r, q))
    case _ _:
      W.No()

def split.up(+p: Nat, +q: Nat, h: Gc.Alt(Gc.Le(1n+p, q), {q == p : Nat})) -> Gc.Alt(Gc.Le(2n+p, 1n+q), {1n+q == 1n+p : Nat}):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{e}:
      Inr{Equal.cong(Nat, Nat, n => 1n+n, q, p, e)}

def split(a: Nat, b: Nat, h: Gc.Le(a, b)) -> Gc.Alt(Gc.Le(1n+a, b), {b == a : Nat}):
  match a b h:
    case 0n 0n _:
      Inr{{==}}
    case 0n 1n++q _:
      Inl{K.le.of_zero(q)}
    case 1n++p 0n h:
      K.ff(Gc.Alt(Gc.Le(2n+p, 0n), {0n == 1n+p : Nat}), h)
    case 1n++p 1n++q h:
      split.up(p, q, split(p, q, h))

def Falls(+xs: Ids(), +ys: Ids()) -> Data:
  Gc.Alt(W.Lex(xs, ys, W.No()), {xs == ys : Ids()})

def falls.con(+x: Nat, +y: Nat, +r: Ids(), +q: Ids(), a: Gc.Alt(Gc.Le(1n+y, x), {x == y : Nat}), f: Falls(r, q)) -> Falls(Con{x, r}, Con{y, q}):
  match a f:
    case Inl{l} _:
      Inl{Inl{l}}
    case Inr{e} Inl{z}:
      Inl{Inr{(e, z)}}
    case Inr{+e} Inr{+z}:
      Inr{(%e : {Con{x, r} == Con{_, q} : Ids()}; %z : {Con{x, r} == Con{x, _} : Ids()}; {==})}

def falls(xs: Ids(), ys: Ids(), h: Less(xs, ys)) -> Falls(xs, ys):
  match xs ys h:
    case Nil{} Nil{} _:
      Inr{{==}}
    case Con{+x, +r} Con{+y, +q} Tuple{a, more}:
      falls.con(x, y, r, q, split(y, x, a), falls(r, q, more))
    case Nil{} Con{+y, +q} h:
      K.ff(Falls(Nil{}, Con{y, q}), h)
    case Con{+x, +r} Nil{} h:
      K.ff(Falls(Con{x, r}, Nil{}), h)

# The words
# ---------

def Num(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +q: Nat) -> Data:
  {S.Link(v, two, Gr.U(q)) == S.Link(u, two, Gr.U(q)) : Mu()}

def num(+r: Q.Host, +two: Nat, +v: Mm.Buffers, +q: Nat, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +h: Q.Base(r, two, v), +hq: Gc.Le(1n+q, 128n)) -> Num(two, v, Q.To(r, v), q):
  +z = {Sl.Slice.links(two) : Nat}
  +p = {Nat.add(z, q) : Nat}
  +u = {Q.To(r, v) : Mm.Buffers}
  %Gr.nat(z, q) : {Me.Read(v, 0, _) == Me.Read(u, 0, _) : Mu()}
  Equal.sym(Mu(), Me.Read(u, 0, Gr.U(p)), Me.Read(v, 0, Gr.U(p)), Q.same(True{}, r, two, v, u, p, K.le.lt(p, Sl.Slice.size(two), Sl.link.word(two, q, hq)), {==}, Q.first.to(r, two, v, fs, h)))

def at.same(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +q: Nat, e: Num(two, v, u, q)) -> {W.At(two, v, Gr.U(q)) == W.At(two, u, Gr.U(q)) : Nat}:
  Equal.cong(Mu(), Nat, m => U32.to_nat(Maybe.default(&2, U32, m, 0)), S.Link(v, two, Gr.U(q)), S.Link(u, two, Gr.U(q)), e)

# The pages
# ---------

def anti(c: Nat, a: Nat, b: Nat, h: Gc.Le(a, b)) -> Gc.Le(Nat.sub(c, b), Nat.sub(c, a)):
  match c a b h:
    case 0n +a +b _:
      K.le.of_zero(Nat.sub(0n, a))
    case 1n++d 0n +b _:
      K.sub.le(1n+d, b)
    case 1n++d 1n++p 0n h:
      K.ff(Gc.Le(1n+d, Nat.sub(d, p)), h)
    case 1n++d 1n++p 1n++q h:
      anti(d, p, q, h)

def sizes(+v: Mm.Buffers, +n: U32, +m: U32, a: {Wr.Size(v, 1) == Some{n} : Mu()}, c: {Wr.Size(v, 1) == Some{m} : Mu()}) -> {n == m : U32}:
  K.some.inj(U32, n, m, Equal.trans(Mu(), Some{n}, Wr.Size(v, 1), Some{m}, Equal.sym(Mu(), Wr.Size(v, 1), Some{n}, a), c))

# fewer words are left for a buffer that is longer
def room(+v: Mm.Buffers, +u: Mm.Buffers, +b: U32, h: Q.Grows(v, u, b)) -> Gc.Le(W.Room(u, b), W.Room(v, b)):
  match h:
    case Tuple{_, Tuple{+n, Tuple{+m, Tuple{Tuple{a, c}, l}}}}:
      +all = {Nat.mul(N.Pages.most(), 16384n) : Nat}
      %Equal.sym(Mu(), Wr.Size(v, b), Some{n}, a) : Gc.Le(W.Room(u, b), Nat.sub(all, U32.to_nat(Maybe.default(&2, U32, _, 0))))
      %Equal.sym(Mu(), Wr.Size(u, b), Some{m}, c) : Gc.Le(Nat.sub(all, U32.to_nat(Maybe.default(&2, U32, _, 0))), Nat.sub(all, U32.to_nat(n)))
      anti(all, U32.to_nat(n), U32.to_nat(m), l)

def count.le(+p: U32, +q: U32, +y: U32, +n: U32, +m: U32, +v: Mm.Buffers, +u: Mm.Buffers, a: Lo.Count.of(v, p, q), c: Lo.True.count(u, y), g1: {Wr.Size(v, 1) == Some{n} : Mu()}, g2: {Wr.Size(u, 1) == Some{m} : Mu()}, +l: Gc.Le(U32.to_nat(n), U32.to_nat(m))) -> Gc.Le(W.Pages(v), W.Pages(u)):
  (a1, (a2, ((_, +a3), +a4))) = a
  (c1, (c2, +c3)) = c
  %Equal.sym(Mu(), Me.Read(v, 0, 34), Some{p}, a1) : Gc.Le(U32.to_nat(Maybe.default(&2, U32, _, 0)), W.Pages(u))
  %Equal.sym(Mu(), Me.Read(u, 0, 34), Some{y}, c1) : Gc.Le(U32.to_nat(p), U32.to_nat(Maybe.default(&2, U32, _, 0)))
  K.le.trans(U32.to_nat(p), U32.to_nat(q), U32.to_nat(y), Ql.le.nat(p, q, a4), Ql.le.nat(q, y, Dg.words.le(U32.is_lt(y, q), q, y, a3, c3, {==}, Lh.le.of.nat(U32.mul(q, 16384), U32.mul(y, 16384),
    (%sizes(v, n, U32.mul(q, 16384), g1, a2) : Gc.Le(U32.to_nat(_), U32.to_nat(U32.mul(y, 16384))); %sizes(u, m, U32.mul(y, 16384), g2, c2) : Gc.Le(U32.to_nat(n), U32.to_nat(_)); l)))))

def pages.at(+v: Mm.Buffers, +u: Mm.Buffers, +p: U32, +q: U32, a: Lo.Count.of(v, p, q), c: Lo.Turned(v, u), h: Q.Grows(v, u, 1)) -> Gc.Le(Nat.sub(N.Pages.most(), W.Pages(u)), Nat.sub(N.Pages.most(), W.Pages(v))):
  match c h:
    case Inl{+e} _:
      %Equal.sym(Mu(), Me.Read(u, 0, 34), Me.Read(v, 0, 34), e) : Gc.Le(Nat.sub(N.Pages.most(), U32.to_nat(Maybe.default(&2, U32, _, 0))), Nat.sub(N.Pages.most(), W.Pages(v)))
      K.le.refl(Nat.sub(N.Pages.most(), W.Pages(v)))
    case Inr{Tuple{+y, c1}} Tuple{_, Tuple{+n, Tuple{+m, Tuple{Tuple{+s, +z}, +l}}}}:
      anti(N.Pages.most(), W.Pages(v), W.Pages(u), count.le(p, q, y, n, m, v, u, a, c1, s, z, l))

# the word does not get smaller
def pages(+v: Mm.Buffers, +u: Mm.Buffers, a: Hp.Ex(U32, p => Lo.Count(v, p)), c: Lo.Turned(v, u), h: Q.Grows(v, u, 1)) -> Gc.Le(Nat.sub(N.Pages.most(), W.Pages(u)), Nat.sub(N.Pages.most(), W.Pages(v))):
  (+p, a1) = a
  (+q, a2) = a1
  pages.at(v, u, p, q, a2, c, h)

# All that the rank counts before the jobs
# ----------------------------------------

def eq.le(+a: Nat, +b: Nat, e: {a == b : Nat}) -> Gc.Le(b, a):
  %e : Gc.Le(_, a)
  K.le.refl(a)

# the words of the first lane that the rank reads
def Same(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And(Gc.And({W.At(two, v, G.At.mode()) == W.At(two, u, G.At.mode()) : Nat}, Gc.And({W.At(two, v, G.At.class()) == W.At(two, u, G.At.class()) : Nat}, {W.At(two, v, G.At.less()) == W.At(two, u, G.At.less()) : Nat})),
    Gc.And({W.At(two, v, G.At.last()) == W.At(two, u, G.At.last()) : Nat}, Gc.And({W.At(two, v, G.At.short()) == W.At(two, u, G.At.short()) : Nat}, {W.At(two, v, G.At.idle()) == W.At(two, u, G.At.idle()) : Nat})))

def words(+r: Q.Host, +two: Nat, +v: Mm.Buffers, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +h: Q.Base(r, two, v)) -> Same(two, v, Q.To(r, v)):
  +u = {Q.To(r, v) : Mm.Buffers}
  ((at.same(two, v, u, 49n, num(r, two, v, 49n, fs, h, {==})), (at.same(two, v, u, U32.to_nat(G.At.class()), num(r, two, v, U32.to_nat(G.At.class()), fs, h, {==})), at.same(two, v, u, U32.to_nat(G.At.less()), num(r, two, v, U32.to_nat(G.At.less()), fs, h, {==})))),
    (at.same(two, v, u, U32.to_nat(G.At.last()), num(r, two, v, U32.to_nat(G.At.last()), fs, h, {==})), (at.same(two, v, u, U32.to_nat(G.At.short()), num(r, two, v, U32.to_nat(G.At.short()), fs, h, {==})), at.same(two, v, u, U32.to_nat(G.At.idle()), num(r, two, v, U32.to_nat(G.At.idle()), fs, h, {==})))))

def before(+two: Nat, +a: S.All, +v: Mm.Buffers, +u: Mm.Buffers, h: Same(two, v, u), +r1: Gc.Le(W.Room(u, 1), W.Room(v, 1)), +r2: Gc.Le(W.Room(u, 2), W.Room(v, 2)), +pg: Gc.Le(Nat.sub(N.Pages.most(), W.Pages(u)), Nat.sub(N.Pages.most(), W.Pages(v)))) -> Less(W.Before(two, a, v), W.Before(two, a, u)):
  ((+m, (+c, +l)), _) = h
  +f = {U32.to_nat(G.Mode.off()) : Nat}
  +x = {W.At(two, v, G.At.mode()) : Nat}
  +y = {W.At(two, u, G.At.mode()) : Nat}
  (eq.le(W.Again(a, Nat.is_eq(x, f)), W.Again(a, Nat.is_eq(y, f)), Equal.cong(Nat, Nat, z => W.Again(a, Nat.is_eq(z, f)), x, y, m)), (K.le.refl(W.Root(a, p => W.Point.live(p))),
    (eq.le(Bool.pick(Nat, Nat.is_eq(x, f), 0n, 1n), Bool.pick(Nat, Nat.is_eq(y, f), 0n, 1n), Equal.cong(Nat, Nat, z => Bool.pick(Nat, Nat.is_eq(z, f), 0n, 1n), x, y, m)), (r1, (r2, (pg,
      (eq.le(Nat.sub(3n, W.At(two, v, G.At.class())), Nat.sub(3n, W.At(two, u, G.At.class())), Equal.cong(Nat, Nat, z => Nat.sub(3n, z), W.At(two, v, G.At.class()), W.At(two, u, G.At.class()), c)),
        (eq.le(Nat.sub(6n, W.At(two, v, G.At.less())), Nat.sub(6n, W.At(two, u, G.At.less())), Equal.cong(Nat, Nat, z => Nat.sub(6n, z), W.At(two, v, G.At.less()), W.At(two, u, G.At.less()), l)), Unit{}))))))))

def place(+two: Nat, +a: S.All, +v: Mm.Buffers, +u: Mm.Buffers, h: Same(two, v, u)) -> {W.Place(two, a, v) == W.Place(two, a, u) : W.Nats()}:
  ((+m, _), (+l, (+s, _))) = h
  +R = {W.Root(a, p => W.Point.parked(p)) : Nat}
  %m : {W.Place(two, a, v) == [W.Mode(W.At.is(two, u, G.At.last(), 2), _), Nat.sub(3n, W.At(two, u, G.At.short())), R] : W.Nats()}
  %l : {W.Place(two, a, v) == [W.Mode(Nat.is_eq(_, 2n), W.At(two, v, G.At.mode())), Nat.sub(3n, W.At(two, u, G.At.short())), R] : W.Nats()}
  %s : {W.Place(two, a, v) == [W.Mode(W.At.is(two, v, G.At.last(), 2), W.At(two, v, G.At.mode())), Nat.sub(3n, _), R] : W.Nats()}
  {==}

def after(+two: Nat, +a: S.All, +r: Nat, +v: Mm.Buffers, +u: Mm.Buffers, h: Same(two, v, u)) -> {W.After(two, a, r, v) == W.After(two, a, r, u) : W.Nats()}:
  (_, (_, (_, +i))) = h
  Equal.cong(Nat, W.Nats(), z => [W.Hand.of(a, z), W.Passes(N.All.tasks(a)), r], W.At(two, v, G.At.idle()), W.At(two, u, G.At.idle()), i)

def falls.or(+xs: Ids(), +ys: Ids(), +ps: Ids(), +pt: Ids(), +qs: Ids(), +qt: Ids(), h: Falls(xs, ys), +p: {ps == pt : Ids()}, +q: {qs == qt : Ids()}) -> Gc.Alt(W.Lex(xs, ys, W.No()), Gc.And({xs == ys : Ids()}, Gc.And({ps == pt : Ids()}, {qs == qt : Ids()}))):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{e}:
      Inr{(e, (p, q))}

# The turns of the first lane
# ---------------------------

def one.more(+m: Nat, +j: Nat) -> Gc.Le(Nat.sub(m, 1n+j), Nat.sub(m, j)):
  anti(m, j, 1n+j, K.le.succ(j, j, K.le.refl(j)))

# FACT: after the answer the first lane has no more turns left
def later(+m: Nat, k: Q.Reply, f: N.Far) -> Gc.Le(W.Left(m, Q.Later(k, f)), W.Left(m, f)):
  match k f:
    case Q.Reply.said{} N.Far.on{True{}, +j, _}:
      K.le.mono(m, Nat.sub(m, 1n+j), Nat.sub(m, j), one.more(m, j))
    case Q.Reply.said{} N.Far.on{False{}, +j, _}:
      K.le.mono(m, Nat.add(m, Nat.sub(m, 1n+j)), Nat.add(m, Nat.sub(m, j)), K.le.mono(m, Nat.sub(m, 1n+j), Nat.sub(m, j), one.more(m, j)))
    case Q.Reply.more{} N.Far.on{True{}, +j, _}:
      K.le.mono(m, Nat.sub(m, 1n+j), Nat.sub(m, j), one.more(m, j))
    case Q.Reply.more{} N.Far.on{False{}, +j, _}:
      K.le.mono(m, Nat.add(m, Nat.sub(m, 1n+j)), Nat.add(m, Nat.sub(m, j)), K.le.mono(m, Nat.sub(m, 1n+j), Nat.sub(m, j), one.more(m, j)))
    case Q.Reply.said{} N.Far.gathers{+j, _}:
      one.more(m, j)
    case Q.Reply.more{} N.Far.gathers{+j, _}:
      one.more(m, j)
    case Q.Reply.stay{} +f:
      K.le.refl(W.Left(m, f))
    case Q.Reply.said{} N.Far.to{+j}:
      K.le.refl(W.Left(m, N.Far.to{j}))
    case Q.Reply.more{} N.Far.to{+j}:
      K.le.refl(W.Left(m, N.Far.to{j}))

# THE RANK
# --------

def counted(t: N.Turn, +v: Mm.Buffers, h: N.Loaded(t, v)) -> Hp.Ex(U32, p => Lo.Count(v, p)):
  match t h:
    case N.Turn{N.Prog{_, _, _, _, _, _}, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{c, _}}}:
      Lo.count.of(v, c)

def answers.at(+two: Nat, +a: S.All, +q: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +s: Same(two, v, u), g: Q.Shared.same(u, v), +pg: Gc.Le(Nat.sub(N.Pages.most(), W.Pages(u)), Nat.sub(N.Pages.most(), W.Pages(v)))) ->
  Gc.Alt(W.Lex(W.Before(two, a, v), W.Before(two, a, u), W.No()), Gc.And({W.Before(two, a, v) == W.Before(two, a, u) : Ids()}, Gc.And({W.Place(two, a, v) == W.Place(two, a, u) : Ids()}, {W.After(two, a, q, v) == W.After(two, a, q, u) : Ids()}))):
  match g:
    case Tuple{g1, Tuple{g2, _}}:
      falls.or(W.Before(two, a, v), W.Before(two, a, u), W.Place(two, a, v), W.Place(two, a, u), W.After(two, a, q, v), W.After(two, a, q, u), falls(W.Before(two, a, v), W.Before(two, a, u), before(two, a, v, u, s, room(v, u, 1, g1), room(v, u, 2, g2), pg)), place(two, a, v, u, s), after(two, a, q, v, u, s))

def memory(+u: Mm.Buffers, +v: Mm.Buffers, g: Q.Shared.same(u, v)) -> Q.Grows(v, u, 1):
  match g:
    case Tuple{g1, _}:
      g1

# LEMMA: the host answered, and the turn is not further from its end
def ranked(+f: N.Far, +g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +b: U32, +e: U32, +w: Nat, +most: Nat, +a: S.All, +bank: Bool, +act: H.Act, +t: Nat, +k: Q.Reply, +v: Mm.Buffers, +n: Nat, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(N.Prog.two(g)))), +h: Q.Base(Q.Host{bank, act, t, k}, N.Prog.two(g), v),
  lv: N.Loaded(N.Turn{g, x, s, b, e, w}, v), lu: N.Loaded(N.Turn{g, x, s, b, e, w}, Q.To(Q.Host{bank, act, t, k}, v)), la: N.Between.lanes.far(Some{f}, N.Turn{g, x, s, b, e, w}, a, v), +near: W.Near(most, f), rk: Rk.Rank(N.Turn{g, x, s, b, e, w}, W.Top(most), a, W.Left(most, f), v, n)) ->
  Gc.And(W.Near(most, Q.Later(k, f)), Rk.Rank(N.Turn{g, x, s, b, e, w}, W.Top(most), a, W.Left(most, Q.Later(k, f)), Q.To(Q.Host{bank, act, t, k}, v), n)):
  +r = {Q.Host{bank, act, t, k} : Q.Host}
  +u = {Q.To(r, v) : Mm.Buffers}
  +two = {N.Prog.two(g) : Nat}
  +o = {N.Turn{g, x, s, b, e, w} : N.Turn}
  +q0 = {W.Left(most, f) : Nat}
  +q1 = {W.Left(most, Q.Later(k, f)) : Nat}
  +sh = {Q.shared.to(r, two, v, h) : Q.Shared.same(u, v)}
  +gr = {memory(u, v, sh) : Q.Grows(v, u, 1)}
  +cv = {counted(o, v, lv) : Hp.Ex(U32, p => Lo.Count(v, p))}
  (K.le.trans(q1, q0, W.Top(most), later(most, k, f), near), fewer(o, W.Top(most), a, q0, q1, u, n, later(most, k, f),
    Rk.answered(o, W.Top(most), a, q0, v, q0, u, n, rk, (lost(o, Some{f}, a, v, u, gr, la), answers.at(two, a, q0, v, u, words(r, two, v, fs, h), sh, pages(v, u, cv, Lo.turned(r, two, v, h, cv), gr))), near)))
