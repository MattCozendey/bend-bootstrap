# What a lane sees at its next call
# =================================
#
# s: the place of the lane before, s2: at the next call, which differs in where the memory ends only. The view and the notes, which speak of s, are true with s2. LEMMAS view, kept and watch.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as D0
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Link/proofs/frames.bend as Pg
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/writes.bend as W
import ./lanes_holds.bend as H
import ./lanes_now.bend as N
import ./lanes_sees.bend as Se
import ./lanes_state.bend as S
import ./lanes_turns.bend as Tu
import ./lanes_walk_turn.bend as Wt
import ./lanes_watch.bend as Wa

def M32() -> Data:
  Maybe<&2, U32>

# Fewer words
# -----------

def less.add(k: Nat, +m: Nat, +u: Mm.Buffers, +b: U32, +i: Nat, +v: Mm.Buffers, +c: U32, +j: Nat, h: S.Words.both(Nat.add(k, m), u, b, i, v, c, j)) -> S.Words.both(m, u, b, i, v, c, j):
  match k h:
    case 0n h:
      h
    case 1n+(+p) Tuple{_, r}:
      less.add(p, m, u, b, i, v, c, j, r)

def less(+n: Nat, +m: Nat, +u: Mm.Buffers, +b: U32, +i: Nat, +v: Mm.Buffers, +c: U32, +j: Nat, +le: Gc.Le(m, n), h: S.Words.both(n, u, b, i, v, c, j)) -> S.Words.both(m, u, b, i, v, c, j):
  less.add(Nat.sub(n, m), m, u, b, i, v, c, j, (%K.add.comm(m, Nat.sub(n, m)) : S.Words.both(_, u, b, i, v, c, j); %Equal.sym(Nat, Nat.add(m, Nat.sub(n, m)), n, K.le.sub(m, n, le)) : S.Words.both(_, u, b, i, v, c, j); h))

def sub.double(a: Nat, b: Nat) -> {Nat.sub(Nat.double(a), Nat.double(b)) == Nat.double(Nat.sub(a, b)) : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+(+q):
      {==}
    case 1n+(+p) 0n:
      {==}
    case 1n+(+p) 1n+(+q):
      sub.double(p, q)

def mono(c: Nat, a: Nat, b: Nat, h: Gc.Le(a, b)) -> Gc.Le(Nat.sub(a, c), Nat.sub(b, c)):
  match c a b h:
    case 0n +a +b h:
      %Equal.sym(Nat, Nat.sub(a, 0n), a, K.sub.zero(a)) : Gc.Le(_, Nat.sub(b, 0n))
      %Equal.sym(Nat, Nat.sub(b, 0n), b, K.sub.zero(b)) : Gc.Le(a, _)
      h
    case 1n+(+d) 0n +b _:
      K.le.of_zero(Nat.sub(b, 1n+d))
    case 1n+(+d) 1n+(+p) 0n h:
      K.ff(Gc.Le(Nat.sub(1n+p, 1n+d), 0n), h)
    case 1n+(+d) 1n+(+p) 1n+(+q) h:
      mono(d, p, q, h)

# How many words of 32 bits q pages have
def size(+q: Nat, +fq: Wa.Fits16(q)) -> {U32.to_nat(U32.mul(U32.from_nat(q), 16384)) == Nat.double(Q.times2(13n, q)) : Nat}:
  %Equal.sym(Nat, Nat.double(Q.times2(13n, q)), Q.times2(14n, q), Q.times2.out(13n, q)) : {U32.to_nat(U32.mul(U32.from_nat(q), 16384)) == _ : Nat}
  %Equal.sym(U32, U32.mul(U32.from_nat(q), 16384), Gr.U(Q.times2(14n, q)), Pg.u32.mul.page(q, fq)) : {U32.to_nat(_) == Q.times2(14n, q) : Nat}
  Fn.to(Q.times2(14n, q), Fn.small(Nu.n30(), Q.times2(14n, q), {==}, D0.fits.times2(14n, Nu.n16(), q, fq)))

# The view
# --------

# where the memory ends now: for the first lane in the q pages, for a helper where it did
def Ends(l: Nat, +end: Nat, +end2: Nat, +q: Nat) -> Data:
  match l:
    case 0n:
      Gc.Le(end2, Q.times2(13n, q))
    case 1n+_:
      {end2 == end : Nat}

def old.of(+old: Nat, +end: Nat, +q: Nat, +fq: Wa.Fits16(q), +t: Mm.Buffers, +v: Mm.Buffers, +n: U32, +le: Gc.Le(end, Q.times2(13n, q)), st: {W.Size(t, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : M32()}, e: {W.Size(t, 1) == Some{n} : M32()},
  h: S.Words.both(Nat.sub(U32.to_nat(n), Nat.double(old)), t, 1, Nat.double(old), v, 1, Nat.double(old))) -> S.Words.both(Nat.double(Nat.sub(end, old)), t, 1, Nat.double(old), v, 1, Nat.double(old)):
  +en = {K.some.inj(U32, n, U32.mul(U32.from_nat(q), 16384), Equal.trans(M32(), Some{n}, W.Size(t, 1), Some{U32.mul(U32.from_nat(q), 16384)}, Equal.sym(M32(), W.Size(t, 1), Some{n}, e), st)) : {n == U32.mul(U32.from_nat(q), 16384) : U32}}
  +g = {(%sub.double(Q.times2(13n, q), old) : S.Words.both(_, t, 1, Nat.double(old), v, 1, Nat.double(old)); %size(q, fq) : S.Words.both(Nat.sub(_, Nat.double(old)), t, 1, Nat.double(old), v, 1, Nat.double(old)); %en : S.Words.both(Nat.sub(U32.to_nat(_), Nat.double(old)), t, 1, Nat.double(old), v, 1, Nat.double(old)); h) : S.Words.both(Nat.double(Nat.sub(Q.times2(13n, q), old)), t, 1, Nat.double(old), v, 1, Nat.double(old))}
  less(Nat.double(Nat.sub(Q.times2(13n, q), old)), Nat.double(Nat.sub(end, old)), t, 1, Nat.double(old), v, 1, Nat.double(old), K.double.le(Nat.sub(end, old), Nat.sub(Q.times2(13n, q), old), mono(old, end, Q.times2(13n, q), le)), g)

# the words of the old space, for each lane
def old(l: Nat, +start: Nat, +lim: Nat, +base: Nat, +old0: Nat, +r: Gc.Regs, +ly: S.Lay, +r2: Gc.Regs, +q: Nat, +fq: Wa.Fits16(q), +t: Mm.Buffers, +v: Mm.Buffers, st: Wa.Pages(t, q), h: Ends(l, Gc.Regs.end(r), Gc.Regs.end(r2), q), a: S.Words.both(Nat.double(Nat.sub(Gc.Regs.end(r), old0)), t, 1, Nat.double(old0), v, 1, Nat.double(old0)),
  re: Se.Rest.both(l, S.Space{start, lim, base, old0, r, ly}, t, v)) -> S.Words.both(Nat.double(Nat.sub(Gc.Regs.end(r2), old0)), t, 1, Nat.double(old0), v, 1, Nat.double(old0)):
  match l h re:
    case 0n le Tuple{_, Tuple{_, Tuple{+n, Tuple{e, Tuple{_, b}}}}}:
      old.of(old0, Gc.Regs.end(r2), q, fq, t, v, n, le, st, e, b)
    case 1n+_ e _:
      %Equal.sym(Nat, Gc.Regs.end(r2), Gc.Regs.end(r), e) : S.Words.both(Nat.double(Nat.sub(_, old0)), t, 1, Nat.double(old0), v, 1, Nat.double(old0))
      a

def rest(l: Nat, +start: Nat, +lim: Nat, +base: Nat, +old0: Nat, +r: Gc.Regs, +ly: S.Lay, +r2: Gc.Regs, +ly2: S.Lay, +t: Mm.Buffers, +v: Mm.Buffers, h: Se.Rest.both(l, S.Space{start, lim, base, old0, r, ly}, t, v)) -> Se.Rest.both(l, S.Space{start, lim, base, old0, r2, ly2}, t, v):
  match l h:
    case 0n h:
      h
    case 1n+_ _:
      Unit{}

def view.at(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +start: Nat, +lim: Nat, +base: Nat, +old0: Nat, +r: Gc.Regs, +ly: S.Lay, +r2: Gc.Regs, +ly2: S.Lay, +q: Nat, +fq: Wa.Fits16(q), +t: Mm.Buffers, +v: Mm.Buffers, +two: Nat, st: Wa.Pages(t, q), e: Ends(l, Gc.Regs.end(r), Gc.Regs.end(r2), q),
  h: Wt.View(l, y, ks, S.Space{start, lim, base, old0, r, ly}, t, v, two)) -> Wt.View(l, y, ks, S.Space{start, lim, base, old0, r2, ly2}, t, v, two):
  match h:
    case Tuple{Tuple{a, Tuple{Tuple{b, Tuple{c, Tuple{d, _}}}, Tuple{+re, f}}}, g}:
      ((a, ((b, (c, (old(l, start, lim, base, old0, r, ly, r2, q, fq, t, v, st, e, d, re), Unit{}))), (rest(l, start, lim, base, old0, r, ly, r2, ly2, t, v, re), f))), g)

# LEMMA
def view(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), s: S.Space, s2: S.Space, +q: Nat, +fq: Wa.Fits16(q), +t: Mm.Buffers, +v: Mm.Buffers, +two: Nat, st: Wa.Pages(t, q), k: Tu.Space.like(s, s2), e: Ends(l, N.Space.last(s), N.Space.last(s2), q), h: Wt.View(l, y, ks, s, t, v, two)) -> Wt.View(l, y, ks, s2, t, v, two):
  match s s2 k e h:
    case S.Space{+start, +lim, +base, +old0, +r, +ly} S.Space{+start2, +lim2, +base2, +old2, +r2, +ly2} Tuple{e1, Tuple{e2, Tuple{e3, e4}}} e h:
      %Equal.sym(Nat, start2, start, e1) : Wt.View(l, y, ks, S.Space{_, lim2, base2, old2, r2, ly2}, t, v, two)
      %Equal.sym(Nat, lim2, lim, e2) : Wt.View(l, y, ks, S.Space{start, _, base2, old2, r2, ly2}, t, v, two)
      %Equal.sym(Nat, base2, base, e3) : Wt.View(l, y, ks, S.Space{start, lim, _, old2, r2, ly2}, t, v, two)
      %Equal.sym(Nat, old2, old0, e4) : Wt.View(l, y, ks, S.Space{start, lim, base, _, r2, ly2}, t, v, two)
      view.at(l, y, ks, start, lim, base, old0, r, ly, r2, ly2, q, fq, t, v, two, st, e, h)

# The list
# --------

# LEMMA
def watch(s: S.Space, s2: S.Space, +i: Nat, k: Tu.Space.like(s, s2)) -> {S.Space.watch(s2, i) == S.Space.watch(s, i) : Nat}:
  match s s2 k:
    case S.Space{_, _, +base, _, _, _} S.Space{_, _, +base2, _, _, _} Tuple{_, Tuple{_, Tuple{e, _}}}:
      Equal.cong(Nat, Nat, b => Nat.add(Nat.sub(b, 959n), i), base2, base, e)

def put(ys: N.Halfs(), +n: Nat, +s: S.Space, +s2: S.Space, +k: Tu.Space.like(s, s2), +u: Mm.Buffers) -> {N.Notes.put(ys, n, s2, u) == N.Notes.put(ys, n, s, u) : Maybe<&2, Mm.Buffers>}:
  match ys:
    case Nil{}:
      {==}
    case Con{+h, +rest}:
      %Equal.sym(Nat, S.Space.watch(s2, n), S.Space.watch(s, n), watch(s, s2, n, k)) : {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, N.Halves.put(Con{h, rest}, _, Some{u}), t => N.Note.put(Nat.sub(S.Space.watch(s2, 0n), 1n), 0, Gr.U(Nat.add(n, 1n+List.length(&2, N.Half, rest))), t)) == N.Notes.put(Con{h, rest}, n, s, u) : Maybe<&2, Mm.Buffers>}
      %Equal.sym(Nat, S.Space.watch(s2, 0n), S.Space.watch(s, 0n), watch(s, s2, 0n, k)) : {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, N.Halves.put(Con{h, rest}, S.Space.watch(s, n), Some{u}), t => N.Note.put(Nat.sub(_, 1n), 0, Gr.U(Nat.add(n, 1n+List.length(&2, N.Half, rest))), t)) == N.Notes.put(Con{h, rest}, n, s, u) : Maybe<&2, Mm.Buffers>}
      {==}

# LEMMA
def kept(+ys: N.Halfs(), +n: Nat, +s: S.Space, +s2: S.Space, +k: Tu.Space.like(s, s2), +u: Mm.Buffers, +t: Mm.Buffers, h: N.Notes.kept(ys, n, s, u, t)) -> N.Notes.kept(ys, n, s2, u, t):
  match h:
    case Inl{e}:
      Inl{(%Equal.sym(Maybe<&2, Mm.Buffers>, N.Notes.put(ys, n, s2, u), N.Notes.put(ys, n, s, u), put(ys, n, s, s2, k, u)) : {_ == Some{t} : Maybe<&2, Mm.Buffers>}; e)}
    case Inr{Tuple{+x, Tuple{a, Tuple{+v, Tuple{e, f}}}}}:
      Inr{(x, (a, (v, ((%Equal.sym(Maybe<&2, Mm.Buffers>, N.Notes.put(ys, n, s2, u), N.Notes.put(ys, n, s, u), put(ys, n, s, s2, k, u)) : {_ == Some{v} : Maybe<&2, Mm.Buffers>}; e), (%Equal.sym(Nat, S.Space.watch(s2, 958n), S.Space.watch(s, 958n), watch(s, s2, 958n, k)) : {N.Note.put(_, 0, x, v) == Some{t} : Maybe<&2, Mm.Buffers>}; f)))))}
