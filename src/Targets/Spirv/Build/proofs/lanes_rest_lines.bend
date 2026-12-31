# What stays of the state: what a board says of the lane behind it
# ================================================================
#
# For ./lanes_rest_boards.bend and ./lanes_rest_all.bend. LEMMA lines: a turn of the lane l keeps N.Lines of lanes that are all before l or all behind it. Each clause of N.Lined is of the control of the lane, and that is as it was (./lanes_rest_view.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_saved.bend as Sa
import ./lanes_rest.bend as Re
import ./lanes_rest_view.bend as V
import ./lanes_rest_told.bend as To
import ./lanes_boots_act.bend as Ac

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

# The control of one lane
# -----------------------

def link(+v: Mm.Buffers, +x: Mm.Buffers, +two: Nat, +i: U32, +k: U32, +e: Sc.Buffer.same(x, v, 0), h: S.Link.is(v, two, i, k)) -> S.Link.is(x, two, i, k):
  Equal.trans(Mu(), S.Link(x, two, i), S.Link(v, two, i), Some{k}, V.at.read(v, x, 0, U32.add(Gr.U(Sl.Slice.links(two)), i), e), h)

def none(+v: Mm.Buffers, +x: Mm.Buffers, +two: Nat, +e: Sc.Buffer.same(x, v, 0), h: N.Offers.none(v, two)) -> N.Offers.none(x, two):
  match h:
    case Tuple{+a, Tuple{+b, Tuple{c, Tuple{d, r}}}}:
      (a, (b, (link(v, x, two, 44, a, e, c), (link(v, x, two, 45, b, e, d), r))))

def still(j: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +two: Nat, +e: Sc.Buffer.same(x, v, 0), h: N.Lane.still(j, v, two)) -> N.Lane.still(j, x, two):
  match j h:
    case 0n Tuple{a, b}:
      (link(v, x, two, 17, 0, e, a), none(v, x, two, e, b))
    case 1n+_ Tuple{a, Tuple{b, c}}:
      (link(v, x, two, 17, 0, e, a), (link(v, x, two, 44, 0, e, b), link(v, x, two, 45, 0, e, c)))

def rows(n: Nat, +i: Nat, +f: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +two: Nat, +b: Bool, +e: Sc.Buffer.same(x, v, 0), h: N.Rows(n, i, f, v, two, b)) -> N.Rows(n, i, f, x, two, b):
  match n h:
    case 0n _:
      Unit{}
    case 1n+p Tuple{Tuple{+y, Tuple{a, Tuple{c, d}}}, r}:
      ((y, (link(v, x, two, Gr.U(Nat.add(64n, Nat.double(Nat.add(i, f)))), y, e, a), (link(v, x, two, Gr.U(Bt.Place(b, 1n+i)), y, e, c), d))), rows(p, 1n+i, f, v, x, two, b, e, r))

def Line(+v: Mm.Buffers, +two: Nat, +b: U32, +e: U32, +j: Nat) -> Data:
  Hp.Ex(U32, w => Gc.And(S.Link.is(v, two, Gr.U(Bt.Place(U32.is_eq(b, 1), 0n)), w),
    Gc.Alt({U32.is_eq(U32.shrn(w, 16n), U32.and(e, 65535)) == False{} : Bool}, Gc.And(Gc.Alt({As.Free(w) == False{} : Bool}, N.Lane.still(j, v, two)), Gc.And(Hp.Ex(Nat, f => Gc.And(S.Link.is(v, two, 44, Gr.U(f)), N.Rows(As.Open(w), 0n, f, v, two, U32.is_eq(b, 1)))), N.First.pages(j, w))))))

def line(+v: Mm.Buffers, +x: Mm.Buffers, +two: Nat, +b: U32, +ep: U32, +j: Nat, +e: Sc.Buffer.same(x, v, 0), h: Line(v, two, b, ep, j)) -> Line(x, two, b, ep, j):
  match h:
    case Tuple{+w, Tuple{a, Inl{c}}}:
      (w, (link(v, x, two, Gr.U(Bt.Place(U32.is_eq(b, 1), 0n)), w, e, a), Inl{c}))
    case Tuple{+w, Tuple{a, Inr{Tuple{Inl{c}, Tuple{Tuple{+f, Tuple{d, r}}, q}}}}}:
      (w, (link(v, x, two, Gr.U(Bt.Place(U32.is_eq(b, 1), 0n)), w, e, a), Inr{(Inl{c}, ((f, (link(v, x, two, 44, Gr.U(f), e, d), rows(As.Open(w), 0n, f, v, x, two, U32.is_eq(b, 1), e, r))), q))}))
    case Tuple{+w, Tuple{a, Inr{Tuple{Inr{c}, Tuple{Tuple{+f, Tuple{d, r}}, q}}}}}:
      (w, (link(v, x, two, Gr.U(Bt.Place(U32.is_eq(b, 1), 0n)), w, e, a), Inr{(Inr{still(j, v, x, two, e, c)}, ((f, (link(v, x, two, 44, Gr.U(f), e, d), rows(As.Open(w), 0n, f, v, x, two, U32.is_eq(b, 1), e, r))), q))}))

# One lane that has not the turn
# ------------------------------

# what the turn is, for the control
def Pre(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w), Gc.And(Re.Room(N.Prog.two(g)), Re.Links.fine(ls)))

def pre(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w)) -> Pre(g, l, rs, ls, gone, cs, u, w):
  match st:
    case Tuple{Tuple{_, rm}, Tuple{kp, Tuple{_, Tuple{_, Tuple{fi, _}}}}}:
      (kp, (rm, fi))

def lined.of(+g: N.Prog, +w: Mm.Buffers, +b: U32, +ep: U32, +j: Nat, +v: Mm.Buffers, h: Line(v, N.Prog.two(g), b, ep, j), y: Hp.Ex(Mm.Buffers, x => Gc.And(V.New(v, w, x), S.View.of(w, j, N.Prog.two(g), x)))) -> N.Lined(w, N.Prog.two(g), b, ep, j):
  match y:
    case Tuple{+x, Tuple{Tuple{+e, _}, y}}:
      (x, (y, line(v, x, N.Prog.two(g), b, ep, j, e, h)))

# LEMMA
def lined(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +b: U32, +ep: U32, +j: Nat, +ne: No(Nat.is_eq(j, l)), +hj: Gc.Le(1n+j, 64n), pr: Pre(g, l, rs, ls, gone, cs, u, w), h: N.Lined(u, N.Prog.two(g), b, ep, j)) -> N.Lined(w, N.Prog.two(g), b, ep, j):
  match pr h:
    case Tuple{+kp, Tuple{+rm, +fi}} Tuple{+v, Tuple{+a, r}}:
      lined.of(g, w, b, ep, j, v, r, V.view(g, l, rs, ls, gone, cs, u, w, j, v, fi, rm, hj, ne, kp, a))

# All of them
# -----------

def ne.before(j: Nat, l: Nat, h: Gc.Le(1n+j, l)) -> No(Nat.is_eq(j, l)):
  match j l h:
    case j 0n no:
      K.ff(No(Nat.is_eq(j, 0n)), no)
    case 0n 1n+_ _:
      {==}
    case 1n+a 1n+b h:
      ne.before(a, b, h)

def ne.behind(j: Nat, l: Nat, h: Gc.Le(1n+l, j)) -> No(Nat.is_eq(j, l)):
  match j l h:
    case 0n l no:
      K.ff(No(Nat.is_eq(0n, l)), no)
    case 1n+_ 0n _:
      {==}
    case 1n+b 1n+a h:
      ne.behind(b, a, h)

# the lanes from k on, n of them, are all behind l or all before it
def Side(+n: Nat, +k: Nat, +l: Nat) -> Data:
  Gc.Alt(Gc.Le(1n+l, k), Gc.Le(Nat.add(n, k), l))

def side.ne(+p: Nat, +k: Nat, +l: Nat, h: Side(1n+p, k, l)) -> No(Nat.is_eq(k, l)):
  match h:
    case Inl{a}:
      ne.behind(k, l, a)
    case Inr{a}:
      ne.before(k, l, K.le.trans(1n+k, 1n+Nat.add(p, k), l, (%K.add.comm(k, p) : Gc.Le(k, _); K.le.add(k, p)), a))

def side.next(+p: Nat, +k: Nat, +l: Nat, h: Side(1n+p, k, l)) -> Side(p, 1n+k, l):
  match h:
    case Inl{a}:
      Inl{K.le.trans(1n+l, k, 1n+k, a, K.le.succ(k, k, K.le.refl(k)))}
    case Inr{a}:
      Inr{(%Equal.sym(Nat, Nat.add(p, 1n+k), 1n+Nat.add(p, k), K.add.succ(p, k)) : Gc.Le(_, l); a)}

# n lanes from k on are lanes below 64
def room.one(+p: Nat, n: Nat, k: Nat, h: Gc.Le(1n+p, Nat.sub(n, k))) -> Gc.Le(1n+k, n):
  match n k h:
    case 0n 0n h:
      K.ff(Gc.Le(1n, 0n), h)
    case 1n+a 0n _:
      K.le.of_zero(a)
    case 0n 1n++i h:
      K.ff(Gc.Le(2n+i, 0n), h)
    case 1n+a 1n+i h:
      room.one(p, a, i, h)

def room.next(+p: Nat, n: Nat, k: Nat, h: Gc.Le(1n+p, Nat.sub(n, k))) -> Gc.Le(p, Nat.sub(n, 1n+k)):
  match n k h:
    case 0n 0n h:
      K.ff(Gc.Le(p, 0n), h)
    case 1n++a 0n h:
      %Equal.sym(Nat, Nat.sub(a, 0n), a, K.sub.zero(a)) : Gc.Le(p, _)
      h
    case 0n 1n++i h:
      K.ff(Gc.Le(p, 0n), h)
    case 1n+a 1n+i h:
      room.next(p, a, i, h)

def sub.mono(a: Nat, b: Nat, o: Nat, h: Gc.Le(a, b)) -> Gc.Le(Nat.sub(a, o), Nat.sub(b, o)):
  match a b o h:
    case +a +b 0n h:
      %Equal.sym(Nat, Nat.sub(a, 0n), a, K.sub.zero(a)) : Gc.Le(_, Nat.sub(b, 0n))
      %Equal.sym(Nat, Nat.sub(b, 0n), b, K.sub.zero(b)) : Gc.Le(a, _)
      h
    case 0n +b 1n++o _:
      K.le.of_zero(Nat.sub(b, 1n+o))
    case 1n++a 0n 1n++o h:
      K.ff(Gc.Le(Nat.sub(1n+a, 1n+o), 0n), h)
    case 1n+a 1n+b 1n+o h:
      sub.mono(a, b, o, h)

# LEMMA
def lines(n: Nat, +k: Nat, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +b: U32, +ep: U32, +sd: Side(n, k, l), +rm: Gc.Le(n, Nat.sub(64n, k)), +pr: Pre(g, l, rs, ls, gone, cs, u, w), h: N.Lines(n, k, u, N.Prog.two(g), b, ep)) -> N.Lines(n, k, w, N.Prog.two(g), b, ep):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{a, r}:
      (lined(g, l, rs, ls, gone, cs, u, w, b, ep, k, side.ne(p, k, l, sd), room.one(p, 64n, k, rm), pr, a), lines(p, 1n+k, g, l, rs, ls, gone, cs, u, w, b, ep, side.next(p, k, l, sd), room.next(p, 64n, k, rm), pr, r))

# LEMMA. The lanes behind l, up to w0
def lines.behind(+o: Nat, +w0: Nat, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +b: U32, +ep: U32, +ho: Gc.Le(1n+l, o), +hw: Gc.Le(w0, 64n), +pr: Pre(g, l, rs, ls, gone, cs, u, w), h: N.Lines(Nat.sub(w0, o), o, u, N.Prog.two(g), b, ep)) -> N.Lines(Nat.sub(w0, o), o, w, N.Prog.two(g), b, ep):
  lines(Nat.sub(w0, o), o, g, l, rs, ls, gone, cs, u, w, b, ep, Inl{ho}, sub.mono(w0, 64n, o, hw), pr, h)

# LEMMA. The lanes before l
def lines.before(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +b: U32, +ep: U32, +hl: Gc.Le(l, 64n), +pr: Pre(g, l, rs, ls, gone, cs, u, w), h: N.Lines(l, 0n, u, N.Prog.two(g), b, ep)) -> N.Lines(l, 0n, w, N.Prog.two(g), b, ep):
  lines(l, 0n, g, l, rs, ls, gone, cs, u, w, b, ep, Inr{(%Equal.sym(Nat, Nat.add(l, 0n), l, K.add.zero(l)) : Gc.Le(_, l); K.le.refl(l))}, hl, pr, h)

# How many boards the lanes read
# ------------------------------

def other(+r: U32, h: S.Yes(U32.is_lt(r, 2))) -> S.Yes(U32.is_lt(N.Other(r), 2)):
  Ac.bit(r, q => S.Yes(U32.is_lt(N.Other(q), 2)), h, {==}, {==})

# LEMMA. The word is of the first lane, and no turn of a lane writes it
def wide(+xs: List<&2, U32>, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +b: U32, +n: Nat, +hb: S.Yes(U32.is_lt(b, 2)), +st: To.Pre(g, l, rs, ls, gone, cs, u, w), h: N.Read.wide(xs, u, N.Prog.two(g), b, n)) -> N.Read.wide(xs, w, N.Prog.two(g), b, n):
  match h:
    case Tuple{a, Tuple{+x, Tuple{c, d}}}:
      (a, (x, (To.first(g, l, rs, ls, gone, cs, u, w, U32.add(G.At.width(), b), x, Ac.bit(b, q => To.Named(U32.add(G.At.width(), q)), hb, {==}, {==}), st, c), d)))
