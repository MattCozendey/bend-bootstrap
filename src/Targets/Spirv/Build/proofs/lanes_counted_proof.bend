# One more lane had its turn: the proof
# =====================================
#
# Of Law of ./lanes_counted.bend, clause by clause.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as Qn
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Model/proofs/up.bend as Up
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_apart.bend as Ap
import ./lanes_state.bend as S
import ./lanes_all.bend as Al
import ./lanes_all_lists.bend as L
import ./lanes_links.bend as Ln
import ./lanes_taken.bend as T
import ./lanes_boards.bend as B
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_open.bend as Op
import ./lanes_bridge.bend as Br
import ./lanes_make_numbers.bend as Mn
import ./lanes_make_ready.bend as Mr
import ./lanes_give.bend as Gv
import ./lanes_lists.bend as Ls
import ./lanes_counted.bend as C

# The records are near
# --------------------

def noted.con(+x: Nat, +a: T.Nats(), +b: T.Nats(), +ns: List<&2, Gc.Spot>, u: Gc.Spots.has(ns, x, S.Record.words()), h: Gc.And(N.Noted(a, ns), N.Noted(b, ns))) -> Gc.And(N.Noted(Con{x, a}, ns), N.Noted(b, ns)):
  match h:
    case (c, d):
      ((u, c), d)

def noted.app(a: T.Nats(), +b: T.Nats(), +ns: List<&2, Gc.Spot>, h: N.Noted(L.On(a, b), ns)) -> Gc.And(N.Noted(a, ns), N.Noted(b, ns)):
  match a h:
    case Nil{} h0:
      (Unit{}, h0)
    case Con{+x, +rest} Tuple{u, v}:
      noted.con(x, rest, b, ns, u, noted.app(rest, b, ns, v))

def noted.if(c: Bool, +x: Nat, +rest: T.Nats(), +id: Nat, +ns: List<&2, Gc.Spot>, +e: {Nat.is_eq(id, x) == c : Bool}, a: Gc.Spots.has(ns, x, S.Record.words()), i: S.Yes(Bool.or(c, S.Nats.has(rest, id))), f: S.Yes(S.Nats.has(rest, id)) -> Gc.Spots.has(ns, id, S.Record.words())) -> Gc.Spots.has(ns, id, S.Record.words()):
  match c:
    case True{}:
      %Equal.sym(Nat, id, x, K.eq.nat(id, x, e)) : Gc.Spots.has(ns, _, S.Record.words())
      a
    case False{}:
      f(i)

def noted.at(ids: T.Nats(), +id: Nat, +ns: List<&2, Gc.Spot>, h: N.Noted(ids, ns), i: S.Yes(S.Nats.has(ids, id))) -> Gc.Spots.has(ns, id, S.Record.words()):
  match ids h:
    case Nil{} _:
      K.ff(Gc.Spots.has(ns, id, S.Record.words()), i)
    case Con{+x, +rest} Tuple{a, +b}:
      noted.if(Nat.is_eq(id, x), x, rest, id, ns, {==}, a, i, z => noted.at(rest, id, ns, b, z))

# the record is 6 words long, so the next number is near too
def note.near(+id: Nat, +n: U32, +ns: List<&2, Gc.Spot>, wh: Up.Paged(n), w: Ap.Within(ns, 0n, U32.to_nat(U32.shrn(n, 1n))), h: Gc.Spots.has(ns, id, S.Record.words())) -> Mn.Near(1n+id):
  K.le.trans(1n+id, Nat.add(S.Record.words(), id), Mn.T(13n, U32.to_nat(65535)), K.le.both(id, Nat.add(5n, id), K.le.right(5n, id)), K.le.trans(Nat.add(S.Record.words(), id), U32.to_nat(U32.shrn(n, 1n)), Mn.T(13n, U32.to_nat(65535)), Ls.within.has(ns, id, S.Record.words(), 0n, U32.to_nat(U32.shrn(n, 1n)), w, h), Ls.memory(n, wh)))

# what is known of the memory of all records
def Notes(+a: S.All, +cs: S.Cells, +y: Rt.Layout, +bs: Mm.Buffers) -> Data:
  Gc.And(N.Noted(N.Numbers(a), N.Cells.notes(cs)), Gc.And(N.Cells.real(y, bs, cs), M.Whole(bs, 1)))

def left(+b: List<&2, Gc.Spot>, +c: List<&2, Gc.Spot>, +hi: Nat, h: Gc.And(Ap.Within(b, 0n, hi), Ap.Within(c, 0n, hi))) -> Ap.Within(b, 0n, hi):
  match h:
    case (x, _):
      x

def middle(+a: List<&2, Gc.Spot>, +b: List<&2, Gc.Spot>, +c: List<&2, Gc.Spot>, +hi: Nat, h: Gc.And(Ap.Within(a, 0n, hi), Ap.Within(List.append(&2, Gc.Spot, b, c), 0n, hi))) -> Ap.Within(b, 0n, hi):
  match h:
    case (_, d):
      left(b, c, hi, Ls.within.app(b, c, 0n, hi, d))

def near.size(+id: Nat, +n: U32, +m: U32, +bs: Mm.Buffers, +ns: List<&2, Gc.Spot>, +e: {W.Size(bs, 1) == Some{n} : Maybe<&2, U32>}, +f: {W.Size(bs, 1) == Some{m} : Maybe<&2, U32>}, wh: Up.Paged(m), w: Ap.Within(ns, 0n, U32.to_nat(U32.shrn(n, 1n))), h: Gc.Spots.has(ns, id, S.Record.words())) -> Mn.Near(1n+id):
  note.near(id, n, ns, (%K.some.inj(U32, m, n, Equal.trans(Maybe<&2, U32>, Some{m}, W.Size(bs, 1), Some{n}, Equal.sym(Maybe<&2, U32>, W.Size(bs, 1), Some{m}, f), e)) : Up.Paged(_); wh), w, h)

# LEMMA. The record of each offer that counts is near
def near(+a: S.All, cs: S.Cells, +y: Rt.Layout, +bs: Mm.Buffers, +id: Nat, h: Notes(a, cs, y, bs), i: S.Yes(S.Nats.has(N.Numbers(a), id))) -> Mn.Near(1n+id):
  match cs h:
    case S.Cells{_, +shown, +notes, +ss} Tuple{no, Tuple{Tuple{_, Tuple{+n, Tuple{+e, w}}}, Tuple{+m, Tuple{+f, wh}}}}:
      near.size(id, n, m, bs, notes, e, f, wh, middle(shown, notes, S.Spaces.spans(ss, y), U32.to_nat(U32.shrn(n, 1n)), Ls.within.app(shown, List.append(&2, Gc.Spot, notes, S.Spaces.spans(ss, y)), 0n, U32.to_nat(U32.shrn(n, 1n)), w)),
        noted.at(N.Numbers(a), id, notes, no, i))

def or.right(a: Bool, +b: Bool, h: S.Yes(b)) -> S.Yes(Bool.or(a, b)):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def or.left(a: Bool, +b: Bool, h: S.Yes(a)) -> S.Yes(Bool.or(a, b)):
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff(S.Yes(b), h)

def has.right(xs: T.Nats(), +ys: T.Nats(), +id: Nat, +h: S.Yes(S.Nats.has(ys, id))) -> S.Yes(S.Nats.has(L.On(xs, ys), id)):
  match xs:
    case Nil{}:
      h
    case Con{+x, +rest}:
      or.right(Nat.is_eq(id, x), S.Nats.has(L.On(rest, ys), id), has.right(rest, ys, id, h))

def left.if(c: Bool, +r: Bool, +q: Bool, h: S.Yes(Bool.or(c, r)), f: S.Yes(r) -> S.Yes(q)) -> S.Yes(Bool.or(c, q)):
  match c:
    case True{}:
      {==}
    case False{}:
      f(h)

def has.left(xs: T.Nats(), +ys: T.Nats(), +id: Nat, h: S.Yes(S.Nats.has(xs, id))) -> S.Yes(S.Nats.has(L.On(xs, ys), id)):
  match xs:
    case Nil{}:
      K.ff(S.Yes(S.Nats.has(ys, id)), h)
    case Con{+x, +rest}:
      left.if(Nat.is_eq(id, x), S.Nats.has(rest, id), S.Nats.has(L.On(rest, ys), id), h, z => has.left(rest, ys, id, z))

def number.said(+a: S.All, +id: Nat, +h: S.Yes(S.Nats.has(S.Said.ids(N.All.said(a)), id))) -> S.Yes(S.Nats.has(N.Numbers(a), id)):
  has.right(S.Tasks.owns(N.All.tasks(a)), L.On(S.Tasks.wants(N.All.tasks(a)), S.Said.ids(N.All.said(a))), id, has.right(S.Tasks.wants(N.All.tasks(a)), S.Said.ids(N.All.said(a)), id, h))

def number.wants(+a: S.All, +id: Nat, +h: S.Yes(S.Nats.has(S.Tasks.wants(N.All.tasks(a)), id))) -> S.Yes(S.Nats.has(N.Numbers(a), id)):
  has.right(S.Tasks.owns(N.All.tasks(a)), L.On(S.Tasks.wants(N.All.tasks(a)), S.Said.ids(N.All.said(a))), id, has.left(S.Tasks.wants(N.All.tasks(a)), S.Said.ids(N.All.said(a)), id, h))

# an open offer is wanted
def wants.if(b: Bool, +ts: T.Tasks(), +id: Nat, +e: {S.Nats.has(S.Tasks.wants(ts), id) == b : Bool}, +h: S.Yes(S.Nats.has(N.Tasks.open(ts), id))) -> S.Yes(S.Nats.has(S.Tasks.wants(ts), id)):
  match b:
    case True{}:
      e
    case False{}:
      K.ff(S.Yes(S.Nats.has(S.Tasks.wants(ts), id)), Equal.trans(Bool, False{}, S.Nats.has(N.Tasks.open(ts), id), True{}, Equal.sym(Bool, S.Nats.has(N.Tasks.open(ts), id), False{}, T.open.none(ts, id, e)), h))

def near.open(+a: S.All, +cs: S.Cells, +y: Rt.Layout, +bs: Mm.Buffers, +id: Nat, h: Notes(a, cs, y, bs), +i: S.Yes(S.Nats.has(N.Tasks.open(N.All.tasks(a)), id))) -> Mn.Near(1n+id):
  near(a, cs, y, bs, id, h, number.wants(a, id, wants.if(S.Nats.has(S.Tasks.wants(N.All.tasks(a)), id), N.All.tasks(a), id, {==}, i)))

def less.near(+id: Nat, h: Mn.Near(1n+id)) -> Mn.Near(id):
  K.le.trans(id, 1n+id, Mn.T(13n, U32.to_nat(65535)), K.le.succ(id, id, K.le.refl(id)), h)

# Which lane it is
# ----------------

def next(l: Nat, j: Nat, a: Gc.Le(l, j), ne: {Nat.is_eq(j, l) == False{} : Bool}) -> Gc.Le(1n+l, j):
  match l j:
    case 0n 0n:
      K.ft(Gc.Le(1n, 0n), ne)
    case 0n 1n+(+p):
      K.le.of_zero(p)
    case 1n+(+q) 0n:
      K.ff(Gc.Le(2n+q, 0n), a)
    case 1n+(+q) 1n+(+p):
      next(q, p, a, ne)

def not.same(l: Nat, j: Nat, h: Gc.Le(1n+l, j)) -> {Nat.is_eq(j, l) == False{} : Bool}:
  match l j:
    case 0n 0n:
      K.ff({Nat.is_eq(0n, 0n) == False{} : Bool}, h)
    case 0n 1n+_:
      {==}
    case 1n+(+q) 0n:
      K.ff({Nat.is_eq(0n, 1n+q) == False{} : Bool}, h)
    case 1n+(+q) 1n+(+p):
      not.same(q, p, h)

def le.min(a: Nat, b: Nat, c: Nat, h: Gc.Le(a, b), g: Gc.Le(a, c)) -> Gc.Le(a, Nat.min(b, c)):
  match a b c:
    case 0n +b0 +c0:
      K.le.of_zero(Nat.min(b0, c0))
    case 1n+(+p) 0n +c0:
      K.ff(Gc.Le(1n+p, Nat.min(0n, c0)), h)
    case 1n+(+p) 1n+(+q) 0n:
      K.ff(Gc.Le(1n+p, Nat.min(1n+q, 0n)), g)
    case 1n+(+p) 1n+(+q) 1n+(+r):
      le.min(p, q, r, h, g)

# The offers that others take
# ---------------------------

# the word that says how many lanes the last dispatch had: no more than w0
def Width(+bs: Mm.Buffers, +two: Nat, +r: U32, +w0: Nat) -> Data:
  Hp.Ex(U32, x => Gc.And(S.Link.is(bs, two, U32.add(G.At.width(), N.Other(r)), x), Gc.Le(U32.to_nat(x), w0)))

def width.of(+bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, +w0: Nat, +m: U32, +p: U32, +k: U32, +c: U32, h: N.Firsts(bs, two, N.Other(r), e, w0, m, p, k, c)) -> Width(bs, two, r, w0):
  match h:
    case (_, (Inl{(_, a)}, _)):
      a
    case (_, (Inr{a}, _)):
      (Gr.U(w0), (a, Ls.number.le(w0)))

def link.same(+bs: Mm.Buffers, +two: Nat, +i: U32, +x: U32, +y: U32, +a: S.Link.is(bs, two, i, x), +b: S.Link.is(bs, two, i, y)) -> {x == y : U32}:
  K.some.inj(U32, x, y, Equal.trans(Maybe<&2, U32>, Some{x}, S.Link(bs, two, i), Some{y}, Equal.sym(Maybe<&2, U32>, S.Link(bs, two, i), Some{x}, a), b))

# What the turn of the lane l has to know of the last dispatch. xs: the boards that the lane reads. ts0: the tasks that wrote them, whose offers of the lane l are those of now
def Last(+g: N.Prog, +r: U32, +e: U32, +w0: Nat, +l: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +xs: Ls.Words(), +w: Nat, +ts0: T.Tasks()) -> Data:
  Gc.And(Gc.And(Notes(a, cs, N.Prog.layout(g), bs), L.Once(S.Tasks.wants(N.All.tasks(a)))), Gc.And(Gc.And(C.Boards(xs, g, r, e, w, w0, bs), Width(bs, N.Prog.two(g), r, w0)),
    Gc.And(B.Seen(Gr.Nth(l, xs), e, ts0, bs, N.Prog.two(g), l, U32.is_eq(N.Other(r), 1)), {S.Tasks.offers(ts0, l) == S.Tasks.offers(N.All.tasks(a), l) : T.Nats()})))

# a list that others name is no longer than xs
def few(+zs: Ls.Words(), +xs: Ls.Words(), +bs: Mm.Buffers, +two: Nat, +r: U32, +w: Nat, +w0: Nat, +n: {Ls.Len(xs) == Nat.min(w, w0) : Nat}, h: N.Read.wide(zs, bs, two, N.Other(r), w), wd: Width(bs, two, r, w0)) -> Gc.Le(Ls.Len(zs), Ls.Len(xs)):
  match h wd:
    case Tuple{+a, Tuple{+x, Tuple{+b, +c}}} Tuple{+y, Tuple{+d, +f}}:
      %Equal.sym(Nat, Ls.Len(xs), Nat.min(w, w0), n) : Gc.Le(Ls.Len(zs), _)
      le.min(Ls.Len(zs), w, w0, a, K.le.trans(Ls.Len(zs), U32.to_nat(x), w0, c, (%Equal.sym(U32, x, y, link.same(bs, two, U32.add(G.At.width(), N.Other(r)), x, y, b, d)) : Gc.Le(U32.to_nat(_), w0); f)))

def min.first(a: Nat, b: Nat) -> Gc.Le(Nat.min(a, b), a):
  match a b:
    case 0n +b0:
      {==}
    case 1n+(+p) 0n:
      {==}
    case 1n+(+p) 1n+(+q):
      min.first(p, q)

# an offer that the lane l gives has a number that was one of its open ones: it is open nowhere now
def given.at(+g: N.Prog, +e: U32, +l: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +xs: Ls.Words(), +ts0: T.Tasks(), +b: Bool, +k: Nat, +id: Nat, +nt: Notes(a, cs, N.Prog.layout(g), bs), +one: L.Once(S.Tasks.wants(N.All.tasks(a))), +eq: {S.Tasks.offers(ts0, l) == S.Tasks.offers(N.All.tasks(a), l) : T.Nats()},
    +kg: S.Yes(Nat.is_lt(k, As.Gives(xs, l))), +sl: Bt.Slot.is(bs, N.Prog.two(g), l, Bt.Place(b, 1n+k), S.Bytes(id)), +op: S.Yes(S.Nats.has(N.Tasks.open(N.All.tasks(a)), id)), h: T.Shown(k, ts0, bs, N.Prog.two(g), l, b)) -> T.No(S.Nats.has(N.Tasks.open(Gv.Tasks.give(l, As.Gives(xs, l), N.All.tasks(a))), id)):
  match h:
    case (+i, (+s, +at)):
      +ts = N.All.tasks(a)
      +au = {(%eq : T.At(_, k, i); at) : T.At(S.Tasks.offers(ts, l), k, i)}
      +sm = Ls.bytes.one(i, id, less.near(i, near.open(a, cs, N.Prog.layout(g), bs, i, nt, T.at.open(ts, l, k, i, au))), less.near(id, near.open(a, cs, N.Prog.layout(g), bs, id, nt, op)), Ls.word(bs, N.Prog.two(g), l, Bt.Place(b, 1n+k), S.Bytes(i), S.Bytes(id), s, sl))
      %sm : T.No(S.Nats.has(N.Tasks.open(Gv.Tasks.give(l, As.Gives(xs, l), ts)), _))
      Gv.gone(ts, l, As.Gives(xs, l), k, i, one, au, kg)

# what is open now was open
def was.if(b: Bool, +ts: T.Tasks(), +l: Nat, +n: Nat, +id: Nat, +e: {S.Nats.has(N.Tasks.open(ts), id) == b : Bool}, +h: S.Yes(S.Nats.has(N.Tasks.open(Gv.Tasks.give(l, n, ts)), id))) -> S.Yes(S.Nats.has(N.Tasks.open(ts), id)):
  match b:
    case True{}:
      e
    case False{}:
      K.ff(S.Yes(S.Nats.has(N.Tasks.open(ts), id)), Equal.trans(Bool, False{}, S.Nats.has(N.Tasks.open(Gv.Tasks.give(l, n, ts)), id), True{}, Equal.sym(Bool, S.Nats.has(N.Tasks.open(Gv.Tasks.give(l, n, ts)), id), False{}, Gv.shut(ts, l, n, id, e)), h))

def was(+ts: T.Tasks(), +l: Nat, +n: Nat, +id: Nat, +h: S.Yes(S.Nats.has(N.Tasks.open(Gv.Tasks.give(l, n, ts)), id))) -> S.Yes(S.Nats.has(N.Tasks.open(ts), id)):
  was.if(S.Nats.has(N.Tasks.open(ts), id), ts, l, n, id, {==}, h)

# so the offer id, which is open yet, is not one that the lane l gives
def taken.own(+g: N.Prog, +r: U32, +e: U32, +w: Nat, +w0: Nat, +l: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +xs: Ls.Words(), +ts0: T.Tasks(), +zs: Ls.Words(), +m: Nat, +k: Nat, +id: Nat, h: Last(g, r, e, w0, l, a, cs, bs, xs, w, ts0), sh: N.Shows(zs, bs, N.Prog.two(g), N.Other(r), e), rd: N.Read.wide(zs, bs, N.Prog.two(g), N.Other(r), w), tk: As.Takes(zs, m, l, k),
    +sl: Bt.Slot.is(bs, N.Prog.two(g), l, Bt.Place(U32.is_eq(N.Other(r), 1), 1n+k), S.Bytes(id)), +op: S.Yes(S.Nats.has(N.Tasks.open(Gv.Tasks.give(l, As.Gives(xs, l), N.All.tasks(a))), id))) -> Empty:
  match h:
    case ((+nt, +one), (((+sx, +n), wd), (se, +eq))):
      +b = U32.is_eq(N.Other(r), 1)
      +two = N.Prog.two(g)
      +kg = Ls.gives(zs, xs, m, l, k, bs, two, b, e, few(zs, xs, bs, two, r, w, w0, n, rd, wd), sh, sx, tk)
      +ko = {K.lt.le.lt(k, As.Gives(xs, l), As.Open(Gr.Nth(l, xs)), kg, min.first(As.Open(Gr.Nth(l, xs)), Nat.sub(As.Frees(xs), As.Opens(As.First(l, xs))))) : S.Yes(Nat.is_lt(k, As.Open(Gr.Nth(l, xs))))}
      K.ff(Empty, Equal.trans(Bool, False{}, S.Nats.has(N.Tasks.open(Gv.Tasks.give(l, As.Gives(xs, l), N.All.tasks(a))), id), True{}, Equal.sym(Bool, S.Nats.has(N.Tasks.open(Gv.Tasks.give(l, As.Gives(xs, l), N.All.tasks(a))), id), False{},
        given.at(g, e, l, a, cs, bs, xs, ts0, b, k, id, nt, one, eq, kg, sl, was(N.All.tasks(a), l, As.Gives(xs, l), id, op), T.shown(Gr.Nth(l, xs), k, e, ts0, bs, two, l, b, se, ko))), op))

def taken.if(z: Bool, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +l: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +xs: Ls.Words(), +ts0: T.Tasks(), +zs: Ls.Words(), +m: Nat, +j: Nat, +k: Nat, +id: Nat, +ez: {Nat.is_eq(j, l) == z : Bool}, h: Last(g, r, e, w0, l, a, cs, bs, xs, w, ts0), +lj: Gc.Le(l, j), +jw: Gc.Le(1n+j, w),
    sh: N.Shows(zs, bs, N.Prog.two(g), N.Other(r), e), rd: N.Read.wide(zs, bs, N.Prog.two(g), N.Other(r), w), +tk: As.Takes(zs, m, j, k), +sl: Bt.Slot.is(bs, N.Prog.two(g), j, Bt.Place(U32.is_eq(N.Other(r), 1), 1n+k), S.Bytes(id)), +op: S.Yes(S.Nats.has(N.Tasks.open(Gv.Tasks.give(l, As.Gives(xs, l), N.All.tasks(a))), id))) -> N.Taken(N.Turn{g, q, s, r, e, w}, 1n+l, bs, id):
  match z:
    case True{}:
      +jl = K.eq.nat(j, l, ez)
      Empty.absurd(N.Taken(N.Turn{g, q, s, r, e, w}, 1n+l, bs, id), taken.own(g, r, e, w, w0, l, a, cs, bs, xs, ts0, zs, m, k, id, h, sh, rd, (%jl : As.Takes(zs, m, _, k); tk), (%jl : Bt.Slot.is(bs, N.Prog.two(g), _, Bt.Place(U32.is_eq(N.Other(r), 1), 1n+k), S.Bytes(id)); sl), op))
    case False{}:
      (zs, (m, (j, (k, ((next(l, j, lj, ez), jw), (sh, (rd, (tk, sl))))))))

# LEMMA. An offer that is open yet is taken from one of the lanes after l
def taken(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +l: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +xs: Ls.Words(), +ts0: T.Tasks(), +id: Nat, hl: Last(g, r, e, w0, l, a, cs, bs, xs, w, ts0), h: N.Taken(N.Turn{g, q, s, r, e, w}, l, bs, id),
    +op: S.Yes(S.Nats.has(N.Tasks.open(Gv.Tasks.give(l, As.Gives(xs, l), N.All.tasks(a))), id))) -> N.Taken(N.Turn{g, q, s, r, e, w}, 1n+l, bs, id):
  match h:
    case (+zs, (+m, (+j, (+k, ((+a1, +a2), (a3, (a4, (+a5, +a6)))))))):
      taken.if(Nat.is_eq(j, l), g, q, s, r, e, w, w0, l, a, cs, bs, xs, ts0, zs, m, j, k, id, {==}, hl, a1, a2, a3, a4, a5, a6, op)

# Open offers, and the flags of the records
# -----------------------------------------

# each number of xs is one of ys
def Subs(xs: T.Nats(), +ys: T.Nats()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+x, rest}:
      Gc.And(S.Yes(S.Nats.has(ys, x)), Subs(rest, ys))

def subs.more(xs: T.Nats(), +y: Nat, +ys: T.Nats(), h: Subs(xs, ys)) -> Subs(xs, Con{y, ys}):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{a, b}:
      (or.right(Nat.is_eq(x, y), S.Nats.has(ys, x), a), subs.more(rest, y, ys, b))

def subs(xs: T.Nats()) -> Subs(xs, xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      (or.left(Nat.is_eq(x, x), S.Nats.has(rest, x), K.eq.refl(x)), subs.more(rest, x, rest, subs(rest)))

def Opened(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, +ow: T.Nats(), +bs: Mm.Buffers, +id: Nat) -> Data:
  Gc.Alt(S.Yes(Bool.not(S.Nats.has(ow, id))), N.Taken(N.Turn{g, q, s, r, e, w}, l, bs, id))

def opened.if(c: Bool, +x: Nat, +rest: T.Nats(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, +ow: T.Nats(), +bs: Mm.Buffers, +id: Nat, +ec: {Nat.is_eq(id, x) == c : Bool}, a: Opened(g, q, s, r, e, w, l, ow, bs, x), i: S.Yes(Bool.or(c, S.Nats.has(rest, id))), f: S.Yes(S.Nats.has(rest, id)) -> Opened(g, q, s, r, e, w, l, ow, bs, id)) -> Opened(g, q, s, r, e, w, l, ow, bs, id):
  match c:
    case True{}:
      %Equal.sym(Nat, id, x, K.eq.nat(id, x, ec)) : Opened(g, q, s, r, e, w, l, ow, bs, _)
      a
    case False{}:
      f(i)

def opened.at(ids: T.Nats(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, +ow: T.Nats(), +bs: Mm.Buffers, +id: Nat, h: N.Opens.now(ids, N.Turn{g, q, s, r, e, w}, l, ow, bs), i: S.Yes(S.Nats.has(ids, id))) -> Opened(g, q, s, r, e, w, l, ow, bs, id):
  match ids h:
    case Nil{} _:
      K.ff(Opened(g, q, s, r, e, w, l, ow, bs, id), i)
    case Con{+x, +rest} Tuple{a, +b}:
      opened.if(Nat.is_eq(id, x), x, rest, g, q, s, r, e, w, l, ow, bs, id, {==}, a, i, z => opened.at(rest, g, q, s, r, e, w, l, ow, bs, id, b, z))

def opened.next(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +l: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +xs: Ls.Words(), +ts0: T.Tasks(), +ow: T.Nats(), +id: Nat, hl: Last(g, r, e, w0, l, a, cs, bs, xs, w, ts0), +op: S.Yes(S.Nats.has(N.Tasks.open(Gv.Tasks.give(l, As.Gives(xs, l), N.All.tasks(a))), id)),
    h: Opened(g, q, s, r, e, w, l, ow, bs, id)) -> Opened(g, q, s, r, e, w, 1n+l, ow, bs, id):
  match h:
    case Inl{b}:
      Inl{b}
    case Inr{t}:
      Inr{taken(g, q, s, r, e, w, w0, l, a, cs, bs, xs, ts0, id, hl, t, op)}

def opens(ids: T.Nats(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +l: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +xs: Ls.Words(), +ts0: T.Tasks(), +ow: T.Nats(), +hl: Last(g, r, e, w0, l, a, cs, bs, xs, w, ts0), +h: N.Opens.now(N.Tasks.open(N.All.tasks(a)), N.Turn{g, q, s, r, e, w}, l, ow, bs),
    i: Subs(ids, N.Tasks.open(Gv.Tasks.give(l, As.Gives(xs, l), N.All.tasks(a))))) -> N.Opens.now(ids, N.Turn{g, q, s, r, e, w}, 1n+l, ow, bs):
  match ids i:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{+op, b}:
      (opened.next(g, q, s, r, e, w, w0, l, a, cs, bs, xs, ts0, ow, x, hl, op, opened.at(N.Tasks.open(N.All.tasks(a)), g, q, s, r, e, w, l, ow, bs, x, h, was(N.All.tasks(a), l, As.Gives(xs, l), x, op))), opens(rest, g, q, s, r, e, w, w0, l, a, cs, bs, xs, ts0, ow, hl, h, b))

def flags.open(ids: T.Nats(), +ts: T.Tasks(), +l: Nat, +n: Nat, +ls: T.Nats(), +bs: Mm.Buffers, +h: N.Flags.now(N.Tasks.open(ts), ls, bs), i: Subs(ids, N.Tasks.open(Gv.Tasks.give(l, n, ts)))) -> N.Flags.now(ids, ls, bs):
  match ids i:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{+op, b}:
      (Op.flag.at(N.Tasks.open(ts), x, ls, bs, h, was(ts, l, n, x, op)), flags.open(rest, ts, l, n, ls, bs, h, b))

def flags.join(+ow: T.Nats(), +ts: T.Tasks(), +l: Nat, +n: Nat, +ls: T.Nats(), +bs: Mm.Buffers, h: Gc.And(N.Flags.now(ow, ls, bs), N.Flags.now(N.Tasks.open(ts), ls, bs))) -> N.Flags.now(L.On(ow, N.Tasks.open(Gv.Tasks.give(l, n, ts))), ls, bs):
  match h:
    case (a, +b):
      Op.flags.join(ow, N.Tasks.open(Gv.Tasks.give(l, n, ts)), ls, bs, a, flags.open(N.Tasks.open(Gv.Tasks.give(l, n, ts)), ts, l, n, ls, bs, b, subs(N.Tasks.open(Gv.Tasks.give(l, n, ts)))))

def flags(+ts: T.Tasks(), +l: Nat, +n: Nat, +bs: Mm.Buffers, h: N.Flags.now(L.On(S.Tasks.owns(ts), N.Tasks.open(ts)), N.Tasks.lefts(ts), bs)) -> N.Flags.now(L.On(S.Tasks.owns(Gv.Tasks.give(l, n, ts)), N.Tasks.open(Gv.Tasks.give(l, n, ts))), N.Tasks.lefts(Gv.Tasks.give(l, n, ts)), bs):
  +us = Gv.Tasks.give(l, n, ts)
  %Equal.sym(T.Nats(), S.Tasks.owns(us), S.Tasks.owns(ts), Gv.owns(ts, l, n)) : N.Flags.now(L.On(_, N.Tasks.open(us)), N.Tasks.lefts(us), bs)
  %Equal.sym(T.Nats(), N.Tasks.lefts(us), N.Tasks.lefts(ts), Gv.lefts(ts, l, n)) : N.Flags.now(L.On(S.Tasks.owns(ts), N.Tasks.open(us)), _, bs)
  flags.join(S.Tasks.owns(ts), ts, l, n, N.Tasks.lefts(ts), bs, Op.flags.parts(S.Tasks.owns(ts), N.Tasks.open(ts), N.Tasks.lefts(ts), bs, h))

# the words 2 and 3 of the offers: who has one takes none, and what is open yet is not one that the lane l gives
def fresh.next(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +l: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +xs: Ls.Words(), +ts0: T.Tasks(), +ow: T.Nats(), +id: Nat, hl: Last(g, r, e, w0, l, a, cs, bs, xs, w, ts0), +i: Gc.Alt(S.Yes(S.Nats.has(ow, id)), S.Yes(S.Nats.has(N.Tasks.open(Gv.Tasks.give(l, As.Gives(xs, l), N.All.tasks(a))), id))),
    h: N.Fresh.one(N.Turn{g, q, s, r, e, w}, l, ow, bs, id)) -> N.Fresh.one(N.Turn{g, q, s, r, e, w}, 1n+l, ow, bs, id):
  match i h:
    case _ Inl{b}:
      Inl{b}
    case _ Inr{Inr{b}}:
      Inr{Inr{b}}
    case Inl{o} Inr{Inl{Tuple{+n, t}}}:
      K.ft(N.Fresh.one(N.Turn{g, q, s, r, e, w}, 1n+l, ow, bs, id), Equal.trans(Bool, True{}, S.Nats.has(ow, id), False{}, Equal.sym(Bool, S.Nats.has(ow, id), True{}, o), K.not.t(S.Nats.has(ow, id), n)))
    case Inr{o} Inr{Inl{Tuple{+n, t}}}:
      Inr{Inl{(n, taken(g, q, s, r, e, w, w0, l, a, cs, bs, xs, ts0, id, hl, t, o))}}

def fresh.owns(js: T.Nats(), +ow: T.Nats(), +us: T.Nats(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +l: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +xs: Ls.Words(), +ts0: T.Tasks(), +hl: Last(g, r, e, w0, l, a, cs, bs, xs, w, ts0), i: Subs(js, ow), h: N.Fresh.now(js, N.Turn{g, q, s, r, e, w}, l, ow, bs), f: N.Fresh.now(us, N.Turn{g, q, s, r, e, w}, 1n+l, ow, bs)) ->
  N.Fresh.now(L.On(js, us), N.Turn{g, q, s, r, e, w}, 1n+l, ow, bs):
  match js i h:
    case Nil{} _ _:
      f
    case Con{+x, +rest} Tuple{+o, i} Tuple{b, h}:
      (fresh.next(g, q, s, r, e, w, w0, l, a, cs, bs, xs, ts0, ow, x, hl, Inl{o}, b), fresh.owns(rest, ow, us, g, q, s, r, e, w, w0, l, a, cs, bs, xs, ts0, hl, i, h, f))

def fresh.open(js: T.Nats(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +l: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +xs: Ls.Words(), +ts0: T.Tasks(), +ow: T.Nats(), +hl: Last(g, r, e, w0, l, a, cs, bs, xs, w, ts0), i: Subs(js, N.Tasks.open(Gv.Tasks.give(l, As.Gives(xs, l), N.All.tasks(a)))), +h: N.Fresh.now(N.Tasks.open(N.All.tasks(a)), N.Turn{g, q, s, r, e, w}, l, ow, bs)) ->
  N.Fresh.now(js, N.Turn{g, q, s, r, e, w}, 1n+l, ow, bs):
  match js i:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{+o, i}:
      (fresh.next(g, q, s, r, e, w, w0, l, a, cs, bs, xs, ts0, ow, x, hl, Inr{o}, Op.fresh.at(N.Tasks.open(N.All.tasks(a)), x, N.Turn{g, q, s, r, e, w}, l, ow, bs, h, was(N.All.tasks(a), l, As.Gives(xs, l), x, o))), fresh.open(rest, g, q, s, r, e, w, w0, l, a, cs, bs, xs, ts0, ow, hl, i, h))

def fresh.both(+us: T.Nats(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +l: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +xs: Ls.Words(), +ts0: T.Tasks(), +ow: T.Nats(), +hl: Last(g, r, e, w0, l, a, cs, bs, xs, w, ts0), i: Subs(us, N.Tasks.open(Gv.Tasks.give(l, As.Gives(xs, l), N.All.tasks(a)))),
  h: Gc.And(N.Fresh.now(ow, N.Turn{g, q, s, r, e, w}, l, ow, bs), N.Fresh.now(N.Tasks.open(N.All.tasks(a)), N.Turn{g, q, s, r, e, w}, l, ow, bs))) -> N.Fresh.now(L.On(ow, us), N.Turn{g, q, s, r, e, w}, 1n+l, ow, bs):
  match h:
    case Tuple{x, +y}:
      fresh.owns(ow, ow, us, g, q, s, r, e, w, w0, l, a, cs, bs, xs, ts0, hl, subs(ow), x, fresh.open(us, g, q, s, r, e, w, w0, l, a, cs, bs, xs, ts0, ow, hl, i, y))

def fresh(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +l: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +xs: Ls.Words(), +ts0: T.Tasks(), +hl: Last(g, r, e, w0, l, a, cs, bs, xs, w, ts0), h: N.Fresh.now(L.On(S.Tasks.owns(N.All.tasks(a)), N.Tasks.open(N.All.tasks(a))), N.Turn{g, q, s, r, e, w}, l, S.Tasks.owns(N.All.tasks(a)), bs)) ->
  N.Fresh.now(L.On(S.Tasks.owns(Gv.Tasks.give(l, As.Gives(xs, l), N.All.tasks(a))), N.Tasks.open(Gv.Tasks.give(l, As.Gives(xs, l), N.All.tasks(a)))), N.Turn{g, q, s, r, e, w}, 1n+l, S.Tasks.owns(Gv.Tasks.give(l, As.Gives(xs, l), N.All.tasks(a))), bs):
  +ts = N.All.tasks(a)
  +n = As.Gives(xs, l)
  +us = N.Tasks.open(Gv.Tasks.give(l, n, ts))
  %Equal.sym(T.Nats(), S.Tasks.owns(Gv.Tasks.give(l, n, ts)), S.Tasks.owns(ts), Gv.owns(ts, l, n)) : N.Fresh.now(L.On(_, us), N.Turn{g, q, s, r, e, w}, 1n+l, _, bs)
  fresh.both(us, g, q, s, r, e, w, w0, l, a, cs, bs, xs, ts0, S.Tasks.owns(ts), hl, subs(us), Op.fresh.parts(S.Tasks.owns(ts), N.Tasks.open(ts), N.Turn{g, q, s, r, e, w}, l, S.Tasks.owns(ts), bs, h))

# What a lane still has to say
# ----------------------------

def Late(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: Nat, +ts: T.Tasks(), +bs: Mm.Buffers, +id: Nat) -> Data:
  Gc.Alt(S.Yes(Bool.not(S.Nats.has(N.Tasks.open(ts), id))), N.Taken(N.Turn{g, q, s, r, e, w}, o, bs, id))

def late.if(z: Bool, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +l: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +xs: Ls.Words(), +ts0: T.Tasks(), +id: Nat, hl: Last(g, r, e, w0, l, a, cs, bs, xs, w, ts0), +ez: {S.Nats.has(N.Tasks.open(Gv.Tasks.give(l, As.Gives(xs, l), N.All.tasks(a))), id) == z : Bool},
    h: Late(g, q, s, r, e, w, l, N.All.tasks(a), bs, id)) -> Late(g, q, s, r, e, w, 1n+l, Gv.Tasks.give(l, As.Gives(xs, l), N.All.tasks(a)), bs, id):
  match z h:
    case False{} _:
      Inl{Op.no.yes(S.Nats.has(N.Tasks.open(Gv.Tasks.give(l, As.Gives(xs, l), N.All.tasks(a))), id), ez)}
    case True{} Inr{t}:
      Inr{taken(g, q, s, r, e, w, w0, l, a, cs, bs, xs, ts0, id, hl, t, ez)}
    case True{} Inl{+b}:
      K.ff(Late(g, q, s, r, e, w, 1n+l, Gv.Tasks.give(l, As.Gives(xs, l), N.All.tasks(a)), bs, id),
        Equal.trans(Bool, False{}, S.Nats.has(N.Tasks.open(N.All.tasks(a)), id), True{}, Equal.sym(Bool, S.Nats.has(N.Tasks.open(N.All.tasks(a)), id), False{}, K.not.t(S.Nats.has(N.Tasks.open(N.All.tasks(a)), id), b)), was(N.All.tasks(a), l, As.Gives(xs, l), id, ez)))

def Reason(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: Nat, +ts: T.Tasks(), +vs: T.Nats(), +bs: Mm.Buffers, +id: Nat, +x: U32) -> Data:
  Gc.Alt(Gc.And(Gc.And({x == 3 : U32}, S.Yes(Bool.not(S.Nats.has(vs, id)))), Late(g, q, s, r, e, w, o, ts, bs, id)), Gc.And({x == 2 : U32}, Gc.Alt(S.Yes(S.Nats.has(vs, id)), S.Yes(Bool.not(S.Nats.has(S.Tasks.wants(ts), id))))))

def reason(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +l: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +xs: Ls.Words(), +ts0: T.Tasks(), +vs: T.Nats(), +id: Nat, +x: U32, hl: Last(g, r, e, w0, l, a, cs, bs, xs, w, ts0), h: Reason(g, q, s, r, e, w, l, N.All.tasks(a), vs, bs, id, x)) ->
    Reason(g, q, s, r, e, w, 1n+l, Gv.Tasks.give(l, As.Gives(xs, l), N.All.tasks(a)), vs, bs, id, x):
  match h:
    case Inl{(b, c)}:
      Inl{(b, late.if(S.Nats.has(N.Tasks.open(Gv.Tasks.give(l, As.Gives(xs, l), N.All.tasks(a))), id), g, q, s, r, e, w, w0, l, a, cs, bs, xs, ts0, id, hl, {==}, c))}
    case Inr{(k, Inl{b})}:
      Inr{(k, Inl{b})}
    case Inr{(k, Inr{b})}:
      Inr{(k, Inr{(%Equal.sym(T.Nats(), S.Tasks.wants(Gv.Tasks.give(l, As.Gives(xs, l), N.All.tasks(a))), S.Tasks.wants(N.All.tasks(a)), Gv.wants(N.All.tasks(a), l, As.Gives(xs, l))) : S.Yes(Bool.not(S.Nats.has(_, id))); b)})}

def echo(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +l: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +xs: Ls.Words(), +ts0: T.Tasks(), +vs: T.Nats(), +ns: List<&2, Gc.Spot>, +v: Mm.Buffers, hl: Last(g, r, e, w0, l, a, cs, bs, xs, w, ts0),
    h: N.Echo.now(N.Turn{g, q, s, r, e, w}, l, N.Prog.two(g), v, bs, ns, N.All.tasks(a), vs)) -> N.Echo.now(N.Turn{g, q, s, r, e, w}, 1n+l, N.Prog.two(g), v, bs, ns, Gv.Tasks.give(l, As.Gives(xs, l), N.All.tasks(a)), vs):
  match h:
    case Inl{b}:
      Inl{b}
    case Inr{(+id, (+i, (+x, (b, (c, (d, (n, (o, u))))))))}:
      Inr{(id, (i, (x, (b, (c, (d, (n, ((%Equal.sym(T.Nats(), S.Tasks.owns(Gv.Tasks.give(l, As.Gives(xs, l), N.All.tasks(a))), S.Tasks.owns(N.All.tasks(a)), Gv.owns(N.All.tasks(a), l, As.Gives(xs, l))) : S.Yes(Bool.not(S.Nats.has(_, id))); o),
        reason(g, q, s, r, e, w, w0, l, a, cs, bs, xs, ts0, vs, id, x, hl, u)))))))))}

# The other lanes
# ---------------

def lane.free(+two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +ns: List<&2, Gc.Spot>, +vs: T.Nats(), +j: Nat, +ls: T.Nats(), +ds: T.Nats(), +ws: T.Nats(), +us: T.Nats(), +os: T.Nats(), +ps: T.Nats(), +ea: {ls == ds : T.Nats()}, +ew: {ws == us : T.Nats()}, +eo: {os == ps : T.Nats()}, h: Gc.Alt(S.Yes(S.Nats.has(ls, j)), N.Lane.free(two, v, bs, ns, os, ws, vs))) -> Gc.Alt(S.Yes(S.Nats.has(ds, j)), N.Lane.free(two, v, bs, ns, ps, us, vs)):
  %ea : Gc.Alt(S.Yes(S.Nats.has(_, j)), N.Lane.free(two, v, bs, ns, ps, us, vs))
  %ew : Gc.Alt(S.Yes(S.Nats.has(ls, j)), N.Lane.free(two, v, bs, ns, ps, _, vs))
  %eo : Gc.Alt(S.Yes(S.Nats.has(ls, j)), N.Lane.free(two, v, bs, ns, _, ws, vs))
  h

def lane.piece(+g: N.Prog, +e: U32, +j: Nat, +cs: S.Cells, +bs: Mm.Buffers, +v: Mm.Buffers, +p: U32, +k: U32, +c: U32, +ls: T.Nats(), +ds: T.Nats(), +ea: {ls == ds : T.Nats()}, h: N.Piece.now(g, e, j, cs, bs, v, p, k, c, S.Nats.has(ls, 1n+j))) -> N.Piece.now(g, e, j, cs, bs, v, p, k, c, S.Nats.has(ds, 1n+j)):
  %ea : N.Piece.now(g, e, j, cs, bs, v, p, k, c, S.Nats.has(_, 1n+j))
  h

def lanes(n: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +l: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +xs: Ls.Words(), +ts0: T.Tasks(), +vs: T.Nats(), +p: U32, +k: U32, +c: U32, +hl: Last(g, r, e, w0, l, a, cs, bs, xs, w, ts0),
    h: N.Lanes.now(n, N.Turn{g, q, s, r, e, w}, g, e, l, N.All.tasks(a), vs, cs, bs, p, k, c)) -> N.Lanes.now(n, N.Turn{g, q, s, r, e, w}, g, e, 1n+l, Gv.Tasks.give(l, As.Gives(xs, l), N.All.tasks(a)), vs, cs, bs, p, k, c):
  match n h:
    case 0n _:
      Unit{}
    case 1n+(+j) Tuple{Tuple{+v, Tuple{b, Inl{d}}}, more}:
      ((v, (b, Inl{d})), lanes(j, g, q, s, r, e, w, w0, l, a, cs, bs, xs, ts0, vs, p, k, c, hl, more))
    case 1n+(+j) Tuple{Tuple{+v, Tuple{b, Inr{Tuple{d, Tuple{f, Tuple{ec, Tuple{fr, pi}}}}}}}, more}:
      +ts = N.All.tasks(a)
      +us = Gv.Tasks.give(l, As.Gives(xs, l), ts)
      +ea = Equal.sym(T.Nats(), S.Tasks.lanes(us), S.Tasks.lanes(ts), Gv.lanes(ts, l, As.Gives(xs, l)))
      +ew = Equal.sym(T.Nats(), S.Tasks.wants(us), S.Tasks.wants(ts), Gv.wants(ts, l, As.Gives(xs, l)))
      +eo = Equal.sym(T.Nats(), S.Tasks.owns(us), S.Tasks.owns(ts), Gv.owns(ts, l, As.Gives(xs, l)))
      ((v, (b, Inr{(d, (f, (echo(g, q, s, r, e, w, w0, l, a, cs, bs, xs, ts0, vs, N.Cells.notes(cs), v, hl, ec), (lane.free(N.Prog.two(g), v, bs, N.Cells.notes(cs), vs, 1n+j, S.Tasks.lanes(ts), S.Tasks.lanes(us), S.Tasks.wants(ts), S.Tasks.wants(us), S.Tasks.owns(ts), S.Tasks.owns(us), ea, ew, eo, fr), lane.piece(g, e, j, cs, bs, v, p, k, c, S.Tasks.lanes(ts), S.Tasks.lanes(us), ea, pi)))))})),
        lanes(j, g, q, s, r, e, w, w0, l, a, cs, bs, xs, ts0, vs, p, k, c, hl, more))

# The words that a lane still owes
# --------------------------------

def Bytes.word(+a: Nat) -> U32:
  U32{WCon{False{}, WCon{False{}, WCon{False{}, Nu.from(29n, a)}}}}

def bytes.word(+a: Nat) -> {S.Bytes(a) == Bytes.word(a) : U32}:
  %Equal.sym(U32, S.Bytes(a), Gr.U(Mn.T(3n, a)), Mn.bytes(a)) : {_ == Bytes.word(a) : U32}
  %Equal.sym(Word(32n), Nu.from(32n, Nat.double(Nat.double(Nat.double(a)))), WCon{False{}, Nu.from(31n, Nat.double(Nat.double(a)))}, Qn.from.double(Nat.double(Nat.double(a)), 31n)) : {U32{_} == Bytes.word(a) : U32}
  %Equal.sym(Word(31n), Nu.from(31n, Nat.double(Nat.double(a))), WCon{False{}, Nu.from(30n, Nat.double(a))}, Qn.from.double(Nat.double(a), 30n)) : {U32{WCon{False{}, _}} == Bytes.word(a) : U32}
  %Equal.sym(Word(30n), Nu.from(30n, Nat.double(a)), WCon{False{}, Nu.from(29n, a)}, Qn.from.double(a, 29n)) : {U32{WCon{False{}, WCon{False{}, _}}} == Bytes.word(a) : U32}
  {==}

# the bit 2 of the word says which half of the record it is for
def Owed(+id: Nat, +b: U32) -> U32:
  U32.add(S.Bytes(id), U32.shln(U32.add(2, b), 2n))

def owed.bit(z: Bool, +id: Nat) -> {As.Bit(2n, Owed(id, Me.Bit(z))) == z : Bool}:
  match z:
    case False{}:
      %Equal.sym(U32, S.Bytes(id), Bytes.word(id), bytes.word(id)) : {As.Bit(2n, U32.add(_, 8)) == False{} : Bool}
      {==}
    case True{}:
      %Equal.sym(U32, S.Bytes(id), Bytes.word(id), bytes.word(id)) : {As.Bit(2n, U32.add(_, 12)) == True{} : Bool}
      {==}

def other.bit(z: Bool) -> {N.Other(Me.Bit(z)) == Me.Bit(Bool.not(z)) : U32}:
  match z:
    case False{}:
      {==}
    case True{}:
      {==}

def not.self(-G: Type, z: Bool, h: {Bool.not(z) == z : Bool}) -> G:
  match z:
    case False{}:
      K.ft(G, h)
    case True{}:
      K.ff(G, h)

# it is not 0
def owed.some(z: Bool, +id: Nat, +nr: Mn.Near(1n+id), +h: {0 == Owed(id, Me.Bit(z)) : U32}) -> Empty:
  match z:
    case False{}:
      K.ft(Empty, Equal.trans(Bool, True{}, U32.is_eq(S.Bytes(1n+id), 0), False{}, (%Mn.bytes.add(id, 1n) : {True{} == U32.is_eq(_, 0) : Bool}; %h : {True{} == U32.is_eq(_, 0) : Bool}; {==}), Mr.bytes.some(1n+id, nr, K.le.of_zero(id))))
    case True{}:
      K.ff(Empty, Equal.trans(Bool, False{}, As.Bit(2n, Owed(id, 1)), True{}, Equal.cong(U32, Bool, x => As.Bit(2n, x), 0, Owed(id, 1), h), owed.bit(True{}, id)))

def lane.word(+bs: Mm.Buffers, +two: Nat, +l: Nat, +i: Nat, +x: U32, +y: U32, +sm: Sw.Small(two), a: N.Lane.link(bs, two, l, Gr.U(i), x), b: N.Lane.link(bs, two, l, Gr.U(i), y)) -> {x == y : U32}:
  match a b:
    case Tuple{+u, Tuple{c, d}} Tuple{+v, Tuple{f, h}}:
      Ls.word(bs, two, l, i, x, y, Sw.link.slot(bs, l, two, u, i, x, Ln.fits(two, sm), c, d), Sw.link.slot(bs, l, two, v, i, y, Ln.fits(two, sm), f, h))

def quits.at(+z: Bool, +bs: Mm.Buffers, +two: Nat, +l: Nat, +id: Nat, +sm: Sw.Small(two), +nr: Mn.Near(1n+id), h: C.Quits(bs, two, l, Me.Bit(z)), k: N.Lane.link(bs, two, l, G.At.echo(), Owed(id, Me.Bit(z)))) -> Empty:
  match h:
    case Inl{a}:
      owed.some(z, id, nr, lane.word(bs, two, l, 104n, 0, Owed(id, Me.Bit(z)), sm, a, k))
    case Inr{(+i, a)}:
      +e = {lane.word(bs, two, l, 104n, Owed(i, N.Other(Me.Bit(z))), Owed(id, Me.Bit(z)), sm, a, k) : {Owed(i, N.Other(Me.Bit(z))) == Owed(id, Me.Bit(z)) : U32}}
      not.self(Empty, z, Equal.trans(Bool, Bool.not(z), As.Bit(2n, Owed(i, Me.Bit(Bool.not(z)))), z, Equal.sym(Bool, As.Bit(2n, Owed(i, Me.Bit(Bool.not(z)))), Bool.not(z), owed.bit(Bool.not(z), i)),
        Equal.trans(Bool, As.Bit(2n, Owed(i, Me.Bit(Bool.not(z)))), As.Bit(2n, Owed(id, Me.Bit(z))), z, (%other.bit(z) : {As.Bit(2n, Owed(i, _)) == As.Bit(2n, Owed(id, Me.Bit(z))) : Bool}; Equal.cong(U32, Bool, x => As.Bit(2n, x), Owed(i, N.Other(Me.Bit(z))), Owed(id, Me.Bit(z)), e)), owed.bit(z, id))))

# LEMMA. The lane that owes the bank r nothing owes no value there
def quits(+bs: Mm.Buffers, +two: Nat, +l: Nat, +r: U32, +id: Nat, +hr: S.Yes(U32.is_lt(r, 2)), +sm: Sw.Small(two), +nr: Mn.Near(1n+id), h: C.Quits(bs, two, l, r), k: N.Lane.link(bs, two, l, G.At.echo(), Owed(id, r))) -> Empty:
  +e = Equal.sym(U32, Me.Bit(U32.is_eq(r, 1)), r, Br.bit.of(r, hr))
  quits.at(U32.is_eq(r, 1), bs, two, l, id, sm, nr, (%e : C.Quits(bs, two, l, _); h), (%e : N.Lane.link(bs, two, l, G.At.echo(), Owed(id, _)); k))

def word.if(z: Bool, +bs: Mm.Buffers, +two: Nat, +l: Nat, +r: U32, +e: U32, +id: Nat, +j: Nat, +x: U32, +ez: {Nat.is_eq(j, l) == z : Bool}, w: N.Word.quiet(bs, id, U32.add(2, r)), +hr: S.Yes(U32.is_lt(r, 2)), +sm: Sw.Small(two), +nr: Mn.Near(1n+id), h: C.Quits(bs, two, l, r), +a: Gc.Le(l, j), b: Gc.Le(1n+j, N.Lanes.most()), c: N.Lane.link(bs, two, j, G.At.epoch(), e),
    d: N.Lane.link(bs, two, j, G.At.echo(), Owed(id, r)), f: N.Lane.link(bs, two, j, U32.inc(G.At.echo()), x)) -> N.Word.comes(bs, two, e, 1n+l, id, U32.add(2, r), x):
  match z:
    case True{}:
      Empty.absurd(N.Word.comes(bs, two, e, 1n+l, id, U32.add(2, r), x), quits(bs, two, l, r, id, hr, sm, nr, h, (%K.eq.nat(j, l, ez) : N.Lane.link(bs, two, _, G.At.echo(), Owed(id, r)); d)))
    case False{}:
      Inr{(w, (j, (next(l, j, a, ez), (b, (c, (d, f))))))}

def word(+bs: Mm.Buffers, +two: Nat, +l: Nat, +r: U32, +e: U32, +id: Nat, +x: U32, +hr: S.Yes(U32.is_lt(r, 2)), +sm: Sw.Small(two), +nr: Mn.Near(1n+id), q: C.Quits(bs, two, l, r), h: N.Word.comes(bs, two, e, l, id, U32.add(2, r), x)) -> N.Word.comes(bs, two, e, 1n+l, id, U32.add(2, r), x):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{(w, (+j, (a, (b, (c, (d, f))))))}:
      word.if(Nat.is_eq(j, l), bs, two, l, r, e, id, j, x, {==}, w, hr, sm, nr, q, a, b, c, d, f)

# The values
# ----------

def Id(x: S.Said) -> Nat:
  match x:
    case S.Said{id, _, _}:
      id

def said(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, cs: S.Cells, +bs: Mm.Buffers, x: S.Said, +hr: S.Yes(U32.is_lt(r, 2)), +sm: Sw.Small(N.Prog.two(g)), +qu: C.Quits(bs, N.Prog.two(g), l, r), nr: Mn.Near(1n+Id(x)), h: N.Said.now(N.Turn{g, q, s, r, e, w}, l, cs, bs, x)) -> N.Said.now(N.Turn{g, q, s, r, e, w}, 1n+l, cs, bs, x):
  match cs x nr h:
    case S.Cells{_, _, _, _} S.Said{+id, _, _} +n Tuple{a, Tuple{b, c}}:
      (word(bs, N.Prog.two(g), l, r, e, id, 2, hr, sm, n, qu, a), (b, c))

def saids.each(ss: List<&2, S.Said>, +a: S.All, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, +cs: S.Cells, +bs: Mm.Buffers, +hr: S.Yes(U32.is_lt(r, 2)), +sm: Sw.Small(N.Prog.two(g)), +qu: C.Quits(bs, N.Prog.two(g), l, r), +nt: Notes(a, cs, N.Prog.layout(g), bs), i: Subs(S.Said.ids(ss), S.Said.ids(N.All.said(a))),
    h: N.Saids.each(ss, N.Turn{g, q, s, r, e, w}, l, cs, bs)) -> N.Saids.each(ss, N.Turn{g, q, s, r, e, w}, 1n+l, cs, bs):
  match ss i h:
    case Nil{} _ _:
      Unit{}
    case Con{S.Said{+id, +o, +y}, +rest} Tuple{b, c} Tuple{d, f}:
      (said(g, q, s, r, e, w, l, cs, bs, S.Said{id, o, y}, hr, sm, qu, near(a, cs, N.Prog.layout(g), bs, id, nt, number.said(a, id, b)), d), saids.each(rest, a, g, q, s, r, e, w, l, cs, bs, hr, sm, qu, nt, c, f))

def saids(+ss: List<&2, S.Said>, +a: S.All, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, +cs: S.Cells, +bs: Mm.Buffers, +hr: S.Yes(U32.is_lt(r, 2)), +sm: Sw.Small(N.Prog.two(g)), +qu: C.Quits(bs, N.Prog.two(g), l, r), +nt: Notes(a, cs, N.Prog.layout(g), bs), i: Subs(S.Said.ids(ss), S.Said.ids(N.All.said(a))),
    h: N.Saids.now(ss, N.Turn{g, q, s, r, e, w}, l, cs, bs)) -> N.Saids.now(ss, N.Turn{g, q, s, r, e, w}, 1n+l, cs, bs):
  match h:
    case (x, b):
      (x, saids.each(ss, a, g, q, s, r, e, w, l, cs, bs, hr, sm, qu, nt, i, b))

# The tasks of the other lanes
# ----------------------------

def or.no(b: Bool, h: {Bool.or(b, False{}) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      {==}

def not.lane(+l: Nat, +m: Nat, +h: {S.Nats.has([m], l) == False{} : Bool}) -> {Nat.is_eq(m, l) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_eq(m, l), Nat.is_eq(l, m), False{}, Qn.neq.sym(m, l), or.no(Nat.is_eq(l, m), h))

def due(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, +cs: S.Cells, +bs: Mm.Buffers, u: S.Task, ne: {S.Nats.has(S.Tasks.lanes([u]), l) == False{} : Bool}, h: N.Task.due(N.Turn{g, q, s, r, e, w}, l, cs, bs, u)) -> N.Task.due(N.Turn{g, q, s, r, e, w}, 1n+l, cs, bs, u):
  match u ne h:
    case S.Task{Some{S.Own{+id, +f, +fs}}, S.Hand.runs{+m}, +p, +es} +no Tuple{Tuple{Tuple{+a, b}, wt}, c}:
      (((next(l, m, a, not.lane(l, m, no)), b), wt), c)
    case S.Task{None{}, _, _, _} _ h0:
      h0
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.leaves{_}, _, _} _ h0:
      h0
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.left{}, _, _} _ h0:
      h0
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.parks{}, _, _} _ h0:
      h0

def task(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, +vs: T.Nats(), +cs: S.Cells, +bs: Mm.Buffers, +u: S.Task, +ne: {S.Nats.has(S.Tasks.lanes([u]), l) == False{} : Bool}, h: N.Task.now.far(ix, N.Turn{g, q, s, r, e, w}, l, vs, cs, bs, u)) -> N.Task.now.far(ix, N.Turn{g, q, s, r, e, w}, 1n+l, vs, cs, bs, u):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Inl{a}}:
      Inr{Inl{due(g, q, s, r, e, w, l, cs, bs, u, ne, a)}}
    case Inr{Inr{a}}:
      Inr{Inr{a}}

def tasks.if(+ix: Maybe<&2, N.Far>, z: Bool, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, +vs: T.Nats(), +cs: S.Cells, +bs: Mm.Buffers, +u: S.Task, +rest: T.Tasks(), +ez: {S.Nats.has(S.Tasks.lanes([u]), l) == z : Bool}, h: N.Task.now.far(ix, N.Turn{g, q, s, r, e, w}, l, vs, cs, bs, u), more: N.Tasks.now.far(ix, C.Less(l, rest), N.Turn{g, q, s, r, e, w}, 1n+l, vs, cs, bs)) ->
    N.Tasks.now.far(ix, Bool.pick(T.Tasks(), z, C.Less(l, rest), Con{u, C.Less(l, rest)}), N.Turn{g, q, s, r, e, w}, 1n+l, vs, cs, bs):
  match z:
    case True{}:
      more
    case False{}:
      (task(ix, g, q, s, r, e, w, l, vs, cs, bs, u, ez, h), more)

def tasks(+ix: Maybe<&2, N.Far>, us: T.Tasks(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, +vs: T.Nats(), +cs: S.Cells, +bs: Mm.Buffers, h: N.Tasks.now.far(ix, us, N.Turn{g, q, s, r, e, w}, l, vs, cs, bs)) -> N.Tasks.now.far(ix, C.Less(l, us), N.Turn{g, q, s, r, e, w}, 1n+l, vs, cs, bs):
  match us h:
    case Nil{} _:
      Unit{}
    case Con{+u, +rest} Tuple{a, b}:
      tasks.if(ix, S.Nats.has(S.Tasks.lanes([u]), l), g, q, s, r, e, w, l, vs, cs, bs, u, rest, {==}, a, tasks(ix, rest, g, q, s, r, e, w, l, vs, cs, bs, b))

# What the dispatch reads
# -----------------------

def zero.sub(p: Nat) -> {Nat.sub(1n+p, 0n) == 1n+Nat.sub(p, 0n) : Nat}:
  match p:
    case 0n:
      {==}
    case 1n+_:
      {==}

def sub.next(l: Nat, w: Nat, h: Gc.Le(1n+l, w)) -> {Nat.sub(w, l) == 1n+Nat.sub(w, 1n+l) : Nat}:
  match l w:
    case +l0 0n:
      K.ff({Nat.sub(0n, l0) == 1n+Nat.sub(0n, 1n+l0) : Nat}, h)
    case 0n 1n+(+p):
      zero.sub(p)
    case 1n+(+k) 1n+(+p):
      sub.next(k, p, h)

def offers(n: Nat, +o: Nat, +l: Nat, +m: Nat, +ts0: T.Tasks(), +ts: T.Tasks(), +lo: Gc.Le(1n+l, o), h: N.Offers.same(n, o, ts0, ts)) -> N.Offers.same(n, o, ts0, Gv.Tasks.give(l, m, ts)):
  match n h:
    case 0n _:
      Unit{}
    case 1n+(+k) Tuple{+a, b}:
      (Equal.trans(T.Nats(), S.Tasks.offers(ts0, o), S.Tasks.offers(ts, o), S.Tasks.offers(Gv.Tasks.give(l, m, ts), o), a, Equal.sym(T.Nats(), S.Tasks.offers(Gv.Tasks.give(l, m, ts), o), S.Tasks.offers(ts, o), Gv.offers(ts, l, m, o, not.same(l, o, lo)))),
        offers(k, 1n+o, l, m, ts0, ts, K.le.succ(1n+l, o, lo), b))

# the lane l is the first of those to come
def Read(+g: N.Prog, +r: U32, +e: U32, +w: Nat, +w0: Nat, +l: Nat, +ts: T.Tasks(), +bs: Mm.Buffers, +ts0: T.Tasks()) -> Data:
  Gc.And(Gc.And(Hp.Ex(U32, m => Hp.Ex(U32, p => Hp.Ex(U32, k => Hp.Ex(U32, c => N.Firsts(bs, N.Prog.two(g), N.Other(r), e, w0, m, p, k, c))))), Gc.And(N.Boards.now(w0, bs, N.Prog.two(g), N.Other(r), e, ts0), N.Lines(Nat.sub(w0, 1n+l), 1n+l, bs, N.Prog.two(g), N.Other(r), e))), Gc.And({S.Tasks.offers(ts0, l) == S.Tasks.offers(ts, l) : T.Nats()}, N.Offers.same(Nat.sub(w, 1n+l), 1n+l, ts0, ts)))

def sub.none(w: Nat, l: Nat, h: Gc.Le(w, l)) -> {Nat.sub(w, 1n+l) == 0n : Nat}:
  match w l:
    case 0n _:
      {==}
    case 1n+(+w) 0n:
      K.ff({Nat.sub(1n+w, 1n) == 0n : Nat}, h)
    case 1n+(+w) 1n+(+l):
      sub.none(w, l, h)

def rest.of(+n: Nat, +l: Nat, +bs: Mm.Buffers, +two: Nat, +b: U32, +e: U32, k: N.Lines(1n+n, l, bs, two, b, e)) -> N.Lines(n, 1n+l, bs, two, b, e):
  match k:
    case (_, r):
      r

def less.of(+w: Nat, +l: Nat, h: {Nat.is_lt(l, w) == False{} : Bool}) -> {Nat.sub(w, 1n+l) == 0n : Nat}:
  sub.none(w, l, K.lt.not(l, w, h))

def lines.if(q: Bool, +w: Nat, +l: Nat, +bs: Mm.Buffers, +two: Nat, +b: U32, +e: U32, +h: {Nat.is_lt(l, w) == q : Bool}, k: N.Lines(Nat.sub(w, l), l, bs, two, b, e)) -> N.Lines(Nat.sub(w, 1n+l), 1n+l, bs, two, b, e):
  match q:
    case True{}:
      rest.of(Nat.sub(w, 1n+l), l, bs, two, b, e, (%sub.next(l, w, K.lt.le(l, w, h)) : N.Lines(_, l, bs, two, b, e); k))
    case False{}:
      %Equal.sym(Nat, Nat.sub(w, 1n+l), 0n, less.of(w, l, h)) : N.Lines(_, 1n+l, bs, two, b, e)
      Unit{}

# the boards of the lanes behind l
def lines(+w: Nat, +l: Nat, +bs: Mm.Buffers, +two: Nat, +b: U32, +e: U32, k: N.Lines(Nat.sub(w, l), l, bs, two, b, e)) -> N.Lines(Nat.sub(w, 1n+l), 1n+l, bs, two, b, e):
  lines.if(Nat.is_lt(l, w), w, l, bs, two, b, e, {==}, k)

def read.of(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +l: Nat, +ts: T.Tasks(), +bs: Mm.Buffers, +lw: Gc.Le(1n+l, w), h: N.Read.now(N.Turn{g, q, s, r, e, w}, l, w0, ts, bs)) -> Hp.Ex(T.Tasks(), ts0 => Read(g, r, e, w, w0, l, ts, bs, ts0)):
  match h:
    case (li, (a, (+ts0, (b, c)))):
      (ts0, ((a, (b, lines(w0, l, bs, N.Prog.two(g), N.Other(r), e, li))), (%sub.next(l, w, lw) : N.Offers.same(_, l, ts0, ts); c)))

def read(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +l: Nat, +m: Nat, +ts: T.Tasks(), +bs: Mm.Buffers, +ts0: T.Tasks(), h: Read(g, r, e, w, w0, l, ts, bs, ts0)) -> N.Read.now(N.Turn{g, q, s, r, e, w}, 1n+l, w0, Gv.Tasks.give(l, m, ts), bs):
  match h:
    case ((a, (b, li)), (_, c)):
      (li, (a, (ts0, (b, offers(Nat.sub(w, 1n+l), 1n+l, l, m, ts0, ts, K.le.refl(1n+l), c)))))

def taker.in(+ts: T.Tasks(), +l: Nat, +m: Nat, +u: S.Task, +ne: {S.Nats.has(S.Tasks.lanes([u]), l) == False{} : Bool}, k: Gv.Keeps(u, l, m), h: N.Task.in(ts, u)) -> N.Task.in(Gv.Tasks.give(l, m, ts), u):
  match k:
    case Inl{+a}:
      K.ff(N.Task.in(Gv.Tasks.give(l, m, ts), u), Equal.trans(Bool, False{}, S.Nats.has(S.Tasks.lanes([u]), l), True{}, Equal.sym(Bool, S.Nats.has(S.Tasks.lanes([u]), l), False{}, ne), a))
    case Inr{+e}:
      %e : N.Task.in(Gv.Tasks.give(l, m, ts), _)
      Gv.in.of(ts, l, m, u, h)

def other.lane(+l: Nat, +j: Nat, +u: S.Task, +e: {S.Tasks.lanes([u]) == [j] : T.Nats()}, +ne: {Nat.is_eq(j, l) == False{} : Bool}) -> {S.Nats.has(S.Tasks.lanes([u]), l) == False{} : Bool}:
  %Equal.sym(T.Nats(), S.Tasks.lanes([u]), [j], e) : {S.Nats.has(_, l) == False{} : Bool}
  %Equal.sym(Bool, Nat.is_eq(l, j), False{}, Equal.trans(Bool, Nat.is_eq(l, j), Nat.is_eq(j, l), False{}, Qn.neq.sym(l, j), ne)) : {Bool.or(_, False{}) == False{} : Bool}
  {==}

def taker(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, +m: Nat, +cs: S.Cells, +bs: Mm.Buffers, +xs: Ls.Words(), +ts: T.Tasks(), +j: Nat, +lj: Gc.Le(1n+l, j), h: N.Taker.now(N.Turn{g, q, s, r, e, w}, l, cs, bs, xs, ts, j)) -> N.Taker.now(N.Turn{g, q, s, r, e, w}, 1n+l, cs, bs, xs, Gv.Tasks.give(l, m, ts), j):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Inl{a}}:
      Inr{Inl{a}}
    case Inr{Inr{(+u, (a, (+b, c)))}}:
      +ne = other.lane(l, j, u, b, not.same(l, j, lj))
      Inr{Inr{(u, (taker.in(ts, l, m, u, ne, Gv.keeps(u, l, m), a), (b, due(g, q, s, r, e, w, l, cs, bs, u, ne, c))))}}

def takers(n: Nat, +j: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, +m: Nat, +cs: S.Cells, +bs: Mm.Buffers, +xs: Ls.Words(), +ts: T.Tasks(), +lj: Gc.Le(1n+l, j), h: N.Takers.now(n, j, N.Turn{g, q, s, r, e, w}, l, cs, bs, xs, ts)) -> N.Takers.now(n, j, N.Turn{g, q, s, r, e, w}, 1n+l, cs, bs, xs, Gv.Tasks.give(l, m, ts)):
  match n h:
    case 0n _:
      Unit{}
    case 1n+(+k) Tuple{a, b}:
      (taker(g, q, s, r, e, w, l, m, cs, bs, xs, ts, j, lj, a), takers(k, 1n+j, g, q, s, r, e, w, l, m, cs, bs, xs, ts, K.le.succ(1n+l, j, lj), b))

def takers.tail(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, +cs: S.Cells, +bs: Mm.Buffers, +xs: Ls.Words(), +ts: T.Tasks(), +n: Nat, h: N.Takers.now(1n+n, l, N.Turn{g, q, s, r, e, w}, l, cs, bs, xs, ts)) -> N.Takers.now(n, 1n+l, N.Turn{g, q, s, r, e, w}, l, cs, bs, xs, ts):
  match h:
    case (_, b):
      b

def deal(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +l: Nat, +m: Nat, +cs: S.Cells, +bs: Mm.Buffers, +ts: T.Tasks(), +lw: Gc.Le(1n+l, w), h: N.Deal.now(N.Turn{g, q, s, r, e, w}, l, w0, ts, cs, bs)) -> N.Deal.now(N.Turn{g, q, s, r, e, w}, 1n+l, w0, Gv.Tasks.give(l, m, ts), cs, bs):
  match h:
    case (+xs, (a, (b, c))):
      (xs, (a, (b, takers(Nat.sub(w, 1n+l), 1n+l, g, q, s, r, e, w, l, m, cs, bs, xs, ts, K.le.refl(1n+l), takers.tail(g, q, s, r, e, w, l, cs, bs, xs, ts, Nat.sub(w, 1n+l), (%sub.next(l, w, lw) : N.Takers.now(_, l, N.Turn{g, q, s, r, e, w}, l, cs, bs, xs, ts); c))))))

# The join
# --------

def other.low(z: Bool) -> S.Yes(U32.is_lt(N.Other(Me.Bit(z)), 2)):
  match z:
    case False{}:
      {==}
    case True{}:
      {==}

def nth.out(l: Nat, xs: Ls.Words(), h: Gc.Le(Ls.Len(xs), l)) -> {Gr.Nth(l, xs) == 0 : U32}:
  match l xs:
    case +l0 Nil{}:
      Ls.none(l0)
    case 0n Con{+x, +rest}:
      K.ff({Gr.Nth(0n, Con{x, rest}) == 0 : U32}, h)
    case 1n+(+p) Con{_, +rest}:
      nth.out(p, rest, h)

# the board of the lane l, as xs has it, is one of the tasks ts0, or xs is too short for it
def seen.if(z: Bool, +l: Nat, +xs: Ls.Words(), +ys: Ls.Words(), +e: U32, +ts0: T.Tasks(), +bs: Mm.Buffers, +two: Nat, +b: Bool, +ez: {Nat.is_lt(l, Ls.Len(xs)) == z : Bool}, h: B.Seen(Gr.Nth(l, Ls.And(xs, ys)), e, ts0, bs, two, l, b)) -> B.Seen(Gr.Nth(l, xs), e, ts0, bs, two, l, b):
  match z:
    case True{}:
      %Ls.nth(l, xs, ys, K.lt.le(l, Ls.Len(xs), ez)) : B.Seen(_, e, ts0, bs, two, l, b)
      h
    case False{}:
      Inl{nth.out(l, xs, K.lt.not(l, Ls.Len(xs), ez))}

def seen.of(+l: Nat, +xs: Ls.Words(), +zs: Ls.Words(), +e: U32, +ts0: T.Tasks(), +bs: Mm.Buffers, +two: Nat, +b: Bool, s: Ls.Starts(xs, zs), h: B.Seen(Gr.Nth(l, zs), e, ts0, bs, two, l, b)) -> B.Seen(Gr.Nth(l, xs), e, ts0, bs, two, l, b):
  match s:
    case (+ys, +f):
      seen.if(Nat.is_lt(l, Ls.Len(xs)), l, xs, ys, e, ts0, bs, two, b, {==}, (%f : B.Seen(Gr.Nth(l, _), e, ts0, bs, two, l, b); h))

def min.second(a: Nat, b: Nat) -> Gc.Le(Nat.min(a, b), b):
  match a b:
    case 0n +b0:
      K.le.of_zero(b0)
    case 1n+(+p) 0n:
      {==}
    case 1n+(+p) 1n+(+q):
      min.second(p, q)

def seen.list(+l: Nat, +xs: Ls.Words(), +r: U32, +e: U32, +w: Nat, +w0: Nat, +ts0: T.Tasks(), +bs: Mm.Buffers, +two: Nat, +sx: N.Shows(xs, bs, two, N.Other(r), e), +n: {Ls.Len(xs) == Nat.min(w, w0) : Nat},
    h: Hp.Ex(Ls.Words(), zs => Gc.And({Ls.Len(zs) == w0 : Nat}, Gc.And(N.Shows(zs, bs, two, N.Other(r), e), B.All.seen(zs, 0n, e, ts0, bs, two, U32.is_eq(N.Other(r), 1)))))) -> B.Seen(Gr.Nth(l, xs), e, ts0, bs, two, l, U32.is_eq(N.Other(r), 1)):
  match h:
    case (+zs, (+m, (+sz, al))):
      +b = U32.is_eq(N.Other(r), 1)
      seen.of(l, xs, zs, e, ts0, bs, two, b, Ls.starts(xs, zs, 0n, bs, two, b, e, (%Equal.sym(Nat, Ls.Len(xs), Nat.min(w, w0), n) : Gc.Le(_, Ls.Len(zs)); %Equal.sym(Nat, Ls.Len(zs), w0, m) : Gc.Le(Nat.min(w, w0), _); min.second(w, w0)), sx, sz),
        (%K.add.zero(l) : B.Seen(Gr.Nth(l, zs), e, ts0, bs, two, _, b); T.seen.at(l, zs, 0n, e, ts0, bs, two, b, al)))

def width.some(+bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, +w0: Nat, h: Hp.Ex(U32, m => Hp.Ex(U32, p => Hp.Ex(U32, k => Hp.Ex(U32, c => N.Firsts(bs, two, N.Other(r), e, w0, m, p, k, c)))))) -> Width(bs, two, r, w0):
  match h:
    case (+m, (+p, (+k, (+c, a)))):
      width.of(bs, two, r, e, w0, m, p, k, c, a)

def last(+g: N.Prog, +r: U32, +e: U32, +w: Nat, +w0: Nat, +l: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +xs: Ls.Words(), +ts0: T.Tasks(), +hr: S.Yes(U32.is_lt(r, 2)), +sm: Sw.Small(N.Prog.two(g)), +nt: Notes(a, cs, N.Prog.layout(g), bs), +one: L.Once(S.Tasks.wants(N.All.tasks(a))), xb: C.Boards(xs, g, r, e, w, w0, bs),
    h: Read(g, r, e, w, w0, l, N.All.tasks(a), bs, ts0)) -> Last(g, r, e, w0, l, a, cs, bs, xs, w, ts0):
  match xb h:
    case Tuple{+sx, +n} Tuple{Tuple{f, Tuple{bo, _}}, Tuple{+eq, _}}:
      +low = {(%Br.bit.of(r, hr) : S.Yes(U32.is_lt(N.Other(_), 2)); other.low(U32.is_eq(r, 1))) : S.Yes(U32.is_lt(N.Other(r), 2))}
      ((nt, one), (((sx, n), width.some(bs, N.Prog.two(g), r, e, w0, f)), (seen.list(l, xs, r, e, w, w0, ts0, bs, N.Prog.two(g), sx, n, B.boards()(bs, N.Prog.two(g), N.Other(r), e, ts0, w0, sm, low, bo)), eq)))

def once.wants(+ts: T.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, h: S.All.once(S.All{ts, ss, ck})) -> L.Once(S.Tasks.wants(ts)):
  match h:
    case (_, (_, (_, (_, e)))):
      e

# the parts that every clause may read again, taken out of the state
def Parts(+g: N.Prog, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers) -> Data:
  Gc.And(N.Cells.real(N.Prog.layout(g), bs, cs), Gc.And(S.All.once(a), N.Noted(N.Numbers(a), N.Cells.notes(cs))))

def noted(a: S.All, +l: Nat, +n: Nat, +ns: List<&2, Gc.Spot>, h: N.Noted(N.Numbers(a), ns)) -> N.Noted(N.Numbers(Gv.All.give(l, n, a)), ns):
  match a:
    case S.All{+ts, +ss, _}:
      %Equal.sym(T.Nats(), S.Tasks.owns(Gv.Tasks.give(l, n, ts)), S.Tasks.owns(ts), Gv.owns(ts, l, n)) : N.Noted(List.append(&2, Nat, _, List.append(&2, Nat, S.Tasks.wants(Gv.Tasks.give(l, n, ts)), S.Said.ids(ss))), ns)
      %Equal.sym(T.Nats(), S.Tasks.wants(Gv.Tasks.give(l, n, ts)), S.Tasks.wants(ts), Gv.wants(ts, l, n)) : N.Noted(List.append(&2, Nat, S.Tasks.owns(ts), List.append(&2, Nat, _, S.Said.ids(ss))), ns)
      h

def others(+ix: Maybe<&2, N.Far>, +ts: T.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +l: Nat, +us: T.Tasks(), +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32, +xs: Ls.Words(), +ts0: T.Tasks(), +hr: S.Yes(U32.is_lt(r, 2)), +sm: Sw.Small(N.Prog.two(g)), +qu: C.Quits(bs, N.Prog.two(g), l, r),
    +nt: Notes(S.All{ts, ss, ck}, cs, N.Prog.layout(g), bs), +hl: Last(g, r, e, w0, l, S.All{ts, ss, ck}, cs, bs, xs, w, ts0), h: N.Others.now.far(ix, N.Turn{g, q, s, r, e, w}, l, S.All{ts, ss, ck}, us, cs, bs, p, k, c)) ->
      N.Others.now.far(ix, N.Turn{g, q, s, r, e, w}, 1n+l, Gv.All.give(l, As.Gives(xs, l), S.All{ts, ss, ck}), C.Less(l, us), cs, bs, p, k, c):
  match h:
    case (((fi, re), (ord, on)), (ta, (sa, (((qi, ed), (+op, (fl, fh))), (ec, la))))):
      +n = As.Gives(xs, l)
      +a = {S.All{ts, ss, ck} : S.All}
      +vs = S.Said.ids(ss)
      +vt = Gv.Tasks.give(l, n, ts)
      (((fi, re), (ord, Gv.once(ts, ss, ck, l, n, on))), (tasks(ix, us, g, q, s, r, e, w, l, vs, cs, bs, ta), (saids(ss, a, g, q, s, r, e, w, l, cs, bs, hr, sm, qu, nt, subs(vs), sa),
        ((((%Equal.sym(T.Nats(), S.Tasks.wants(vt), S.Tasks.wants(ts), Gv.wants(ts, l, n)) : N.Records.quiet(_, vs, bs); qi), noted(a, l, n, N.Cells.notes(cs), ed)),
          ((%Equal.sym(T.Nats(), S.Tasks.owns(vt), S.Tasks.owns(ts), Gv.owns(ts, l, n)) : N.Opens.now(N.Tasks.open(vt), N.Turn{g, q, s, r, e, w}, 1n+l, L.On(_, vs), bs);
            opens(N.Tasks.open(vt), g, q, s, r, e, w, w0, l, a, cs, bs, xs, ts0, L.On(S.Tasks.owns(ts), vs), hl, op, subs(N.Tasks.open(vt)))), (flags(ts, l, n, bs, fl), fresh(g, q, s, r, e, w, w0, l, a, cs, bs, xs, ts0, hl, fh)))),
          (echo(g, q, s, r, e, w, w0, l, a, cs, bs, xs, ts0, vs, N.Cells.notes(cs), bs, hl, ec), lanes(Nat.sub(N.Lanes.most(), 1n), g, q, s, r, e, w, w0, l, a, cs, bs, xs, ts0, vs, p, k, c, hl, la))))))

def parts(+ix: Maybe<&2, N.Far>, +ts: T.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, +us: T.Tasks(), +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32, h: N.Others.now.far(ix, N.Turn{g, q, s, r, e, w}, l, S.All{ts, ss, ck}, us, cs, bs, p, k, c)) -> Parts(g, S.All{ts, ss, ck}, cs, bs):
  match h:
    case (((_, (+re, _)), (_, on)), (_, (_, (((_, ed), _), _)))):
      (re, (on, ed))

def join(+ix: Maybe<&2, N.Far>, +ts: T.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +l: Nat, +us: T.Tasks(), +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32, +xs: Ls.Words(), +lw: Gc.Le(1n+l, w), +hr: S.Yes(U32.is_lt(r, 2)), wh: M.Whole(bs, 1), +sm: Sw.Small(N.Prog.two(g)),
    +qu: C.Quits(bs, N.Prog.two(g), l, r), xb: C.Boards(xs, g, r, e, w, w0, bs), +ho: N.Others.now.far(ix, N.Turn{g, q, s, r, e, w}, l, S.All{ts, ss, ck}, us, cs, bs, p, k, c), pa: Parts(g, S.All{ts, ss, ck}, cs, bs), hd: N.Deal.now(N.Turn{g, q, s, r, e, w}, l, w0, ts, cs, bs), hs: Hp.Ex(T.Tasks(), ts0 => Read(g, r, e, w, w0, l, ts, bs, ts0))) ->
      C.Now(ix, g, q, s, r, e, w, 1n+l, w0, Gv.All.give(l, As.Gives(xs, l), S.All{ts, ss, ck}), C.Less(l, us), cs, bs, p, k, c):
  match pa hs:
    case Tuple{re, Tuple{on, no}} Tuple{+ts0, +rd}:
      +a = {S.All{ts, ss, ck} : S.All}
      +nt = {(no, (re, wh)) : Notes(a, cs, N.Prog.layout(g), bs)}
      +hl = last(g, r, e, w, w0, l, a, cs, bs, xs, ts0, hr, sm, nt, once.wants(ts, ss, ck, on), xb, rd)
      (others(ix, ts, ss, ck, g, q, s, r, e, w, w0, l, us, cs, bs, p, k, c, xs, ts0, hr, sm, qu, nt, hl, ho), (read(g, q, s, r, e, w, w0, l, As.Gives(xs, l), ts, bs, ts0, rd), deal(g, q, s, r, e, w, w0, l, As.Gives(xs, l), cs, bs, ts, lw, hd)))

def counted.of(+ix: Maybe<&2, N.Far>, a: S.All, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +l: Nat, +us: T.Tasks(), +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32, +xs: Ls.Words(), +lw: Gc.Le(1n+l, w), hr: S.Yes(U32.is_lt(r, 2)), wh: M.Whole(bs, 1), sm: Sw.Small(N.Prog.two(g)),
    qu: C.Quits(bs, N.Prog.two(g), l, r), xb: C.Boards(xs, g, r, e, w, w0, bs), h: C.Now(ix, g, q, s, r, e, w, l, w0, a, us, cs, bs, p, k, c)) -> C.Now(ix, g, q, s, r, e, w, 1n+l, w0, Gv.All.give(l, As.Gives(xs, l), a), C.Less(l, us), cs, bs, p, k, c):
  match a h:
    case S.All{+ts, +ss, +ck} Tuple{+ho, Tuple{rd, hd}}:
      join(ix, ts, ss, ck, g, q, s, r, e, w, w0, l, us, cs, bs, p, k, c, xs, lw, hr, wh, sm, qu, xb, ho, parts(ix, ts, ss, ck, g, q, s, r, e, w, l, us, cs, bs, p, k, c, ho), hd, read.of(g, q, s, r, e, w, w0, l, ts, bs, lw, rd))

def counted.at(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, +w0: Nat, +a: S.All, +us: T.Tasks(), +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32, +xs: Ls.Words(), b: Gc.And(Gc.And(Gc.Le(1n+l, w), Gc.Le(w, N.Lanes.most())), Gc.And(S.Yes(U32.is_lt(r, 2)), Gc.And(M.Whole(bs, 1), Sw.Small(N.Prog.two(g))))), qu: C.Quits(bs, N.Prog.two(g), l, r), xb: C.Boards(xs, g, r, e, w, w0, bs), h: C.Now(ix, g, q, s, r, e, w, l, w0, a, us, cs, bs, p, k, c)) ->
    C.Now(ix, g, q, s, r, e, w, 1n+l, w0, Gv.All.give(l, As.Gives(xs, l), a), C.Less(l, us), cs, bs, p, k, c):
  match b:
    case ((+lw, _), (hr, (wh, sm))):
      counted.of(ix, a, g, q, s, r, e, w, w0, l, us, cs, bs, p, k, c, xs, lw, hr, wh, sm, qu, xb, h)

# LAW: Law of ./lanes_counted.bend
def counted() -> C.Law():
  +ix => +g => +q => +s => +r => +e => +w => +l => +w0 => +a => +us => +cs => +bs => +p => +k => +c => +xs => b => qu => xb => h => counted.at(ix, g, q, s, r, e, w, l, w0, a, us, cs, bs, p, k, c, xs, b, qu, xb, h)
