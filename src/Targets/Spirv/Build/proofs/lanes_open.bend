# Before the first lane of a dispatch
# ===================================
#
# Open.law of lanes_main.bend. The state between two dispatches is the state after the first 0 lanes of the next one. A lane that was not in the last dispatch and a lane that has not
# had its turn may have said their words in one bank only: so all lanes may now. The free lanes have their tasks already (lanes_taken.bend, lanes_given.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/word.bend as Wo
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ./lanes_all.bend as Al
import ./lanes_all_lists.bend as L
import ./lanes_all_proof.bend as P
import ./lanes_owners.bend as O
import ./lanes_bridge.bend as Br
import ./lanes_boards.bend as B
import ./lanes_taken.bend as T
import ./lanes_given.bend as V
import ./lanes_now.bend as N
import ./lanes_reads.bend as Rd
import ./lanes_make_numbers.bend as Mn
import ./lanes_main.bend as M

# The two banks
# -------------

def Two(+r: U32) -> Data:
  Gc.Alt({r == 0 : U32}, {r == 1 : U32})

def back(+r: U32, h: Two(r)) -> {N.Other(N.Other(r)) == r : U32}:
  match h:
    case Inl{e}:
      %Equal.sym(U32, r, 0, e) : {N.Other(N.Other(_)) == _ : U32}
      {==}
    case Inr{e}:
      %Equal.sym(U32, r, 1, e) : {N.Other(N.Other(_)) == _ : U32}
      {==}

# from the other bank to this one
def two.back(+b: U32, +r: U32, +e: {b == N.Other(r) : U32}) -> {r == U32.xor(1, b) : U32}:
  +f = Equal.trans(U32, U32.xor(b, r), U32.xor(N.Other(r), r), 1, Equal.cong(U32, U32, z => U32.xor(z, r), b, N.Other(r), e), Wo.xor.back(r, 1))
  Equal.trans(U32, r, U32.xor(U32.xor(b, r), b), U32.xor(1, b), Equal.sym(U32, U32.xor(U32.xor(b, r), b), r, Wo.xor.back(b, r)), Equal.cong(U32, U32, z => U32.xor(z, b), U32.xor(b, r), 1, f))

def two.if(b: Bool, +r: U32, +e: {Me.Bit(b) == N.Other(r) : U32}) -> Two(r):
  match b:
    case True{}:
      Inl{two.back(1, r, e)}
    case False{}:
      Inr{two.back(0, r, e)}

def two.of(+r: U32, +h: S.Yes(U32.is_lt(N.Other(r), 2))) -> Two(r):
  two.if(U32.is_eq(N.Other(r), 1), r, Br.bit.of(N.Other(r), h))

def small(+r: U32, h: Two(r)) -> S.Yes(U32.is_lt(r, 2)):
  match h:
    case Inl{e}:
      %Equal.sym(U32, r, 0, e) : S.Yes(U32.is_lt(_, 2))
      {==}
    case Inr{e}:
      %Equal.sym(U32, r, 1, e) : S.Yes(U32.is_lt(_, 2))
      {==}

# Words that a lane from o on has still to write
# ----------------------------------------------

def waits.all(+bs: Mm.Buffers, +two: Nat, +e: U32, +o: Nat, +id: Nat, +i: U32, +x: U32, h: N.Word.comes(bs, two, e, o, id, i, x)) -> N.Word.comes(bs, two, e, 0n, id, i, x):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{(q, (+l, (_, rest)))}:
      Inr{(q, (l, (K.le.of_zero(l), rest)))}

def said(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +two: {N.Other(N.Other(r)) == r : U32}, +cs: S.Cells, +bs: Mm.Buffers, x: S.Said, h: N.Said.now(N.Turn{g, q, s, N.Other(r), e, w0}, w0, cs, bs, x)) ->
  N.Said.now(N.Turn{g, q, s, r, e, w}, 0n, cs, bs, x):
  match cs x h:
    case S.Cells{+m, +shown, _, _} S.Said{+id, _, +y} Tuple{a, Tuple{b, c}}:
      ((%two : N.Word.comes(bs, N.Prog.two(g), e, 0n, id, U32.add(2, _), 2); b), (waits.all(bs, N.Prog.two(g), e, w0, id, U32.add(2, N.Other(r)), 2, a), c))

def saids(ss: List<&2, S.Said>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +two: {N.Other(N.Other(r)) == r : U32}, +cs: S.Cells, +bs: Mm.Buffers, h: N.Saids.now(ss, N.Turn{g, q, s, N.Other(r), e, w0}, w0, cs, bs)) ->
  N.Saids.now(ss, N.Turn{g, q, s, r, e, w}, 0n, cs, bs):
  match ss h:
    case Nil{} _:
      Unit{}
    case Con{x, rest} Tuple{a, b}:
      (said(g, q, s, r, e, w, w0, two, cs, bs, x, a), saids(rest, g, q, s, r, e, w, w0, two, cs, bs, b))

# Tasks
# -----

def task(+fr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +two: {N.Other(N.Other(r)) == r : U32}, +vs: T.Nats(), +cs: S.Cells, +bs: Mm.Buffers, +u: S.Task, h: N.Task.now.far(fr, N.Turn{g, q, s, N.Other(r), e, w0}, w0, vs, cs, bs, u)) ->
  N.Task.now.far(fr, N.Turn{g, q, s, r, e, w}, 0n, vs, cs, bs, u):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Inl{a}}:
      Empty.absurd(N.Task.now.far(fr, N.Turn{g, q, s, r, e, w}, 0n, vs, cs, bs, u), T.due.none(g, q, s, N.Other(r), e, w0, cs, bs, u, a))
    case Inr{Inr{Inl{+a}}}:
      Inr{Inr{Inr{Inl{a}}}}
    case Inr{Inr{Inr{Inl{a}}}}:
      Inr{Inr{Inl{(%two : N.Task.leaves(g, _, e, vs, cs, bs, u); a)}}}
    case Inr{Inr{Inr{Inr{Inl{(a, b)}}}}}:
      Inr{Inr{Inr{Inr{Inl{((%two : N.Task.left(_, cs, bs, u); b), a)}}}}}
    case Inr{Inr{Inr{Inr{Inr{a}}}}}:
      Inr{Inr{Inr{Inr{Inr{a}}}}}

def tasks(+fr: Maybe<&2, N.Far>, ts: List<&2, S.Task>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +two: {N.Other(N.Other(r)) == r : U32}, +vs: T.Nats(), +cs: S.Cells, +bs: Mm.Buffers, h: N.Tasks.now.far(fr, ts, N.Turn{g, q, s, N.Other(r), e, w0}, w0, vs, cs, bs)) ->
  N.Tasks.now.far(fr, ts, N.Turn{g, q, s, r, e, w}, 0n, vs, cs, bs):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{+u, rest} Tuple{a, b}:
      (task(fr, g, q, s, r, e, w, w0, two, vs, cs, bs, u, a), tasks(fr, rest, g, q, s, r, e, w, w0, two, vs, cs, bs, b))

# Lanes
# -----

# WITH THE NEW TASKS
# ------------------
#
# ts: the tasks between the two dispatches, t and rest; us: those with the new ones, which are of the offers that gs deals out

def in.next(+g: T.Got, +more: T.Gots(), +id: Nat, h: Hp.Ex(Nat, m => Hp.Ex(S.Offer, u => Hp.Ex(S.Frames(), hs => T.Got.in(more, T.Got{m, id, u, hs}))))) -> Hp.Ex(Nat, m => Hp.Ex(S.Offer, u => Hp.Ex(S.Frames(), hs => T.Got.in(Con{g, more}, T.Got{m, id, u, hs})))):
  match h:
    case (+m, (+u, (+hs, i))):
      (m, (u, (hs, Inr{i})))

def in.if(c: Bool, +l: Nat, +i: Nat, +o: S.Offer, +fs: S.Frames(), +more: T.Gots(), +id: Nat, +e: {Nat.is_eq(id, i) == c : Bool}, h: S.Yes(Bool.or(c, S.Nats.has(S.Tasks.owns(V.News(more)), id))), f: S.Yes(S.Nats.has(S.Tasks.owns(V.News(more)), id)) -> Hp.Ex(Nat, m => Hp.Ex(S.Offer, u => Hp.Ex(S.Frames(), hs => T.Got.in(more, T.Got{m, id, u, hs}))))) ->
  Hp.Ex(Nat, m => Hp.Ex(S.Offer, u => Hp.Ex(S.Frames(), hs => T.Got.in(Con{T.Got{l, i, o, fs}, more}, T.Got{m, id, u, hs})))):
  match c:
    case True{}:
      %Equal.sym(Nat, id, i, K.eq.nat(id, i, e)) : Hp.Ex(Nat, m => Hp.Ex(S.Offer, u => Hp.Ex(S.Frames(), hs => T.Got.in(Con{T.Got{l, i, o, fs}, more}, T.Got{m, _, u, hs}))))
      (l, (o, (fs, Inl{{==}})))
    case False{}:
      in.next(T.Got{l, i, o, fs}, more, id, f(h))

# the lane that gets the offer id
def in.owns(gs: T.Gots(), +id: Nat, h: S.Yes(S.Nats.has(S.Tasks.owns(V.News(gs)), id))) -> Hp.Ex(Nat, m => Hp.Ex(S.Offer, u => Hp.Ex(S.Frames(), hs => T.Got.in(gs, T.Got{m, id, u, hs})))):
  match gs:
    case Nil{}:
      K.ff(Hp.Ex(Nat, m => Hp.Ex(S.Offer, u => Hp.Ex(S.Frames(), hs => T.Got.in(Nil{}, T.Got{m, id, u, hs})))), h)
    case Con{T.Got{+l, +i, +o, +fs}, +more}:
      in.if(Nat.is_eq(id, i), l, i, o, fs, more, id, {==}, h, z => in.owns(more, id, z))

def Got.is(g: T.Got, +v: T.See, +hi: Nat) -> Data:
  match g:
    case T.Got{+l, +i, +o, +fs}:
      Gc.And(Gc.Le(1n+l, hi), T.Fact(v, l, i, o, fs))

def fact.first(+v: T.See, +l: Nat, +i: Nat, +o: S.Offer, +fs: S.Frames(), +m: Nat, +id: Nat, +u: S.Offer, +hs: S.Frames(), +hi: Nat, +e: {T.Got{l, i, o, fs} == T.Got{m, id, u, hs} : T.Got}, a: Gc.And(Gc.Le(1n+l, hi), T.Fact(v, l, i, o, fs))) -> Gc.And(Gc.Le(1n+m, hi), T.Fact(v, m, id, u, hs)):
  %e : Got.is(_, v, hi)
  a

# what is known of one of gs
def fact.at(gs: T.Gots(), +v: T.See, +lo: Nat, +hi: Nat, +m: Nat, +id: Nat, +u: S.Offer, +hs: S.Frames(), f: T.Facts(gs, v, lo, hi), i: T.Got.in(gs, T.Got{m, id, u, hs})) -> Gc.And(Gc.Le(1n+m, hi), T.Fact(v, m, id, u, hs)):
  match gs f i:
    case Nil{} _ z:
      Empty.absurd(Gc.And(Gc.Le(1n+m, hi), T.Fact(v, m, id, u, hs)), z)
    case Con{T.Got{+l, +i0, +o, +fs}, _} Tuple{Tuple{_, le}, Tuple{a, _}} Inl{e}:
      fact.first(v, l, i0, o, fs, m, id, u, hs, hi, e, (le, a))
    case Con{T.Got{+l, _, _, _}, +more} Tuple{_, Tuple{_, r}} Inr{k}:
      fact.at(more, v, 1n+l, hi, m, id, u, hs, r, k)

# an offer that is not open, or that has a value, is no new one
def old.if(c: Bool, +ts: T.Tasks(), +vs: T.Nats(), +xs: List<&2, U32>, +cs: S.Cells, +bs: Mm.Buffers, +two: Nat, +b: Bool, +m: Nat, +id: Nat, +u: S.Offer, +hs: S.Frames(), h: Gc.Alt(T.No(S.Nats.has(N.Tasks.open(ts), id)), S.Yes(S.Nats.has(vs, id))), f: T.Fact(T.See{xs, ts, cs, bs, two, b, vs}, m, id, u, hs)) -> {False{} == True{} : Bool}:
  match h f:
    case Inl{a} Tuple{(+j, (+k, (_, (_, (+p, _))))), _}:
      Equal.trans(Bool, False{}, S.Nats.has(N.Tasks.open(ts), id), True{}, Equal.sym(Bool, S.Nats.has(N.Tasks.open(ts), id), False{}, a), T.at.open(ts, j, k, id, p))
    case Inr{a} Tuple{_, (_, (_, n))}:
      Equal.trans(Bool, False{}, S.Nats.has(vs, id), True{}, Equal.sym(Bool, S.Nats.has(vs, id), False{}, V.none.right(S.Nats.has(S.Tasks.owns(ts), id), S.Nats.has(vs, id), (%O.has.and(S.Tasks.owns(ts), vs, id) : T.No(_); n))), a)

def old.at(+gs: T.Gots(), +ts: T.Tasks(), +vs: T.Nats(), +xs: List<&2, U32>, +cs: S.Cells, +bs: Mm.Buffers, +two: Nat, +b: Bool, +hi: Nat, +id: Nat, +f: T.Facts(gs, T.See{xs, ts, cs, bs, two, b, vs}, 0n, hi), +h: Gc.Alt(T.No(S.Nats.has(N.Tasks.open(ts), id)), S.Yes(S.Nats.has(vs, id))), i: Hp.Ex(Nat, m => Hp.Ex(S.Offer, u => Hp.Ex(S.Frames(), hs => T.Got.in(gs, T.Got{m, id, u, hs}))))) -> {False{} == True{} : Bool}:
  match i:
    case (+m, (+u, (+hs, k))):
      old.if(True{}, ts, vs, xs, cs, bs, two, b, m, id, u, hs, h, K.p2.snd(Gc.Le(1n+m, hi), T.Fact(T.See{xs, ts, cs, bs, two, b, vs}, m, id, u, hs), fact.at(gs, T.See{xs, ts, cs, bs, two, b, vs}, 0n, hi, m, id, u, hs, f, k)))

def old.is(c: Bool, +gs: T.Gots(), +ts: T.Tasks(), +vs: T.Nats(), +xs: List<&2, U32>, +cs: S.Cells, +bs: Mm.Buffers, +two: Nat, +b: Bool, +hi: Nat, +id: Nat, +e: {S.Nats.has(S.Tasks.owns(V.News(gs)), id) == c : Bool}, +f: T.Facts(gs, T.See{xs, ts, cs, bs, two, b, vs}, 0n, hi), +h: Gc.Alt(T.No(S.Nats.has(N.Tasks.open(ts), id)), S.Yes(S.Nats.has(vs, id)))) -> T.No(S.Nats.has(S.Tasks.owns(V.News(gs)), id)):
  match c:
    case False{}:
      e
    case True{}:
      K.ff(T.No(S.Nats.has(S.Tasks.owns(V.News(gs)), id)), old.at(gs, ts, vs, xs, cs, bs, two, b, hi, id, f, h, in.owns(gs, id, e)))

def lanes.more(+t: S.Task, +gs: T.Gots(), +rest: T.Tasks(), +x: Nat, h: S.Yes(S.Nats.has(S.Tasks.lanes(Con{t, rest}), x))) -> S.Yes(S.Nats.has(S.Tasks.lanes(V.With(t, gs, rest)), x)):
  %Equal.sym(Bool, S.Nats.has(S.Tasks.lanes(V.With(t, gs, rest)), x), Bool.or(S.Nats.has(S.Tasks.lanes(V.News(gs)), x), S.Nats.has(S.Tasks.lanes(Con{t, rest}), x)), V.lanes.with(t, gs, rest, x)) : S.Yes(_)
  %Equal.sym(Bool, S.Nats.has(S.Tasks.lanes(Con{t, rest}), x), True{}, h) : S.Yes(Bool.or(S.Nats.has(S.Tasks.lanes(V.News(gs)), x), _))
  K.or.t(S.Nats.has(S.Tasks.lanes(V.News(gs)), x))

def no.yes(b: Bool, h: T.No(b)) -> S.Yes(Bool.not(b)):
  match b:
    case True{}:
      K.ft(S.Yes(False{}), h)
    case False{}:
      {==}

def owns.old(+t: S.Task, +gs: T.Gots(), +rest: T.Tasks(), +id: Nat, +a: T.No(S.Nats.has(S.Tasks.owns(V.News(gs)), id)), h: S.Yes(Bool.not(S.Nats.has(S.Tasks.owns(Con{t, rest}), id)))) -> S.Yes(Bool.not(S.Nats.has(S.Tasks.owns(V.With(t, gs, rest)), id))):
  no.yes(S.Nats.has(S.Tasks.owns(V.With(t, gs, rest)), id), (%Equal.sym(Bool, S.Nats.has(S.Tasks.owns(V.With(t, gs, rest)), id), Bool.or(S.Nats.has(S.Tasks.owns(V.News(gs)), id), S.Nats.has(S.Tasks.owns(Con{t, rest}), id)), V.owns.with(t, gs, rest, id)) : T.No(_);
    V.or.none(S.Nats.has(S.Tasks.owns(V.News(gs)), id), S.Nats.has(S.Tasks.owns(Con{t, rest}), id), a, K.not.t(S.Nats.has(S.Tasks.owns(Con{t, rest}), id), h))))

# what a lane still has to say
def echo(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +t: S.Task, +rest: T.Tasks(), +gs: T.Gots(), +vs: T.Nats(), +xs: List<&2, U32>, +cs: S.Cells, +bs: Mm.Buffers, +two: Nat, +b: Bool, +hi: Nat, +f: T.Facts(gs, T.See{xs, Con{t, rest}, cs, bs, two, b, vs}, 0n, hi), +v: Mm.Buffers, +notes: List<&2, Gc.Spot>,
  h: N.Echo.now(N.Turn{g, q, s, N.Other(r), e, w0}, w0, N.Prog.two(g), v, bs, notes, Con{t, rest}, vs)) -> N.Echo.now(N.Turn{g, q, s, r, e, w}, 0n, N.Prog.two(g), v, bs, notes, V.With(t, gs, rest), vs):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{(+id, (+i, (+x, (a, (c, (d, (n, (o, Inl{(ne, Inl{+z})}))))))))}:
      +op = K.not.t(S.Nats.has(N.Tasks.open(Con{t, rest}), id), z)
      Inr{(id, (i, (x, (a, (c, (d, (n, (owns.old(t, gs, rest, id, old.is(S.Nats.has(S.Tasks.owns(V.News(gs)), id), gs, Con{t, rest}, vs, xs, cs, bs, two, b, hi, id, {==}, f, Inl{op}), o),
        Inl{(ne, Inl{(%Equal.sym(T.Nats(), N.Tasks.open(V.With(t, gs, rest)), N.Tasks.open(Con{t, rest}), V.open.with(t, gs, rest)) : S.Yes(Bool.not(S.Nats.has(_, id))); z)})}))))))))}
    case Inr{(+id, (_, (_, (_, (_, (_, (_, (_, Inl{(_, Inr{z})}))))))))}:
      Empty.absurd(N.Echo.now(N.Turn{g, q, s, r, e, w}, 0n, N.Prog.two(g), v, bs, notes, V.With(t, gs, rest), vs), T.taken.none(g, q, s, N.Other(r), e, w0, bs, id, z))
    case Inr{(+id, (+i, (+x, (a, (c, (d, (n, (o, Inr{Inl{+z}}))))))))}:
      Inr{(id, (i, (x, (a, (c, (d, (n, (owns.old(t, gs, rest, id, old.is(S.Nats.has(S.Tasks.owns(V.News(gs)), id), gs, Con{t, rest}, vs, xs, cs, bs, two, b, hi, id, {==}, f, Inr{z}), o), Inr{Inl{z}}))))))))}
    case Inr{(+id, (+i, (+x, (a, (c, (d, (n, (o, Inr{Inr{+z}}))))))))}:
      +op = T.open.none(Con{t, rest}, id, K.not.t(S.Nats.has(S.Tasks.wants(Con{t, rest}), id), z))
      Inr{(id, (i, (x, (a, (c, (d, (n, (owns.old(t, gs, rest, id, old.is(S.Nats.has(S.Tasks.owns(V.News(gs)), id), gs, Con{t, rest}, vs, xs, cs, bs, two, b, hi, id, {==}, f, Inl{op}), o),
        Inr{Inr{(%Equal.sym(T.Nats(), S.Tasks.wants(V.With(t, gs, rest)), S.Tasks.wants(Con{t, rest}), V.wants.with(t, gs, rest)) : S.Yes(Bool.not(S.Nats.has(_, id))); z)}}))))))))}

def busy(+x: Bool, +y: Bool, +f: Gc.Alt({x == False{} : Bool}, S.Yes(y)), -A: Data, h: Gc.Alt(S.Yes(x), A)) -> Gc.Alt(S.Yes(y), A):
  match f h:
    case Inl{+a} Inl{b}:
      K.ff(Gc.Alt(S.Yes(y), A), Equal.trans(Bool, False{}, x, True{}, Equal.sym(Bool, x, False{}, a), b))
    case Inr{+a} _:
      Inl{a}
    case Inl{_} Inr{b}:
      Inr{b}

def piece(+g: N.Prog, +e: U32, +l: Nat, cs: S.Cells, +bs: Mm.Buffers, +v: Mm.Buffers, +p: U32, +k: U32, +c: U32, +x: Bool, +y: Bool, +f: Gc.Alt({x == False{} : Bool}, S.Yes(y)), h: N.Piece.now(g, e, l, cs, bs, v, p, k, c, x)) -> N.Piece.now(g, e, l, cs, bs, v, p, k, c, y):
  match cs h:
    case S.Cells{+m0, +shown, +notes, +ss} Inl{(a, (+s, (b, (i, (o, d)))))}:
      Inl{(a, (s, (b, (i, (o, busy(x, y, f, N.Room.rests(N.Prog.nums(g), S.Cells{m0, shown, notes, ss}, v, s), d))))))}
    case S.Cells{_, _, _, _} Inr{a}:
      Inr{a}

def lanes.if(x: Bool, +t: S.Task, +gs: T.Gots(), +rest: T.Tasks(), +l: Nat, +e: {S.Nats.has(S.Tasks.lanes(Con{t, rest}), l) == x : Bool}) -> Gc.Alt({S.Nats.has(S.Tasks.lanes(Con{t, rest}), l) == False{} : Bool}, S.Yes(S.Nats.has(S.Tasks.lanes(V.With(t, gs, rest)), l))):
  match x:
    case True{}:
      Inr{lanes.more(t, gs, rest, l, e)}
    case False{}:
      Inl{e}

def has.free(+g: N.Prog, +w0: Nat, +t: S.Task, +rest: T.Tasks(), +gs: T.Gots(), +vs: T.Nats(), +xs: List<&2, U32>, +cs: S.Cells, +bs: Mm.Buffers, +two: Nat, +b: Bool, +hi: Nat, +f: T.Facts(gs, T.See{xs, Con{t, rest}, cs, bs, two, b, vs}, 0n, hi), +v: Mm.Buffers, +l: Nat, h: Gc.Alt(S.Yes(S.Nats.has(S.Tasks.lanes(Con{t, rest}), 1n+l)), N.Lane.free(N.Prog.two(g), v, bs, N.Cells.notes(cs), S.Tasks.owns(Con{t, rest}), S.Tasks.wants(Con{t, rest}), vs))) ->
  Gc.Alt(S.Yes(S.Nats.has(S.Tasks.lanes(V.With(t, gs, rest)), 1n+l)), N.Lane.free(N.Prog.two(g), v, bs, N.Cells.notes(cs), S.Tasks.owns(V.With(t, gs, rest)), S.Tasks.wants(V.With(t, gs, rest)), vs)):
  match h:
    case Inl{a}:
      Inl{lanes.more(t, gs, rest, 1n+l, a)}
    case Inr{Inl{a}}:
      Inr{Inl{a}}
    case Inr{Inr{(a, (of, (+id, (+k, (le, (c, (d, (nt, (+w, (sd, (n, (o, fl))))))))))))}}:
      +op = T.open.none(Con{t, rest}, id, K.not.t(S.Nats.has(S.Tasks.wants(Con{t, rest}), id), w))
      Inr{Inr{(a, (of, (id, (k, (le, (c, (d, (nt, ((%Equal.sym(T.Nats(), S.Tasks.wants(V.With(t, gs, rest)), S.Tasks.wants(Con{t, rest}), V.wants.with(t, gs, rest)) : S.Yes(Bool.not(S.Nats.has(_, id))); w), (sd, (n,
        (owns.old(t, gs, rest, id, old.is(S.Nats.has(S.Tasks.owns(V.News(gs)), id), gs, Con{t, rest}, vs, xs, cs, bs, two, b, hi, id, {==}, f, Inl{op}), o), fl))))))))))))}}

def has(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +t: S.Task, +rest: T.Tasks(), +gs: T.Gots(), +vs: T.Nats(), +xs: List<&2, U32>, +cs: S.Cells, +bs: Mm.Buffers, +two: Nat, +b: Bool, +hi: Nat, +f: T.Facts(gs, T.See{xs, Con{t, rest}, cs, bs, two, b, vs}, 0n, hi), +v: Mm.Buffers, +p: U32, +n: U32, +c: U32, +l: Nat,
  h: N.Lane.has(N.Turn{g, q, s, N.Other(r), e, w0}, g, e, w0, Con{t, rest}, vs, cs, bs, v, p, n, c, l)) -> N.Lane.has(N.Turn{g, q, s, r, e, w}, g, e, 0n, V.With(t, gs, rest), vs, cs, bs, v, p, n, c, l):
  match h:
    case (fu, (a, (x, d))):
      (fu, (echo(g, q, s, r, e, w, w0, t, rest, gs, vs, xs, cs, bs, two, b, hi, f, v, N.Cells.notes(cs), a), (has.free(g, w0, t, rest, gs, vs, xs, cs, bs, two, b, hi, f, v, l, x),
        piece(g, e, l, cs, bs, v, p, n, c, S.Nats.has(S.Tasks.lanes(Con{t, rest}), 1n+l), S.Nats.has(S.Tasks.lanes(V.With(t, gs, rest)), 1n+l), lanes.if(S.Nats.has(S.Tasks.lanes(Con{t, rest}), 1n+l), t, gs, rest, 1n+l, {==}), d))))

def lanes(k: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +t: S.Task, +rest: T.Tasks(), +gs: T.Gots(), +vs: T.Nats(), +xs: List<&2, U32>, +cs: S.Cells, +bs: Mm.Buffers, +two: Nat, +b: Bool, +hi: Nat, +f: T.Facts(gs, T.See{xs, Con{t, rest}, cs, bs, two, b, vs}, 0n, hi), +p: U32, +n: U32, +c: U32,
  h: N.Lanes.now(k, N.Turn{g, q, s, N.Other(r), e, w0}, g, e, w0, Con{t, rest}, vs, cs, bs, p, n, c)) -> N.Lanes.now(k, N.Turn{g, q, s, r, e, w}, g, e, 0n, V.With(t, gs, rest), vs, cs, bs, p, n, c):
  match k h:
    case 0n _:
      Unit{}
    case 1n++l Tuple{Tuple{+v, Tuple{a, Inl{x}}}, more}:
      ((v, (a, Inl{x})), lanes(l, g, q, s, r, e, w, w0, t, rest, gs, vs, xs, cs, bs, two, b, hi, f, p, n, c, more))
    case 1n++l Tuple{Tuple{+v, Tuple{a, Inr{Tuple{x, d}}}}, more}:
      ((v, (a, Inr{(x, has(g, q, s, r, e, w, w0, t, rest, gs, vs, xs, cs, bs, two, b, hi, f, v, p, n, c, l, d))})), lanes(l, g, q, s, r, e, w, w0, t, rest, gs, vs, xs, cs, bs, two, b, hi, f, p, n, c, more))

# The bank that each lane reads
# -----------------------------

# a number is less than another one, or not
def either(l: Nat, w: Nat) -> {Bool.or(Nat.is_lt(l, w), Nat.is_le(w, l)) == True{} : Bool}:
  match l w:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+a 1n+b:
      either(a, b)

def next.read(+r: U32, +w0: Nat, +l: Nat, +o: Gc.Le(1n, w0)) -> {N.Bank.next(N.Other(r), w0, w0, l) == N.Other(r) : U32}:
  %Equal.sym(Bool, Bool.and(Nat.is_le(1n, w0), Bool.or(Nat.is_lt(l, w0), Nat.is_le(w0, l))), True{}, K.and.i(Nat.is_le(1n, w0), Bool.or(Nat.is_lt(l, w0), Nat.is_le(w0, l)), o, either(l, w0))) : {Bool.pick(U32, _, N.Other(r), N.Other(N.Other(r))) == N.Other(r) : U32}
  {==}

def banks(k: Nat, +bs: Mm.Buffers, +two: Nat, +r: U32, +w: Nat, +w0: Nat, +o: Gc.Le(1n, w0), h: N.Banks.next(k, bs, two, N.Other(r), w0, w0)) -> N.Banks.next(k, bs, two, r, 0n, w):
  match k h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{a, b}:
      ((%next.read(r, w0, 1n+p, o) : S.Bank.of(bs, two, _, 1n+p); a), banks(p, bs, two, r, w, w0, o, b))

def banks.now(+bs: Mm.Buffers, +two: Nat, +r: U32, +w: Nat, +w0: Nat, +o: Gc.Le(1n, w0), +h: Two(r), b: N.Banks.now(bs, two, N.Other(r), w0, w0)) -> N.Banks.now(bs, two, r, 0n, w):
  match b:
    case (_, (p, rest)):
      (small(r, h), ((%next.read(r, w0, 0n, o) : S.Link.is(bs, two, G.At.parity(), _); p), banks(Nat.sub(N.Lanes.most(), 1n), bs, two, r, w, w0, o, rest)))

# The offers of the lanes are the same
# ------------------------------------

def offers(n: Nat, +l: Nat, +t: S.Task, +gs: T.Gots(), +rest: T.Tasks()) -> N.Offers.same(n, l, Con{t, rest}, V.With(t, gs, rest)):
  match n:
    case 0n:
      Unit{}
    case 1n+k:
      (V.offers.with(t, gs, rest, l), offers(k, 1n+l, t, gs, rest))

# The new tasks begin in this dispatch
# ------------------------------------

def open.nil() -> {0n == As.Open(0) : Nat}:
  {==}

# who shows an offer is one of the list
def nth.len(j: Nat, xs: List<&2, U32>, +k: Nat, h: S.Yes(Nat.is_lt(k, As.Open(Gr.Nth(j, xs))))) -> Gc.Le(1n+j, List.length(&2, U32, xs)):
  match j xs:
    case _ Nil{}:
      K.lt.zero(Gc.Le(1n+j, 0n), k, h)
    case 0n Con{_, +rest}:
      K.le.of_zero(List.length(&2, U32, rest))
    case 1n+(+i) Con{_, +rest}:
      nth.len(i, rest, k, h)

# each board has 4 offers or fewer
def Fews(xs: List<&2, U32>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{x, rest}:
      Gc.And(Gc.Le(As.Open(x), 4n), Fews(rest))

def fews(xs: List<&2, U32>, +l: Nat, +e: U32, +ts: T.Tasks(), +bs: Mm.Buffers, +two: Nat, +b: Bool, h: B.All.seen(xs, l, e, ts, bs, two, b)) -> Fews(xs):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{a, d}:
      (K.p2.fst(Gc.Le(As.Open(x), 4n), {As.Free(x) && Bool.not(Nat.is_eq(As.Open(x), 0n)) == False{} : Bool}, B.few(x, e, ts, bs, two, l, b, a)), fews(rest, 1n+l, e, ts, bs, two, b, d))

def nth.few(j: Nat, xs: List<&2, U32>, h: Fews(xs)) -> Gc.Le(As.Open(Gr.Nth(j, xs)), 4n):
  match j xs h:
    case _ Nil{} _:
      {==}
    case 0n Con{_, _} Tuple{a, _}:
      a
    case 1n+i Con{_, +rest} Tuple{_, d}:
      nth.few(i, rest, d)

def Rest(+g: N.Prog, +r: U32, +e: U32, +w: Nat, +ts: T.Tasks(), +vs: T.Nats(), +cs: S.Cells, +bs: Mm.Buffers, +xs: List<&2, U32>) -> Data:
  Gc.And(Gc.Le(List.length(&2, U32, xs), w), Gc.And(Fews(xs), Gc.And(Rd.Wide(xs, bs, N.Prog.two(g), N.Other(r)), Rd.Rooms(g, N.Other(r), e, ts, vs, cs, bs, xs))))

# what this dispatch knows of the list: xs is what it reads
def Reads(+g: N.Prog, +r: U32, +e: U32, +w: Nat, +ts: T.Tasks(), +vs: T.Nats(), +cs: S.Cells, +bs: Mm.Buffers, +xs: List<&2, U32>) -> Data:
  Gc.And(N.Shows(xs, bs, N.Prog.two(g), N.Other(r), e), Rest(g, r, e, w, ts, vs, cs, bs, xs))

def due(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +ts: T.Tasks(), +vs: T.Nats(), +xs: List<&2, U32>, +cs: S.Cells, +bs: Mm.Buffers, +l: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), rd: Reads(g, r, e, w, ts, vs, cs, bs, xs), h: Gc.And(Gc.Le(1n+l, w), T.Fact(T.See{xs, ts, cs, bs, N.Prog.two(g), U32.is_eq(N.Other(r), 1), vs}, l, id, o, fs))) ->
  N.Task.due(N.Turn{g, q, s, r, e, w}, 0n, cs, bs, S.Task.new(id, o, fs, l)):
  match rd h:
    case Tuple{+sh, Tuple{+le, Tuple{fw, Tuple{wd, rm}}}} Tuple{lt, Tuple{(+j, (+k, (+tk, (sl, _)))), Tuple{rc, Tuple{nl, _}}}}:
      +fr = K.p2.fst(As.Yes(As.Free(Gr.Nth(l, xs))), K.P2({Nat.add(As.Opens(As.First(j, xs)), k) == As.Frees(As.First(l, xs)) : Nat}, As.Yes(Nat.is_lt(k, As.Open(Gr.Nth(j, xs))))), tk)
      +op = K.p2.snd({Nat.add(As.Opens(As.First(j, xs)), k) == As.Frees(As.First(l, xs)) : Nat}, As.Yes(Nat.is_lt(k, As.Open(Gr.Nth(j, xs)))), K.p2.snd(As.Yes(As.Free(Gr.Nth(l, xs))), K.P2({Nat.add(As.Opens(As.First(j, xs)), k) == As.Frees(As.First(l, xs)) : Nat}, As.Yes(Nat.is_lt(k, As.Open(Gr.Nth(j, xs))))), tk))
      (((K.le.of_zero(l), lt), Rd.waits(g, N.Other(r), e, ts, vs, cs, bs, xs, l, fr, nl, sh, rm)), ({==}, (rc, (xs, (j, (k, (K.le.trans(1n+k, As.Open(Gr.Nth(j, xs)), 4n, K.lt.le(k, As.Open(Gr.Nth(j, xs)), op), nth.few(j, xs, fw)), (sh, (Rd.wide(xs, bs, N.Prog.two(g), N.Other(r), w, j, k, op, le, wd), (tk, sl))))))))))

def taken(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +ts: T.Tasks(), +vs: T.Nats(), +xs: List<&2, U32>, +cs: S.Cells, +bs: Mm.Buffers, +l: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), rd: Reads(g, r, e, w, ts, vs, cs, bs, xs), h: T.Fact(T.See{xs, ts, cs, bs, N.Prog.two(g), U32.is_eq(N.Other(r), 1), vs}, l, id, o, fs)) ->
  N.Taken(N.Turn{g, q, s, r, e, w}, 0n, bs, id):
  match rd h:
    case Tuple{sh, Tuple{+le, Tuple{_, Tuple{wd, _}}}} Tuple{(+j, (+k, (+tk, (sl, _)))), _}:
      +lt = K.p2.snd({Nat.add(As.Opens(As.First(j, xs)), k) == As.Frees(As.First(l, xs)) : Nat}, As.Yes(Nat.is_lt(k, As.Open(Gr.Nth(j, xs)))), K.p2.snd(As.Yes(As.Free(Gr.Nth(l, xs))), K.P2({Nat.add(As.Opens(As.First(j, xs)), k) == As.Frees(As.First(l, xs)) : Nat}, As.Yes(Nat.is_lt(k, As.Open(Gr.Nth(j, xs))))), tk))
      (xs, (l, (j, (k, ((K.le.of_zero(j), K.le.trans(1n+j, List.length(&2, U32, xs), w, nth.len(j, xs, k, lt), le)), (sh, (Rd.wide(xs, bs, N.Prog.two(g), N.Other(r), w, j, k, lt, le, wd), (tk, sl))))))))

def news(+fr: Maybe<&2, N.Far>, gs: T.Gots(), +lo: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +ts: T.Tasks(), +vs: T.Nats(), +xs: List<&2, U32>, +cs: S.Cells, +bs: Mm.Buffers, +rd: Reads(g, r, e, w, ts, vs, cs, bs, xs), f: T.Facts(gs, T.See{xs, ts, cs, bs, N.Prog.two(g), U32.is_eq(N.Other(r), 1), vs}, lo, w), +rest: T.Tasks(), h: N.Tasks.now.far(fr, rest, N.Turn{g, q, s, r, e, w}, 0n, vs, cs, bs)) ->
  N.Tasks.now.far(fr, V.And(V.News(gs), rest), N.Turn{g, q, s, r, e, w}, 0n, vs, cs, bs):
  match gs f:
    case Nil{} _:
      h
    case Con{T.Got{+l, +id, +o, +fs}, +more} Tuple{Tuple{_, lt}, Tuple{a, b}}:
      (Inr{Inl{due(g, q, s, r, e, w, ts, vs, xs, cs, bs, l, id, o, fs, rd, (lt, a))}}, news(fr, more, 1n+l, g, q, s, r, e, w, ts, vs, xs, cs, bs, rd, b, rest, h))

def tasks.new(+fr: Maybe<&2, N.Far>, +t: S.Task, +rest: T.Tasks(), +gs: T.Gots(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +vs: T.Nats(), +xs: List<&2, U32>, +cs: S.Cells, +bs: Mm.Buffers, +rd: Reads(g, r, e, w, Con{t, rest}, vs, cs, bs, xs), +f: T.Facts(gs, T.See{xs, Con{t, rest}, cs, bs, N.Prog.two(g), U32.is_eq(N.Other(r), 1), vs}, 0n, w),
  h: N.Tasks.now.far(fr, Con{t, rest}, N.Turn{g, q, s, r, e, w}, 0n, vs, cs, bs)) -> N.Tasks.now.far(fr, V.With(t, gs, rest), N.Turn{g, q, s, r, e, w}, 0n, vs, cs, bs):
  match h:
    case (a, c):
      (a, news(fr, gs, 0n, g, q, s, r, e, w, Con{t, rest}, vs, xs, cs, bs, rd, f, rest, c))

# An open offer that somebody gets now
# ------------------------------------

def open.got(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +t: S.Task, +rest: T.Tasks(), +gs: T.Gots(), +vs: T.Nats(), +xs: List<&2, U32>, +cs: S.Cells, +bs: Mm.Buffers, +rd: Reads(g, r, e, w, Con{t, rest}, vs, cs, bs, xs), +f: T.Facts(gs, T.See{xs, Con{t, rest}, cs, bs, N.Prog.two(g), U32.is_eq(N.Other(r), 1), vs}, 0n, w), +id: Nat,
  i: Hp.Ex(Nat, m => Hp.Ex(S.Offer, u => Hp.Ex(S.Frames(), hs => T.Got.in(gs, T.Got{m, id, u, hs}))))) -> N.Taken(N.Turn{g, q, s, r, e, w}, 0n, bs, id):
  match i:
    case (+m, (+u, (+hs, k))):
      +v = {T.See{xs, Con{t, rest}, cs, bs, N.Prog.two(g), U32.is_eq(N.Other(r), 1), vs} : T.See}
      taken(g, q, s, r, e, w, Con{t, rest}, vs, xs, cs, bs, m, id, u, hs, rd, K.p2.snd(Gc.Le(1n+m, w), T.Fact(v, m, id, u, hs), fact.at(gs, v, 0n, w, m, id, u, hs, f, k)))

def open.if(c: Bool, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +t: S.Task, +rest: T.Tasks(), +gs: T.Gots(), +vs: T.Nats(), +xs: List<&2, U32>, +cs: S.Cells, +bs: Mm.Buffers, +rd: Reads(g, r, e, w, Con{t, rest}, vs, cs, bs, xs), +f: T.Facts(gs, T.See{xs, Con{t, rest}, cs, bs, N.Prog.two(g), U32.is_eq(N.Other(r), 1), vs}, 0n, w), +id: Nat, +eq: {S.Nats.has(S.Tasks.owns(V.News(gs)), id) == c : Bool},
  h: Gc.Alt(S.Yes(Bool.not(S.Nats.has(L.On(S.Tasks.owns(Con{t, rest}), vs), id))), N.Taken(N.Turn{g, q, s, N.Other(r), e, w0}, w0, bs, id))) -> Gc.Alt(S.Yes(Bool.not(S.Nats.has(L.On(S.Tasks.owns(V.With(t, gs, rest)), vs), id))), N.Taken(N.Turn{g, q, s, r, e, w}, 0n, bs, id)):
  match c h:
    case True{} _:
      Inr{open.got(g, q, s, r, e, w, t, rest, gs, vs, xs, cs, bs, rd, f, id, in.owns(gs, id, eq))}
    case False{} Inl{a}:
      Inl{no.yes(S.Nats.has(L.On(S.Tasks.owns(V.With(t, gs, rest)), vs), id), V.owns.none(t, gs, rest, vs, id, eq, V.none.either(S.Nats.has(S.Tasks.owns(Con{t, rest}), id), S.Nats.has(vs, id), (%O.has.and(S.Tasks.owns(Con{t, rest}), vs, id) : T.No(_); K.not.t(S.Nats.has(L.On(S.Tasks.owns(Con{t, rest}), vs), id), a)))))}
    case False{} Inr{a}:
      Empty.absurd(Gc.Alt(S.Yes(Bool.not(S.Nats.has(L.On(S.Tasks.owns(V.With(t, gs, rest)), vs), id))), N.Taken(N.Turn{g, q, s, r, e, w}, 0n, bs, id)), T.taken.none(g, q, s, N.Other(r), e, w0, bs, id, a))

def opens(ids: T.Nats(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +t: S.Task, +rest: T.Tasks(), +gs: T.Gots(), +vs: T.Nats(), +xs: List<&2, U32>, +cs: S.Cells, +bs: Mm.Buffers, +rd: Reads(g, r, e, w, Con{t, rest}, vs, cs, bs, xs), +f: T.Facts(gs, T.See{xs, Con{t, rest}, cs, bs, N.Prog.two(g), U32.is_eq(N.Other(r), 1), vs}, 0n, w),
  h: N.Opens.now(ids, N.Turn{g, q, s, N.Other(r), e, w0}, w0, L.On(S.Tasks.owns(Con{t, rest}), vs), bs)) -> N.Opens.now(ids, N.Turn{g, q, s, r, e, w}, 0n, L.On(S.Tasks.owns(V.With(t, gs, rest)), vs), bs):
  match ids h:
    case Nil{} _:
      Unit{}
    case Con{+id, +more} Tuple{a, b}:
      (open.if(S.Nats.has(S.Tasks.owns(V.News(gs)), id), g, q, s, r, e, w, w0, t, rest, gs, vs, xs, cs, bs, rd, f, id, {==}, a), opens(more, g, q, s, r, e, w, w0, t, rest, gs, vs, xs, cs, bs, rd, f, b))

# Nobody left an offer that somebody gets
# ---------------------------------------

def lefts.news(gs: T.Gots(), +rest: T.Tasks()) -> {N.Tasks.lefts(V.And(V.News(gs), rest)) == N.Tasks.lefts(rest) : T.Nats()}:
  match gs:
    case Nil{}:
      {==}
    case Con{T.Got{_, _, _, _}, +more}:
      lefts.news(more, rest)

def lefts.with(t: S.Task, +gs: T.Gots(), +rest: T.Tasks()) -> {N.Tasks.lefts(V.With(t, gs, rest)) == N.Tasks.lefts(Con{t, rest}) : T.Nats()}:
  match t:
    case S.Task{_, S.Hand.left{}, S.Point.waits{+id, _, _, _}, _}:
      Equal.cong(T.Nats(), T.Nats(), z => Con{id, z}, N.Tasks.lefts(V.And(V.News(gs), rest)), N.Tasks.lefts(rest), lefts.news(gs, rest))
    case S.Task{_, S.Hand.leaves{_}, S.Point.waits{+id, _, _, _}, _}:
      Equal.cong(T.Nats(), T.Nats(), z => Con{id, z}, N.Tasks.lefts(V.And(V.News(gs), rest)), N.Tasks.lefts(rest), lefts.news(gs, rest))
    case S.Task{_, S.Hand.left{}, S.Point.call{_}, _}:
      lefts.news(gs, rest)
    case S.Task{_, S.Hand.leaves{_}, S.Point.call{_}, _}:
      lefts.news(gs, rest)
    case S.Task{_, S.Hand.runs{_}, _, _}:
      lefts.news(gs, rest)
    case S.Task{_, S.Hand.parks{}, _, _}:
      lefts.news(gs, rest)

def flags.con(+id: Nat, +rest: T.Nats(), +c: T.Nats(), +ls: T.Nats(), +bs: Mm.Buffers, x: Gc.Alt(S.Yes(S.Nats.has(ls, id)), Gc.And(S.Note.is(bs, id, 6, 0), S.Note.is(bs, id, 7, 0))), h: Gc.And(N.Flags.now(rest, ls, bs), N.Flags.now(c, ls, bs))) -> Gc.And(N.Flags.now(Con{id, rest}, ls, bs), N.Flags.now(c, ls, bs)):
  match h:
    case (a, b):
      ((x, a), b)

def flags.parts(a: T.Nats(), +c: T.Nats(), +ls: T.Nats(), +bs: Mm.Buffers, h: N.Flags.now(L.On(a, c), ls, bs)) -> Gc.And(N.Flags.now(a, ls, bs), N.Flags.now(c, ls, bs)):
  match a h:
    case Nil{} k:
      (Unit{}, k)
    case Con{+id, +rest} Tuple{x, y}:
      flags.con(id, rest, c, ls, bs, x, flags.parts(rest, c, ls, bs, y))

def flags.join(a: T.Nats(), +c: T.Nats(), +ls: T.Nats(), +bs: Mm.Buffers, x: N.Flags.now(a, ls, bs), y: N.Flags.now(c, ls, bs)) -> N.Flags.now(L.On(a, c), ls, bs):
  match a x:
    case Nil{} _:
      y
    case Con{_, +rest} Tuple{u, v}:
      (u, flags.join(rest, c, ls, bs, v, y))

def Flag(+id: Nat, +ls: T.Nats(), +bs: Mm.Buffers) -> Data:
  Gc.Alt(S.Yes(S.Nats.has(ls, id)), Gc.And(S.Note.is(bs, id, 6, 0), S.Note.is(bs, id, 7, 0)))

def flag.if(c: Bool, +x: Nat, +rest: T.Nats(), +id: Nat, +ls: T.Nats(), +bs: Mm.Buffers, +e: {Nat.is_eq(id, x) == c : Bool}, a: Flag(x, ls, bs), i: S.Yes(Bool.or(c, S.Nats.has(rest, id))), f: S.Yes(S.Nats.has(rest, id)) -> Flag(id, ls, bs)) -> Flag(id, ls, bs):
  match c:
    case True{}:
      %Equal.sym(Nat, id, x, K.eq.nat(id, x, e)) : Flag(_, ls, bs)
      a
    case False{}:
      f(i)

def flag.at(ids: T.Nats(), +id: Nat, +ls: T.Nats(), +bs: Mm.Buffers, h: N.Flags.now(ids, ls, bs), i: S.Yes(S.Nats.has(ids, id))) -> Flag(id, ls, bs):
  match ids h:
    case Nil{} _:
      K.ff(Flag(id, ls, bs), i)
    case Con{+x, +rest} Tuple{a, +b}:
      flag.if(Nat.is_eq(id, x), x, rest, id, ls, bs, {==}, a, i, z => flag.at(rest, id, ls, bs, b, z))

# the offers of gs were open
def flags.news(gs: T.Gots(), +lo: Nat, +hi: Nat, +xs: List<&2, U32>, +ts: T.Tasks(), +cs: S.Cells, +bs: Mm.Buffers, +two: Nat, +b: Bool, +vs: T.Nats(), +ls: T.Nats(), +o: N.Flags.now(N.Tasks.open(ts), ls, bs), f: T.Facts(gs, T.See{xs, ts, cs, bs, two, b, vs}, lo, hi)) -> N.Flags.now(S.Tasks.owns(V.News(gs)), ls, bs):
  match gs f:
    case Nil{} _:
      Unit{}
    case Con{T.Got{+l, +id, _, _}, +more} Tuple{_, Tuple{Tuple{(+j, (+k, (_, (_, (+p, _))))), _}, c}}:
      (flag.at(N.Tasks.open(ts), id, ls, bs, o, T.at.open(ts, j, k, id, p)), flags.news(more, 1n+l, hi, xs, ts, cs, bs, two, b, vs, ls, o, c))

def flags.join.three(+a: T.Nats(), +n: T.Nats(), +c: T.Nats(), +op: T.Nats(), +ls: T.Nats(), +bs: Mm.Buffers, y: N.Flags.now(n, ls, bs), h: Gc.And(N.Flags.now(a, ls, bs), N.Flags.now(c, ls, bs)), z: N.Flags.now(op, ls, bs)) -> N.Flags.now(L.On(L.On(a, L.On(n, c)), op), ls, bs):
  match h:
    case (x, w):
      flags.join(L.On(a, L.On(n, c)), op, ls, bs, flags.join(a, L.On(n, c), ls, bs, x, flags.join(n, c, ls, bs, y, w)), z)

def flags.mix(+t: S.Task, +rest: T.Tasks(), +gs: T.Gots(), +xs: List<&2, U32>, +cs: S.Cells, +bs: Mm.Buffers, +two: Nat, +b: Bool, +vs: T.Nats(), +hi: Nat, +f: T.Facts(gs, T.See{xs, Con{t, rest}, cs, bs, two, b, vs}, 0n, hi), +ls: T.Nats(), h: Gc.And(N.Flags.now(S.Tasks.owns(Con{t, rest}), ls, bs), N.Flags.now(N.Tasks.open(Con{t, rest}), ls, bs))) ->
  N.Flags.now(L.On(S.Tasks.owns(V.With(t, gs, rest)), N.Tasks.open(Con{t, rest})), ls, bs):
  match h:
    case (x, +o):
      +a = P.Own.ids(Al.Task.own(t))
      %Equal.sym(T.Nats(), S.Tasks.owns(V.With(t, gs, rest)), L.On(a, S.Tasks.owns(V.And(V.News(gs), rest))), P.owns.con(t, V.And(V.News(gs), rest))) : N.Flags.now(L.On(_, N.Tasks.open(Con{t, rest})), ls, bs)
      %Equal.sym(T.Nats(), S.Tasks.owns(V.And(V.News(gs), rest)), L.On(S.Tasks.owns(V.News(gs)), S.Tasks.owns(rest)), P.owns.app(V.News(gs), rest)) : N.Flags.now(L.On(L.On(a, _), N.Tasks.open(Con{t, rest})), ls, bs)
      flags.join.three(a, S.Tasks.owns(V.News(gs)), S.Tasks.owns(rest), N.Tasks.open(Con{t, rest}), ls, bs, flags.news(gs, 0n, hi, xs, Con{t, rest}, cs, bs, two, b, vs, ls, o, f), flags.parts(a, S.Tasks.owns(rest), ls, bs, (%P.owns.con(t, rest) : N.Flags.now(_, ls, bs); x)), o)

def flags(+t: S.Task, +rest: T.Tasks(), +gs: T.Gots(), +xs: List<&2, U32>, +cs: S.Cells, +bs: Mm.Buffers, +two: Nat, +b: Bool, +vs: T.Nats(), +hi: Nat, +f: T.Facts(gs, T.See{xs, Con{t, rest}, cs, bs, two, b, vs}, 0n, hi), h: N.Flags.now(L.On(S.Tasks.owns(Con{t, rest}), N.Tasks.open(Con{t, rest})), N.Tasks.lefts(Con{t, rest}), bs)) ->
  N.Flags.now(L.On(S.Tasks.owns(V.With(t, gs, rest)), N.Tasks.open(Con{t, rest})), N.Tasks.lefts(V.With(t, gs, rest)), bs):
  %Equal.sym(T.Nats(), N.Tasks.lefts(V.With(t, gs, rest)), N.Tasks.lefts(Con{t, rest}), lefts.with(t, gs, rest)) : N.Flags.now(L.On(S.Tasks.owns(V.With(t, gs, rest)), N.Tasks.open(Con{t, rest})), _, bs)
  flags.mix(t, rest, gs, xs, cs, bs, two, b, vs, hi, f, N.Tasks.lefts(Con{t, rest}), flags.parts(S.Tasks.owns(Con{t, rest}), N.Tasks.open(Con{t, rest}), N.Tasks.lefts(Con{t, rest}), bs, h))

# When a dispatch begins nobody takes an offer of the one before, and who has still to write a word of a record has it still
def fresh.start(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +bs: Mm.Buffers, +owns: T.Nats(), +ow: T.Nats(), +id: Nat, h: N.Fresh.one(N.Turn{g, q, s, N.Other(r), e, w0}, w0, owns, bs, id)) -> N.Fresh.one(N.Turn{g, q, s, r, e, w}, 0n, ow, bs, id):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Inl{Tuple{_, a}}}:
      Empty.absurd(N.Fresh.one(N.Turn{g, q, s, r, e, w}, 0n, ow, bs, id), T.taken.none(g, q, s, N.Other(r), e, w0, bs, id, a))
    case Inr{Inr{a}}:
      Inr{Inr{a}}

def fresh.starts(ids: T.Nats(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +bs: Mm.Buffers, +owns: T.Nats(), +ow: T.Nats(), h: N.Fresh.now(ids, N.Turn{g, q, s, N.Other(r), e, w0}, w0, owns, bs)) -> N.Fresh.now(ids, N.Turn{g, q, s, r, e, w}, 0n, ow, bs):
  match ids h:
    case Nil{} _:
      Unit{}
    case Con{+id, +more} Tuple{a, b}:
      (fresh.start(g, q, s, r, e, w, w0, bs, owns, ow, id, a), fresh.starts(more, g, q, s, r, e, w, w0, bs, owns, ow, b))

def fresh.con(+id: Nat, +rest: T.Nats(), +c: T.Nats(), +nt: N.Turn, +o1: Nat, +ow: T.Nats(), +bs: Mm.Buffers, x: N.Fresh.one(nt, o1, ow, bs, id), h: Gc.And(N.Fresh.now(rest, nt, o1, ow, bs), N.Fresh.now(c, nt, o1, ow, bs))) -> Gc.And(N.Fresh.now(Con{id, rest}, nt, o1, ow, bs), N.Fresh.now(c, nt, o1, ow, bs)):
  match h:
    case (a, b):
      ((x, a), b)

def fresh.parts(a: T.Nats(), +c: T.Nats(), +nt: N.Turn, +o1: Nat, +ow: T.Nats(), +bs: Mm.Buffers, h: N.Fresh.now(L.On(a, c), nt, o1, ow, bs)) -> Gc.And(N.Fresh.now(a, nt, o1, ow, bs), N.Fresh.now(c, nt, o1, ow, bs)):
  match a h:
    case Nil{} k:
      (Unit{}, k)
    case Con{+id, +rest} Tuple{x, y}:
      fresh.con(id, rest, c, nt, o1, ow, bs, x, fresh.parts(rest, c, nt, o1, ow, bs, y))

def fresh.join(a: T.Nats(), +c: T.Nats(), +nt: N.Turn, +o1: Nat, +ow: T.Nats(), +bs: Mm.Buffers, x: N.Fresh.now(a, nt, o1, ow, bs), y: N.Fresh.now(c, nt, o1, ow, bs)) -> N.Fresh.now(L.On(a, c), nt, o1, ow, bs):
  match a x:
    case Nil{} _:
      y
    case Con{_, +rest} Tuple{u, v}:
      (u, fresh.join(rest, c, nt, o1, ow, bs, v, y))

def fresh.if(c: Bool, +x: Nat, +rest: T.Nats(), +id: Nat, +nt: N.Turn, +o1: Nat, +ow: T.Nats(), +bs: Mm.Buffers, +e: {Nat.is_eq(id, x) == c : Bool}, a: N.Fresh.one(nt, o1, ow, bs, x), i: S.Yes(Bool.or(c, S.Nats.has(rest, id))), f: S.Yes(S.Nats.has(rest, id)) -> N.Fresh.one(nt, o1, ow, bs, id)) -> N.Fresh.one(nt, o1, ow, bs, id):
  match c:
    case True{}:
      %Equal.sym(Nat, id, x, K.eq.nat(id, x, e)) : N.Fresh.one(nt, o1, ow, bs, _)
      a
    case False{}:
      f(i)

def fresh.at(ids: T.Nats(), +id: Nat, +nt: N.Turn, +o1: Nat, +ow: T.Nats(), +bs: Mm.Buffers, h: N.Fresh.now(ids, nt, o1, ow, bs), i: S.Yes(S.Nats.has(ids, id))) -> N.Fresh.one(nt, o1, ow, bs, id):
  match ids h:
    case Nil{} _:
      K.ff(N.Fresh.one(nt, o1, ow, bs, id), i)
    case Con{+x, +rest} Tuple{a, +b}:
      fresh.if(Nat.is_eq(id, x), x, rest, id, nt, o1, ow, bs, {==}, a, i, z => fresh.at(rest, id, nt, o1, ow, bs, b, z))

def fresh.news(gs: T.Gots(), +lo: Nat, +hi: Nat, +xs: List<&2, U32>, +ts: T.Tasks(), +cs: S.Cells, +bs: Mm.Buffers, +two: Nat, +b: Bool, +vs: T.Nats(), +nt: N.Turn, +o1: Nat, +ow: T.Nats(), +o: N.Fresh.now(N.Tasks.open(ts), nt, o1, ow, bs), f: T.Facts(gs, T.See{xs, ts, cs, bs, two, b, vs}, lo, hi)) -> N.Fresh.now(S.Tasks.owns(V.News(gs)), nt, o1, ow, bs):
  match gs f:
    case Nil{} _:
      Unit{}
    case Con{T.Got{+l, +id, _, _}, +more} Tuple{_, Tuple{Tuple{(+j, (+k, (_, (_, (+p, _))))), _}, c}}:
      (fresh.at(N.Tasks.open(ts), id, nt, o1, ow, bs, o, T.at.open(ts, j, k, id, p)), fresh.news(more, 1n+l, hi, xs, ts, cs, bs, two, b, vs, nt, o1, ow, o, c))

def fresh.join.three(+a: T.Nats(), +n: T.Nats(), +c: T.Nats(), +op: T.Nats(), +nt: N.Turn, +o1: Nat, +ow: T.Nats(), +bs: Mm.Buffers, y: N.Fresh.now(n, nt, o1, ow, bs), h: Gc.And(N.Fresh.now(a, nt, o1, ow, bs), N.Fresh.now(c, nt, o1, ow, bs)), z: N.Fresh.now(op, nt, o1, ow, bs)) -> N.Fresh.now(L.On(L.On(a, L.On(n, c)), op), nt, o1, ow, bs):
  match h:
    case (x, w):
      fresh.join(L.On(a, L.On(n, c)), op, nt, o1, ow, bs, fresh.join(a, L.On(n, c), nt, o1, ow, bs, x, fresh.join(n, c, nt, o1, ow, bs, y, w)), z)

def fresh.mix(+t: S.Task, +rest: T.Tasks(), +gs: T.Gots(), +xs: List<&2, U32>, +cs: S.Cells, +bs: Mm.Buffers, +two: Nat, +b: Bool, +vs: T.Nats(), +hi: Nat, +f: T.Facts(gs, T.See{xs, Con{t, rest}, cs, bs, two, b, vs}, 0n, hi), +nt: N.Turn, +o1: Nat, +ow: T.Nats(), h: Gc.And(N.Fresh.now(S.Tasks.owns(Con{t, rest}), nt, o1, ow, bs), N.Fresh.now(N.Tasks.open(Con{t, rest}), nt, o1, ow, bs))) ->
  N.Fresh.now(L.On(S.Tasks.owns(V.With(t, gs, rest)), N.Tasks.open(Con{t, rest})), nt, o1, ow, bs):
  match h:
    case (x, +o):
      +a = P.Own.ids(Al.Task.own(t))
      %Equal.sym(T.Nats(), S.Tasks.owns(V.With(t, gs, rest)), L.On(a, S.Tasks.owns(V.And(V.News(gs), rest))), P.owns.con(t, V.And(V.News(gs), rest))) : N.Fresh.now(L.On(_, N.Tasks.open(Con{t, rest})), nt, o1, ow, bs)
      %Equal.sym(T.Nats(), S.Tasks.owns(V.And(V.News(gs), rest)), L.On(S.Tasks.owns(V.News(gs)), S.Tasks.owns(rest)), P.owns.app(V.News(gs), rest)) : N.Fresh.now(L.On(L.On(a, _), N.Tasks.open(Con{t, rest})), nt, o1, ow, bs)
      fresh.join.three(a, S.Tasks.owns(V.News(gs)), S.Tasks.owns(rest), N.Tasks.open(Con{t, rest}), nt, o1, ow, bs, fresh.news(gs, 0n, hi, xs, Con{t, rest}, cs, bs, two, b, vs, nt, o1, ow, o, f), fresh.parts(a, S.Tasks.owns(rest), nt, o1, ow, bs, (%P.owns.con(t, rest) : N.Fresh.now(_, nt, o1, ow, bs); x)), o)

def fresh(+t: S.Task, +rest: T.Tasks(), +gs: T.Gots(), +xs: List<&2, U32>, +cs: S.Cells, +bs: Mm.Buffers, +two: Nat, +b: Bool, +vs: T.Nats(), +hi: Nat, +f: T.Facts(gs, T.See{xs, Con{t, rest}, cs, bs, two, b, vs}, 0n, hi), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +ow: T.Nats(),
  h: N.Fresh.now(L.On(S.Tasks.owns(Con{t, rest}), N.Tasks.open(Con{t, rest})), N.Turn{g, q, s, N.Other(r), e, w0}, w0, S.Tasks.owns(Con{t, rest}), bs)) -> N.Fresh.now(L.On(S.Tasks.owns(V.With(t, gs, rest)), N.Tasks.open(Con{t, rest})), N.Turn{g, q, s, r, e, w}, 0n, ow, bs):
  +nt = {N.Turn{g, q, s, r, e, w} : N.Turn}
  fresh.mix(t, rest, gs, xs, cs, bs, two, b, vs, hi, f, nt, 0n, ow, fresh.parts(S.Tasks.owns(Con{t, rest}), N.Tasks.open(Con{t, rest}), nt, 0n, ow, bs, fresh.starts(L.On(S.Tasks.owns(Con{t, rest}), N.Tasks.open(Con{t, rest})), g, q, s, r, e, w, w0, bs, S.Tasks.owns(Con{t, rest}), ow, h)))

# Each lane that will get an offer has its task
# ---------------------------------------------

def Is.new(g: T.Got, +u: S.Task) -> Data:
  match g:
    case T.Got{l, id, +o, +fs}:
      {S.Task.new(id, o, fs, l) == u : S.Task}

def same.new(+g: T.Got, +l: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), e: {g == T.Got{l, id, o, fs} : T.Got}) -> Is.new(g, S.Task.new(id, o, fs, l)):
  %Equal.sym(T.Got, g, T.Got{l, id, o, fs}, e) : Is.new(_, S.Task.new(id, o, fs, l))
  {==}

def task.in(gs: T.Gots(), +rest: T.Tasks(), +l: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), i: T.Got.in(gs, T.Got{l, id, o, fs})) -> N.Task.in(V.And(V.News(gs), rest), S.Task.new(id, o, fs, l)):
  match gs i:
    case Nil{} z:
      Empty.absurd(N.Task.in(rest, S.Task.new(id, o, fs, l)), z)
    case Con{T.Got{+l2, +id2, +o2, +fs2}, _} Inl{e}:
      Inl{same.new(T.Got{l2, id2, o2, fs2}, l, id, o, fs, e)}
    case Con{T.Got{_, _, _, _}, +more} Inr{k}:
      Inr{task.in(more, rest, l, id, o, fs, k)}

def taker(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +t: S.Task, +rest: T.Tasks(), +gs: T.Gots(), +vs: T.Nats(), +xs: List<&2, U32>, +cs: S.Cells, +bs: Mm.Buffers, +rd: Reads(g, r, e, w, Con{t, rest}, vs, cs, bs, xs), +f: T.Facts(gs, T.See{xs, Con{t, rest}, cs, bs, N.Prog.two(g), U32.is_eq(N.Other(r), 1), vs}, 0n, w), +l: Nat, h: T.Done(xs, gs, l)) ->
  N.Taker.now(N.Turn{g, q, s, r, e, w}, 0n, cs, bs, xs, V.With(t, gs, rest), l):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Inl{a}}:
      Inr{Inl{a}}
    case Inr{Inr{(+id, (+o, (+fs, +i)))}}:
      Inr{Inr{(S.Task.new(id, o, fs, l), (Inr{task.in(gs, rest, l, id, o, fs, i)}, ({==}, due(g, q, s, r, e, w, Con{t, rest}, vs, xs, cs, bs, l, id, o, fs, rd, fact.at(gs, T.See{xs, Con{t, rest}, cs, bs, N.Prog.two(g), U32.is_eq(N.Other(r), 1), vs}, 0n, w, l, id, o, fs, f, i)))))}}

def takers(n: Nat, +l: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +t: S.Task, +rest: T.Tasks(), +gs: T.Gots(), +vs: T.Nats(), +xs: List<&2, U32>, +cs: S.Cells, +bs: Mm.Buffers, +rd: Reads(g, r, e, w, Con{t, rest}, vs, cs, bs, xs), +f: T.Facts(gs, T.See{xs, Con{t, rest}, cs, bs, N.Prog.two(g), U32.is_eq(N.Other(r), 1), vs}, 0n, w), h: T.Dones(n, l, xs, gs)) ->
  N.Takers.now(n, l, N.Turn{g, q, s, r, e, w}, 0n, cs, bs, xs, V.With(t, gs, rest)):
  match n h:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{a, b}:
      (taker(g, q, s, r, e, w, t, rest, gs, vs, xs, cs, bs, rd, f, l, a), takers(p, 1n+l, g, q, s, r, e, w, t, rest, gs, vs, xs, cs, bs, rd, f, b))

# The state
# ---------

def nil.offers(h: S.Hand, +p: S.Point, +j: Nat) -> {S.Tasks.offers([S.Task{None{}, h, p, Nil{}}], j) == Nil{} : T.Nats()}:
  match h:
    case S.Hand.runs{+k}:
      %Equal.sym(T.Nats(), Bool.pick(T.Nats(), Nat.is_eq(k, j), Nil{}, Nil{}), Nil{}, V.pick.nil(Nat.is_eq(k, j))) : {L.On(_, Nil{}) == Nil{} : T.Nats()}
      {==}
    case S.Hand.leaves{_}:
      {==}
    case S.Hand.left{}:
      {==}
    case S.Hand.parks{}:
      {==}

# the program alone shows no offer
def alone.none(ts: T.Tasks(), +j: Nat, +k: Nat, +id: Nat, a: S.Tasks.are_one(ts), h: T.At(S.Tasks.offers(ts, j), k, id)) -> {False{} == True{} : Bool}:
  match ts a:
    case Con{S.Task{None{}, +h0, +p, Nil{}}, Nil{}} _:
      K.none.some(Nat, {False{} == True{} : Bool}, id, (%nil.offers(h0, p, j) : T.At(_, k, id); h))
    case Nil{} z:
      Empty.absurd({False{} == True{} : Bool}, z)
    case Con{S.Task{None{}, _, _, Nil{}}, Con{_, _}} z:
      Empty.absurd({False{} == True{} : Bool}, z)
    case Con{S.Task{None{}, _, _, Con{_, _}}, _} z:
      Empty.absurd({False{} == True{} : Bool}, z)
    case Con{S.Task{Some{_}, _, _, _}, _} z:
      Empty.absurd({False{} == True{} : Bool}, z)

def alone.new(gs: T.Gots(), +lo: Nat, +hi: Nat, +t: S.Task, +rest: T.Tasks(), +vs: T.Nats(), +xs: List<&2, U32>, +cs: S.Cells, +bs: Mm.Buffers, +two: Nat, +b: Bool, +a: S.Tasks.are_one(Con{t, rest}), f: T.Facts(gs, T.See{xs, Con{t, rest}, cs, bs, two, b, vs}, lo, hi)) -> S.Tasks.are_one(V.With(t, gs, rest)):
  match gs f:
    case Nil{} _:
      a
    case Con{T.Got{+l, +id, +o, +fs}, +more} Tuple{_, Tuple{Tuple{(+j, (+k, (_, (_, (+p, _))))), _}, _}}:
      K.ff(S.Tasks.are_one(V.With(t, Con{T.Got{l, id, o, fs}, more}, rest)), alone.none(Con{t, rest}, j, k, id, a, p))

def mode(+bs: Mm.Buffers, +two: Nat, +r: U32, +b: U32, +e: U32, +t: S.Task, +rest: T.Tasks(), +gs: T.Gots(), +vs: T.Nats(), +xs: List<&2, U32>, +cs: S.Cells, +c: Bool, +hi: Nat, +f: T.Facts(gs, T.See{xs, Con{t, rest}, cs, bs, two, c, vs}, 0n, hi), +w0: Nat, +m: U32, h: N.Mode.now(bs, two, b, e, Con{t, rest}, w0, m)) -> N.Mode.now(bs, two, r, e, V.With(t, gs, rest), 0n, m):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{((+a, z), (_, d))}:
      Inr{((alone.new(gs, 0n, hi, t, rest, vs, xs, cs, bs, two, c, a, f), lanes.more(t, gs, rest, 0n, z)), (Unit{}, d))}

def idle(+g: N.Prog, +t: S.Task, +rest: T.Tasks(), +gs: T.Gots(), +cs: S.Cells, +bs: Mm.Buffers, h: N.Root.idle(g, Con{t, rest}, cs, bs)) -> N.Root.idle(g, V.With(t, gs, rest), cs, bs):
  match h:
    case Inl{a}:
      Inl{lanes.more(t, gs, rest, 0n, a)}
    case Inr{a}:
      Inr{a}

# the boards of the first k lanes
def boards.less(k: Nat, +w0: Nat, +bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, +ts: T.Tasks(), +le: Gc.Le(k, w0), +a: N.Boards.now(w0, bs, two, r, e, ts)) -> N.Boards.now(k, bs, two, r, e, ts):
  match k:
    case 0n:
      Unit{}
    case 1n+(+p):
      (B.at(w0, p, bs, two, r, e, ts, a, le), boards.less(p, w0, bs, two, r, e, ts, K.le.trans(p, 1n+p, w0, K.le.right(1n, p), le), a))

def min.l(a: Nat, b: Nat) -> Gc.Le(Nat.min(a, b), a):
  match a b:
    case 0n _:
      {==}
    case 1n+(+p) 0n:
      {==}
    case 1n+p 1n+q:
      min.l(p, q)

def min.r(a: Nat, b: Nat) -> Gc.Le(Nat.min(a, b), b):
  match a b:
    case 0n +b0:
      K.le.of_zero(b0)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      min.r(p, q)

# what the lanes stand for says that each lane has one task, and so on
def once.of(+a: S.All, +bs: S.Blocks(), +s: Fl.Step, h: S.All.fine(bs, s, a)) -> S.All.fine(bs, s, a) & S.All.once(a):
  match a:
    case S.All{+ts, +ss, +ck}:
      (x, (y, (+z, u))) = h
      ((x, (y, (z, u))), z)

# the state a at the start of the dispatch: it is the one before, a0, or that one where lanes have taken offers of it (gs)
def Comes(+a0: S.All, +a: S.All, +bs: Mm.Buffers, +two: Nat, +r: U32, +w: Nat) -> Data:
  Gc.Alt({a == a0 : S.All}, Hp.Ex(S.Task, t => Hp.Ex(T.Tasks(), rest => Hp.Ex(List<&2, S.Said>, ss => Hp.Ex(Maybe<&2, Ss.Call>, ck => Hp.Ex(T.Gots(), gs => Hp.Ex(List<&2, U32>, xs => Hp.Ex(S.Cells, cs =>
    Gc.And({a0 == S.All{Con{t, rest}, ss, ck} : S.All}, Gc.And({a == S.All{V.With(t, gs, rest), ss, ck} : S.All}, Gc.And(S.All.once(S.All{V.With(t, gs, rest), ss, ck}), T.Facts(gs, T.See{xs, Con{t, rest}, cs, bs, two, U32.is_eq(N.Other(r), 1), S.Said.ids(ss)}, 0n, w))))))))))))

def Opened(+fr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +bs: Mm.Buffers, +a0: S.All) -> Type:
  Sigma<S.All, a => (S.All.fine(N.Prog.blocks(g), s, a) & N.All.real(a, N.Prog.blocks(g), s)) & Gc.And(N.Within.lanes.far(fr, N.Turn{g, q, s, r, e, w}, 0n, w0, a, bs), Comes(a0, a, bs, N.Prog.two(g), r, w))>

def sub.zero(a: Nat) -> {Nat.add(Nat.sub(a, 0n), 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      K.add.zero(1n+p)

def lines.zero(+w0: Nat, +bs: Mm.Buffers, +two: Nat, +b: U32, +e: U32, h: N.Lines(w0, 0n, bs, two, b, e)) -> N.Lines(Nat.sub(w0, 0n), 0n, bs, two, b, e):
  match w0 h:
    case 0n x:
      x
    case 1n+_ x:
      x

# the records of the new owners are notes: the facts say it
def noted.app(xs: T.Nats(), +ys: T.Nats(), +notes: List<&2, Gc.Spot>, a: N.Noted(xs, notes), b: N.Noted(ys, notes)) -> N.Noted(L.On(xs, ys), notes):
  match xs a:
    case Nil{} _:
      b
    case Con{_, +rest} Tuple{c, d}:
      (c, noted.app(rest, ys, notes, d, b))

def noted.left(xs: T.Nats(), +ys: T.Nats(), +notes: List<&2, Gc.Spot>, h: N.Noted(L.On(xs, ys), notes)) -> N.Noted(xs, notes):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{_, +rest} Tuple{c, d}:
      (c, noted.left(rest, ys, notes, d))

def noted.right(xs: T.Nats(), +ys: T.Nats(), +notes: List<&2, Gc.Spot>, h: N.Noted(L.On(xs, ys), notes)) -> N.Noted(ys, notes):
  match xs h:
    case Nil{} g:
      g
    case Con{_, +rest} Tuple{_, d}:
      noted.right(rest, ys, notes, d)

def record.noted(cs: S.Cells, +id: Nat, +o: S.Offer, +fs: S.Frames(), h: S.Record.at(cs, id, S.Offer.frame(o), fs)) -> Gc.Spots.has(N.Cells.notes(cs), id, S.Record.words()):
  match cs h:
    case S.Cells{_, _, _, _} Tuple{a, _}:
      a

def noted.news(gs: T.Gots(), +lo: Nat, +ts: T.Tasks(), +xs: List<&2, U32>, +cs: S.Cells, +bs: Mm.Buffers, +two: Nat, +b: Bool, +vs: T.Nats(), +hi: Nat, f: T.Facts(gs, T.See{xs, ts, cs, bs, two, b, vs}, lo, hi)) -> N.Noted(S.Tasks.owns(V.News(gs)), N.Cells.notes(cs)):
  match gs f:
    case Nil{} _:
      Unit{}
    case Con{T.Got{+l, +id, +o, +fs}, +more} Tuple{_, Tuple{Tuple{_, Tuple{rc, _}}, d}}:
      (record.noted(cs, id, o, fs, rc), noted.news(more, 1n+l, ts, xs, cs, bs, two, b, vs, hi, d))

def noted(+t: S.Task, +rest: T.Tasks(), +gs: T.Gots(), +ids: T.Nats(), +xs: List<&2, U32>, +cs: S.Cells, +bs: Mm.Buffers, +two: Nat, +b: Bool, +vs: T.Nats(), +hi: Nat, +f: T.Facts(gs, T.See{xs, Con{t, rest}, cs, bs, two, b, vs}, 0n, hi),
  +h: N.Noted(L.On(S.Tasks.owns(Con{t, rest}), L.On(S.Tasks.wants(Con{t, rest}), ids)), N.Cells.notes(cs))) -> N.Noted(L.On(S.Tasks.owns(V.With(t, gs, rest)), L.On(S.Tasks.wants(V.With(t, gs, rest)), ids)), N.Cells.notes(cs)):
  +a = P.Own.ids(Al.Task.own(t))
  +ns = N.Cells.notes(cs)
  +ow = {noted.left(S.Tasks.owns(Con{t, rest}), L.On(S.Tasks.wants(Con{t, rest}), ids), ns, h) : N.Noted(S.Tasks.owns(Con{t, rest}), ns)}
  +o2 = {(%P.owns.con(t, rest) : N.Noted(_, ns); ow) : N.Noted(L.On(a, S.Tasks.owns(rest)), ns)}
  %Equal.sym(T.Nats(), S.Tasks.wants(V.With(t, gs, rest)), S.Tasks.wants(Con{t, rest}), V.wants.with(t, gs, rest)) : N.Noted(L.On(S.Tasks.owns(V.With(t, gs, rest)), L.On(_, ids)), ns)
  noted.app(S.Tasks.owns(V.With(t, gs, rest)), L.On(S.Tasks.wants(Con{t, rest}), ids), ns,
    (%Equal.sym(T.Nats(), S.Tasks.owns(V.With(t, gs, rest)), L.On(a, S.Tasks.owns(V.And(V.News(gs), rest))), P.owns.con(t, V.And(V.News(gs), rest))) : N.Noted(_, ns);
      %Equal.sym(T.Nats(), S.Tasks.owns(V.And(V.News(gs), rest)), L.On(S.Tasks.owns(V.News(gs)), S.Tasks.owns(rest)), P.owns.app(V.News(gs), rest)) : N.Noted(L.On(a, _), ns);
      noted.app(a, L.On(S.Tasks.owns(V.News(gs)), S.Tasks.owns(rest)), ns, noted.left(a, S.Tasks.owns(rest), ns, o2), noted.app(S.Tasks.owns(V.News(gs)), S.Tasks.owns(rest), ns, noted.news(gs, 0n, Con{t, rest}, xs, cs, bs, two, b, vs, hi, f), noted.right(a, S.Tasks.owns(rest), ns, o2)))),
    noted.right(S.Tasks.owns(Con{t, rest}), L.On(S.Tasks.wants(Con{t, rest}), ids), ns, h))

def echo.first(w0: Nat, +bs: Mm.Buffers, +two: Nat, +r: U32, o: Gc.Le(1n, w0), +h2: Two(r), h: N.Echo.first(w0, bs, two, N.Other(r))) -> N.Echo.first(0n, bs, two, r):
  match w0 o h:
    case 0n z _:
      K.ff(N.Echo.first(0n, bs, two, r), z)
    case 1n+_ _ Inl{a}:
      Inl{a}
    case 1n+_ _ Inr{(+id, a)}:
      Inr{(id, (%back(r, h2) : S.Link.is(bs, two, G.At.echo(), U32.add(S.Bytes(id), U32.shln(U32.add(2, _), 2n))); a))}

# what the first lane said of the pieces
def pieces(+bs: Mm.Buffers, +two: Nat, +b: U32, +m: U32, +p: U32, +k: U32, +c: U32, +cs: S.Cells, +w: S.Link.is(bs, two, U32.add(G.At.pieces(), b), N.Pieces.word(m, p, k, c)), h: N.Pieces.are(bs, two, m, p, k, c, cs), +rn: N.Root.now(bs, two)) -> N.Read.pieces(bs, two, b, p, k, c, cs):
  match h:
    case Inl{(+e, (_, (_, (+l, (le, k63)))))}:
      +n = Nat.mul(U32.to_nat(k), N.Piece.pages(c))
      Inl{((%e : S.Link.is(bs, two, U32.add(G.At.pieces(), b), N.Pieces.word(_, p, k, c)); w), (K.le.trans(U32.to_nat(p), Nat.add(8n, Nat.add(n, U32.to_nat(p))), U32.to_nat(65535), K.le.right(Nat.add(8n, n), U32.to_nat(p)), le), (k63, Rd.class.same(bs, two, c, l, rn))))}
    case Inr{(+ne, (_, al))}:
      Inr{((%ne : S.Link.is(bs, two, U32.add(G.At.pieces(), b), Bool.pick(U32, _, U32.or(p, U32.or(U32.shln(k, 16n), U32.shln(c, 24n))), 0)); w), al)}

def works.end(+fr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +o: Gc.Le(1n, w0), +h2: Two(r), +t: S.Task, +rest: T.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +gs: T.Gots(), +xs: List<&2, U32>, +bs: Mm.Buffers, +cs: S.Cells, +m: U32, +p: U32, +k: U32, +c: U32, +rd: Reads(g, r, e, w, Con{t, rest}, S.Said.ids(ss), cs, bs, xs), +len: {List.length(&2, U32, xs) == Nat.min(w, w0) : Nat},
  +f: T.Facts(gs, T.See{xs, Con{t, rest}, cs, bs, N.Prog.two(g), U32.is_eq(N.Other(r), 1), S.Said.ids(ss)}, 0n, w), dn: T.Dones(Nat.sub(w, 0n), 0n, xs, gs), +once: S.All.once(S.All{V.With(t, gs, rest), ss, ck}),
  h: Gc.And(N.Body.far(fr, N.Turn{g, q, s, N.Other(r), e, w0}, w0, S.All{Con{t, rest}, ss, ck}, cs, bs, m, p, k, c), Gc.And(N.Firsts(bs, N.Prog.two(g), N.Other(r), e, w0, m, p, k, c), Gc.And(N.Banks.now(bs, N.Prog.two(g), N.Other(r), w0, w0), N.Away.now(bs, N.Prog.two(g), w0, N.Cells.lanes(cs)))))) -> N.Mid.on.far(fr, N.Turn{g, q, s, r, e, w}, 0n, w0, S.All{V.With(t, gs, rest), ss, ck}, bs):
  match h:
    case ((((cf, (co, _)), (ts, (sd, (((quiet, nt), (op, (fl, fh))), (ec, ls))))), (((boards, ln), hp), ((md, dm), (chk, (((ew, +rn), (id, ef)), (+mw, +pl)))))), ((ep, (wi, +pw)), (bk, aw))):
      +two = back(r, h2)
      +vs = S.Said.ids(ss)
      +b = U32.is_eq(N.Other(r), 1)
      (cs, (m, (p, (k, (c,
        (((((cf, (co, once)), (tasks.new(fr, t, rest, gs, g, q, s, r, e, w, vs, xs, cs, bs, rd, f, tasks(fr, Con{t, rest}, g, q, s, r, e, w, w0, two, vs, cs, bs, ts)), (saids(ss, g, q, s, r, e, w, w0, two, cs, bs, sd),
            ((((%Equal.sym(T.Nats(), S.Tasks.wants(V.With(t, gs, rest)), S.Tasks.wants(Con{t, rest}), V.wants.with(t, gs, rest)) : N.Records.quiet(_, vs, bs); quiet), noted(t, rest, gs, S.Said.ids(ss), xs, cs, bs, N.Prog.two(g), b, vs, w, f, nt)),
              (%Equal.sym(T.Nats(), N.Tasks.open(V.With(t, gs, rest)), N.Tasks.open(Con{t, rest}), V.open.with(t, gs, rest)) : Gc.And(N.Opens.now(_, N.Turn{g, q, s, r, e, w}, 0n, L.On(S.Tasks.owns(V.With(t, gs, rest)), vs), bs), Gc.And(N.Flags.now(L.On(S.Tasks.owns(V.With(t, gs, rest)), _), N.Tasks.lefts(V.With(t, gs, rest)), bs), N.Fresh.now(L.On(S.Tasks.owns(V.With(t, gs, rest)), _), N.Turn{g, q, s, r, e, w}, 0n, S.Tasks.owns(V.With(t, gs, rest)), bs))); (opens(N.Tasks.open(Con{t, rest}), g, q, s, r, e, w, w0, t, rest, gs, vs, xs, cs, bs, rd, f, op), (flags(t, rest, gs, xs, cs, bs, N.Prog.two(g), b, vs, w, f, fl), fresh(t, rest, gs, xs, cs, bs, N.Prog.two(g), b, vs, w, f, g, q, s, r, e, w, w0, S.Tasks.owns(V.With(t, gs, rest)), fh))))),
              (echo(g, q, s, r, e, w, w0, t, rest, gs, vs, xs, cs, bs, N.Prog.two(g), b, w, f, bs, N.Cells.notes(cs), ec), lanes(Nat.sub(N.Lanes.most(), 1n), g, q, s, r, e, w, w0, t, rest, gs, vs, xs, cs, bs, N.Prog.two(g), b, w, f, p, k, c, ls)))))),
            (((Unit{}, Unit{}), Unit{}), ((mode(bs, N.Prog.two(g), r, N.Other(r), e, t, rest, gs, vs, xs, cs, b, w, f, w0, m, md), dm), (chk, (((ew, rn), (idle(g, t, rest, gs, cs, bs, id), echo.first(w0, bs, N.Prog.two(g), r, o, h2, ef))), (mw, pl)))))),
          (((lines.zero(w0, bs, N.Prog.two(g), N.Other(r), e, ln), ((m, (p, (k, (c, (ep, (wi, pw)))))), (Con{t, rest}, (boards, offers(Nat.sub(w, 0n), 0n, t, gs, rest))))), ((xs, (K.p2.fst(N.Shows(xs, bs, N.Prog.two(g), N.Other(r), e), Rest(g, r, e, w, Con{t, rest}, S.Said.ids(ss), cs, bs, xs), rd), (len, takers(Nat.sub(w, 0n), 0n, g, q, s, r, e, w, t, rest, gs, vs, xs, cs, bs, rd, f, dn)))), ((hp, aw), pieces(bs, N.Prog.two(g), N.Other(r), m, p, k, c, cs, pw, K.p2.fst(N.Pieces.are(bs, N.Prog.two(g), m, p, k, c, cs), S.Yes(U32.is_lt(e, N.Epoch.top(m, ck))), pl), rn)))),
            (Inl{{==}}, banks.now(bs, N.Prog.two(g), r, w, w0, o, h2, bk))))))))))

# from the list of the boards on
def works.dealt(+fr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +o: Gc.Le(1n, w0), +h2: Two(r), +t: S.Task, +rest: T.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +gs: T.Gots(), +xs: List<&2, U32>, +bs: Mm.Buffers, +cs: S.Cells, +m: U32, +p: U32, +k: U32, +c: U32, +rd: Reads(g, r, e, w, Con{t, rest}, S.Said.ids(ss), cs, bs, xs), +len: {List.length(&2, U32, xs) == Nat.min(w, w0) : Nat},
  +f: T.Facts(gs, T.See{xs, Con{t, rest}, cs, bs, N.Prog.two(g), U32.is_eq(N.Other(r), 1), S.Said.ids(ss)}, 0n, w), dn: T.Dones(Nat.sub(w, 0n), 0n, xs, gs),
  h: Gc.And(N.Body.far(fr, N.Turn{g, q, s, N.Other(r), e, w0}, w0, S.All{Con{t, rest}, ss, ck}, cs, bs, m, p, k, c), Gc.And(N.Firsts(bs, N.Prog.two(g), N.Other(r), e, w0, m, p, k, c), Gc.And(N.Banks.now(bs, N.Prog.two(g), N.Other(r), w0, w0), N.Away.now(bs, N.Prog.two(g), w0, N.Cells.lanes(cs))))),
  a: (S.All.fine(N.Prog.blocks(g), s, S.All{V.With(t, gs, rest), ss, ck}) & S.All.once(S.All{V.With(t, gs, rest), ss, ck})) & N.All.real(S.All{V.With(t, gs, rest), ss, ck}, N.Prog.blocks(g), s)) -> Opened(fr, g, q, s, r, e, w, w0, bs, S.All{Con{t, rest}, ss, ck}):
  ((x, +once), y) = a
  (S.All{V.With(t, gs, rest), ss, ck}, ((x, y), ((Inl{works.end(fr, g, q, s, r, e, w, w0, o, h2, t, rest, ss, ck, gs, xs, bs, cs, m, p, k, c, rd, len, f, dn, once, h)}, Inl{{==}}), Inr{(t, (rest, (ss, (ck, (gs, (xs, (cs, ({==}, ({==}, (once, f))))))))))})))

def once.means(+a: S.All, +bs: S.Blocks(), +s: Fl.Step, h: S.All.fine(bs, s, a) & N.All.real(a, bs, s)) -> (S.All.fine(bs, s, a) & S.All.once(a)) & N.All.real(a, bs, s):
  (x, y) = h
  (once.of(a, bs, s, x), y)

def works.gots(+fr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +o: Gc.Le(1n, w0), +h2: Two(r), +t: S.Task, +rest: T.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +xs: List<&2, U32>, +bs: Mm.Buffers, +cs: S.Cells, +m: U32, +p: U32, +k: U32, +c: U32, +rd: Reads(g, r, e, w, Con{t, rest}, S.Said.ids(ss), cs, bs, xs), +len: {List.length(&2, U32, xs) == Nat.min(w, w0) : Nat}, +once: L.Once(S.Tasks.wants(Con{t, rest})),
  d: T.Dealt(Nat.sub(w, 0n), 0n, T.See{xs, Con{t, rest}, cs, bs, N.Prog.two(g), U32.is_eq(N.Other(r), 1), S.Said.ids(ss)}, xs, w),
  h: Gc.And(N.Body.far(fr, N.Turn{g, q, s, N.Other(r), e, w0}, w0, S.All{Con{t, rest}, ss, ck}, cs, bs, m, p, k, c), Gc.And(N.Firsts(bs, N.Prog.two(g), N.Other(r), e, w0, m, p, k, c), Gc.And(N.Banks.now(bs, N.Prog.two(g), N.Other(r), w0, w0), N.Away.now(bs, N.Prog.two(g), w0, N.Cells.lanes(cs))))),
  a: V.Means(Con{t, rest}, ss, ck, N.Prog.blocks(g), s)) -> Opened(fr, g, q, s, r, e, w, w0, bs, S.All{Con{t, rest}, ss, ck}):
  match d:
    case (+gs, (+f, dn)):
      works.dealt(fr, g, q, s, r, e, w, w0, o, h2, t, rest, ss, ck, gs, xs, bs, cs, m, p, k, c, rd, len, f, dn, h,
        once.means(S.All{V.With(t, gs, rest), ss, ck}, N.Prog.blocks(g), s, V.all(gs, xs, cs, bs, N.Prog.two(g), U32.is_eq(N.Other(r), 1), N.Prog.blocks(g), s, t, rest, ss, ck, 0n, w, once, f, a)))

def wide.many(+bs: Mm.Buffers, +two: Nat, +b: U32, +w0: Nat, +w: Nat, +xs: List<&2, U32>, +le: Gc.Le(w0, N.Lanes.most()), +len: {List.length(&2, U32, xs) == Nat.min(w, w0) : Nat}, h: S.Link.is(bs, two, U32.add(G.At.width(), b), Gr.U(w0))) -> Rd.Wide(xs, bs, two, b):
  Inr{(Gr.U(w0), (h, (%Equal.sym(Nat, U32.to_nat(Gr.U(w0)), w0, Mn.small.to(w0, K.le.trans(w0, 64n, U32.to_nat(65535), le, {==}))) : Gc.Le(List.length(&2, U32, xs), _); %Equal.sym(Nat, List.length(&2, U32, xs), Nat.min(w, w0), len) : Gc.Le(_, w0); min.r(w, w0))))}

def wide.of(+bs: Mm.Buffers, +two: Nat, +b: U32, +e: U32, +m: U32, +ts: T.Tasks(), +w0: Nat, +w: Nat, +xs: List<&2, U32>, +sm: Sw.Small(two), +hb: S.Yes(U32.is_lt(b, 2)), +le: Gc.Le(w0, N.Lanes.most()), +len: {List.length(&2, U32, xs) == Nat.min(w, w0) : Nat}, sh: N.Shows(xs, bs, two, b, e),
  md: N.Mode.now(bs, two, b, e, ts, w0, m), wi: Gc.Alt(Gc.And({U32.is_eq(m, G.Mode.many()) == False{} : Bool}, Hp.Ex(U32, x => Gc.And(S.Link.is(bs, two, U32.add(G.At.width(), b), x), Gc.Le(U32.to_nat(x), w0)))), S.Link.is(bs, two, U32.add(G.At.width(), b), Gr.U(w0)))) -> Rd.Wide(xs, bs, two, b):
  match md wi:
    case _ Inr{z}:
      wide.many(bs, two, b, w0, w, xs, le, len, z)
    case Inl{eq} Inl{Tuple{ne, _}}:
      K.ft(Rd.Wide(xs, bs, two, b), (%eq : {U32.is_eq(_, G.Mode.many()) == False{} : Bool}; ne))
    case Inr{Tuple{_, Tuple{q, _}}} Inl{_}:
      Inl{Rd.shut(xs, 0n, w0, bs, two, U32.is_eq(b, 1), e, sm, sh, (%Equal.sym(U32, Me.Bit(U32.is_eq(b, 1)), b, Br.bit.of(b, hb)) : N.Boards.quiet(w0, bs, two, _, e); q),
        (%Equal.sym(Nat, Nat.add(List.length(&2, U32, xs), 0n), List.length(&2, U32, xs), K.add.zero(List.length(&2, U32, xs))) : Gc.Le(_, w0); %Equal.sym(Nat, List.length(&2, U32, xs), Nat.min(w, w0), len) : Gc.Le(_, w0); min.r(w, w0)))}

def rest.of(+fr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +t: S.Task, +rest: T.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +xs: List<&2, U32>, +bs: Mm.Buffers, +cs: S.Cells, +m: U32, +p: U32, +k: U32, +c: U32, +sm: Sw.Small(N.Prog.two(g)), +le: Gc.Le(w0, N.Lanes.most()), +len: {List.length(&2, U32, xs) == Nat.min(w, w0) : Nat},
  sh: N.Shows(xs, bs, N.Prog.two(g), N.Other(r), e), h: Gc.And(N.Body.far(fr, N.Turn{g, q, s, N.Other(r), e, w0}, w0, S.All{Con{t, rest}, ss, ck}, cs, bs, m, p, k, c), Gc.And(N.Firsts(bs, N.Prog.two(g), N.Other(r), e, w0, m, p, k, c), Gc.And(N.Banks.now(bs, N.Prog.two(g), N.Other(r), w0, w0), N.Away.now(bs, N.Prog.two(g), w0, N.Cells.lanes(cs)))))) ->
  Gc.And(Rd.Wide(xs, bs, N.Prog.two(g), N.Other(r)), Rd.Rooms(g, N.Other(r), e, Con{t, rest}, S.Said.ids(ss), cs, bs, xs)):
  match h:
    case ((((_, _), (_, (_, (_, (_, ls))))), (((_, ln), hp), ((md, _), (_, (((_, rn), (id, _)), (_, (pl, _))))))), ((_, (wi, pw)), ((+lt, _), _))):
      (wide.of(bs, N.Prog.two(g), N.Other(r), e, m, Con{t, rest}, w0, w, xs, sm, lt, le, len, sh, md, wi),
        (N.Turn{g, q, s, N.Other(r), e, w0}, (w0, (p, (k, (c, ((sm, ((%Equal.sym(Nat, List.length(&2, U32, xs), Nat.min(w, w0), len) : Gc.Le(_, w0); min.r(w, w0)), le)), (ln, (ls, (id, (lt, (hp, (m, (pw, (pl, rn)))))))))))))))

def works.list(+fr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +o: Gc.Le(1n, w0), +h2: Two(r), +t: S.Task, +rest: T.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +bs: Mm.Buffers, +cs: S.Cells, +m: U32, +p: U32, +k: U32, +c: U32, +sm: Sw.Small(N.Prog.two(g)), +wm: Gc.Le(w0, N.Lanes.most()), +once: L.Once(S.Tasks.wants(Con{t, rest})),
  +op: N.Opens.now(N.Tasks.open(Con{t, rest}), N.Turn{g, q, s, N.Other(r), e, w0}, w0, L.On(S.Tasks.owns(Con{t, rest}), S.Said.ids(ss)), bs), +ts: N.Tasks.now.far(fr, Con{t, rest}, N.Turn{g, q, s, N.Other(r), e, w0}, w0, S.Said.ids(ss), cs, bs),
  l: Hp.Ex(List<&2, U32>, xs => Gc.And({List.length(&2, U32, xs) == Nat.min(w, w0) : Nat}, Gc.And(N.Shows(xs, bs, N.Prog.two(g), N.Other(r), e), B.All.seen(xs, 0n, e, Con{t, rest}, bs, N.Prog.two(g), U32.is_eq(N.Other(r), 1))))),
  +h: Gc.And(N.Body.far(fr, N.Turn{g, q, s, N.Other(r), e, w0}, w0, S.All{Con{t, rest}, ss, ck}, cs, bs, m, p, k, c), Gc.And(N.Firsts(bs, N.Prog.two(g), N.Other(r), e, w0, m, p, k, c), Gc.And(N.Banks.now(bs, N.Prog.two(g), N.Other(r), w0, w0), N.Away.now(bs, N.Prog.two(g), w0, N.Cells.lanes(cs))))),
  a: V.Means(Con{t, rest}, ss, ck, N.Prog.blocks(g), s)) -> Opened(fr, g, q, s, r, e, w, w0, bs, S.All{Con{t, rest}, ss, ck}):
  match l:
    case (+xs, (+len, (+shows, +seen))):
      works.gots(fr, g, q, s, r, e, w, w0, o, h2, t, rest, ss, ck, xs, bs, cs, m, p, k, c, (shows, ((%Equal.sym(Nat, List.length(&2, U32, xs), Nat.min(w, w0), len) : Gc.Le(_, w); min.l(w, w0)), (fews(xs, 0n, e, Con{t, rest}, bs, N.Prog.two(g), U32.is_eq(N.Other(r), 1), seen), rest.of(fr, g, q, s, r, e, w, w0, t, rest, ss, ck, xs, bs, cs, m, p, k, c, sm, wm, len, shows, h)))), len, once,
        T.deal(fr, Nat.sub(w, 0n), xs, Con{t, rest}, cs, bs, N.Prog.two(g), U32.is_eq(N.Other(r), 1), S.Said.ids(ss), g, q, s, N.Other(r), e, w0, 0n, w, sub.zero(w), (seen, (op, (ts, once)))), h, a)

def works(+fr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +o: Gc.Le(1n, w0), +sm: Sw.Small(N.Prog.two(g)), +wm: Gc.Le(w0, N.Lanes.most()), +t: S.Task, +rest: T.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +bs: Mm.Buffers, +cs: S.Cells, +m: U32, +p: U32, +k: U32, +c: U32,
  +h: Gc.And(N.Body.far(fr, N.Turn{g, q, s, N.Other(r), e, w0}, w0, S.All{Con{t, rest}, ss, ck}, cs, bs, m, p, k, c), Gc.And(N.Firsts(bs, N.Prog.two(g), N.Other(r), e, w0, m, p, k, c), Gc.And(N.Banks.now(bs, N.Prog.two(g), N.Other(r), w0, w0), N.Away.now(bs, N.Prog.two(g), w0, N.Cells.lanes(cs))))),
  a: V.Means(Con{t, rest}, ss, ck, N.Prog.blocks(g), s)) -> Opened(fr, g, q, s, r, e, w, w0, bs, S.All{Con{t, rest}, ss, ck}):
  match h:
    case ((((_, (_, (_, (_, (_, (_, +once)))))), (+ts, (_, ((_, (+op, _)), _)))), (((+boards, _), _), _)), (_, ((+lt, _), _))):
      works.list(fr, g, q, s, r, e, w, w0, o, two.of(r, lt), t, rest, ss, ck, bs, cs, m, p, k, c, sm, wm, once, op, ts,
        B.boards()(bs, N.Prog.two(g), N.Other(r), e, Con{t, rest}, Nat.min(w, w0), sm, lt, boards.less(Nat.min(w, w0), w0, bs, N.Prog.two(g), N.Other(r), e, Con{t, rest}, min.r(w, w0), boards)), h, a)

# A STOP
# ------

def echo.stop(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +notes: List<&2, Gc.Spot>, h: N.Echo.now(N.Turn{g, q, s, N.Other(r), e, w0}, w0, N.Prog.two(g), v, bs, notes, Nil{}, Nil{})) -> N.Echo.now(N.Turn{g, q, s, r, e, w}, 0n, N.Prog.two(g), v, bs, notes, Nil{}, Nil{}):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{(+id, (+i, (+x, (a, (c, (d, (n, (z, Inl{(ne, _)}))))))))}:
      Inr{(id, (i, (x, (a, (c, (d, (n, (z, Inl{(ne, Inl{{==}})}))))))))}
    case Inr{(+id, (+i, (+x, (a, (c, (d, (n, (z, Inr{b}))))))))}:
      Inr{(id, (i, (x, (a, (c, (d, (n, (z, Inr{b}))))))))}

def lanes.stop(k: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32, h: N.Lanes.now(k, N.Turn{g, q, s, N.Other(r), e, w0}, g, e, w0, Nil{}, Nil{}, cs, bs, p, n, c)) -> N.Lanes.now(k, N.Turn{g, q, s, r, e, w}, g, e, 0n, Nil{}, Nil{}, cs, bs, p, n, c):
  match k h:
    case 0n _:
      Unit{}
    case 1n++l Tuple{Tuple{+v, Tuple{a, Inl{x}}}, more}:
      ((v, (a, Inl{x})), lanes.stop(l, g, q, s, r, e, w, w0, cs, bs, p, n, c, more))
    case 1n++l Tuple{Tuple{+v, Tuple{a, Inr{Tuple{x, Tuple{fu, Tuple{ec, Tuple{Inl{z}, d}}}}}}}, more}:
      ((v, (a, Inr{(x, (fu, (echo.stop(g, q, s, r, e, w, w0, bs, v, N.Cells.notes(cs), ec), (Inl{z}, d))))})), lanes.stop(l, g, q, s, r, e, w, w0, cs, bs, p, n, c, more))
    case 1n++l Tuple{Tuple{+v, Tuple{a, Inr{Tuple{x, Tuple{fu, Tuple{ec, Tuple{Inr{z}, d}}}}}}}, more}:
      ((v, (a, Inr{(x, (fu, (echo.stop(g, q, s, r, e, w, w0, bs, v, N.Cells.notes(cs), ec), (Inr{z}, d))))})), lanes.stop(l, g, q, s, r, e, w, w0, cs, bs, p, n, c, more))

def stops(+fr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +o: Gc.Le(1n, w0), +a: S.All, +bs: Mm.Buffers, h: N.Stops.now.far(fr, N.Turn{g, q, s, N.Other(r), e, w0}, a, bs)) -> N.Mid.stop.far(fr, N.Turn{g, q, s, r, e, w}, 0n, w0, a, bs):
  match h:
    case ((root, (ls, (quiet, rest))), (firsts, (+lt, bk))):
      ((root, (lanes.stop(Nat.sub(N.Lanes.most(), 1n), g, q, s, r, e, w, w0, S.Cells{Nil{}, Nil{}, Nil{}, Nil{}}, bs, 0, 0, 0, ls), (Unit{}, rest))), ((firsts, quiet), (Inl{{==}}, banks.now(bs, N.Prog.two(g), r, w, w0, o, two.of(r, lt), (lt, bk)))))

# The law
# -------

def small.of(d: M.Disp, +two: Nat, +w: Nat, +bs: Mm.Buffers, h: M.Fits(d, two, w, bs)) -> Sw.Small(two):
  match d h:
    case M.Disp{_, +size, _} Tuple{_, (_, (_, (+le, _)))}:
      Sw.small(two, size, le)

def opens.works(+fr: Maybe<&2, N.Far>, a: S.All, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +o: Gc.Le(1n, w0), +sm: Sw.Small(N.Prog.two(g)), +wm: Gc.Le(w0, N.Lanes.most()), +bs: Mm.Buffers, m: S.All.fine(N.Prog.blocks(g), s, a) & N.All.real(a, N.Prog.blocks(g), s), h: N.Works.now.far(fr, N.Turn{g, q, s, N.Other(r), e, w0}, a, bs)) -> Opened(fr, g, q, s, r, e, w, w0, bs, a):
  match a h:
    case S.All{Nil{}, _, _} Tuple{_, (_, (_, (_, (_, ((((_, (_, (z, _))), _), _), _)))))}:
      Empty.absurd(Opened(fr, g, q, s, r, e, w, w0, bs, a), z)
    case S.All{Con{+t, +rest}, +ss, +ck} Tuple{+cs, (+u, (+p, (+k, (+c, +b))))}:
      works(fr, g, q, s, r, e, w, w0, o, sm, wm, t, rest, ss, ck, bs, cs, u, p, k, c, b, m)

def opens.all(+fr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +o: Gc.Le(1n, w0), +sm: Sw.Small(N.Prog.two(g)), +wm: Gc.Le(w0, N.Lanes.most()), +a: S.All, +bs: Mm.Buffers, m: S.All.fine(N.Prog.blocks(g), s, a) & N.All.real(a, N.Prog.blocks(g), s), h: N.Between.lanes.far(fr, N.Turn{g, q, s, N.Other(r), e, w0}, a, bs)) -> Opened(fr, g, q, s, r, e, w, w0, bs, a):
  match h:
    case Inl{x}:
      opens.works(fr, a, g, q, s, r, e, w, w0, o, sm, wm, bs, m, x)
    case Inr{x}:
      (a, (m, ((Inr{Inr{stops(fr, g, q, s, r, e, w, w0, o, a, bs, x)}}, Inl{{==}}), Inl{{==}})))

def Turn.bank(t: N.Turn) -> U32:
  match t:
    case N.Turn{_, _, _, r, _, _}:
      r

# N.Mid.far, and where its state comes from
def Begun(+fr: Maybe<&2, N.Far>, +t: N.Turn, +w0: Nat, +bs: Mm.Buffers, +a0: S.All) -> Type:
  Sigma<S.All, a => N.Means(t, a) & Gc.And(N.Within.far(fr, t, 0n, w0, a, bs), Comes(a0, a, bs, M.Turn.two(t), Turn.bank(t), M.Turn.w(t)))>

# no lane changed the program yet
def opened(+fr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +bs: Mm.Buffers, +a0: S.All, h: Opened(fr, g, q, s, r, e, w, w0, bs, a0), l: Gc.And(Gc.Le(w0, N.Lanes.most()), N.Loaded(N.Turn{g, q, s, r, e, w}, bs))) -> Begun(fr, N.Turn{g, q, s, r, e, w}, w0, bs, a0):
  match h:
    case (a, (m, (x, c))):
      (a, (m, ((x, l), c)))

def loaded(g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +bs: Mm.Buffers, +le: Gc.Le(w, N.Lanes.most()), l: N.Loaded(N.Turn{g, q, s, N.Other(r), e, w0}, bs)) -> Gc.And(Gc.Le(w0, N.Lanes.most()), N.Loaded(N.Turn{g, q, s, r, e, w}, bs)):
  match g l:
    case N.Prog{_, _, _, _, _, _} Tuple{a, b}:
      (a, (le, b))

def wide(d: M.Disp, +two: Nat, +w: Nat, +bs: Mm.Buffers, f: M.Fits(d, two, w, bs)) -> Gc.Le(w, N.Lanes.most()):
  match d f:
    case M.Disp{+n, _, _} Tuple{e, _}:
      %Equal.sym(Nat, w, M.Wide(n), e) : Gc.Le(_, N.Lanes.most())
      min.l(N.Lanes.most(), Nat.pow(2n, U32.log2(Gr.U(n))))

def opens.from(+fr: Maybe<&2, N.Far>, t: N.Turn, +d: M.Disp, +w0: Nat, +a: S.All, +bs: Mm.Buffers, +o: Gc.Le(1n, w0), +f: M.Fits(d, M.Turn.two(t), M.Turn.w(t), bs), m: N.Means(t, a), h: N.Between.far(fr, M.Turn.last(t, w0), a, bs)) -> Begun(fr, t, w0, bs, a):
  match t h:
    case N.Turn{+g, +q, +s, +r, +e, +w} Tuple{x, Tuple{+l, _}}:
      opened(fr, g, q, s, r, e, w, w0, bs, a, opens.all(fr, g, q, s, r, e, w, w0, o, small.of(d, N.Prog.two(g), w, bs, f), K.p2.fst(Gc.Le(w0, N.Lanes.most()), N.Loaded(N.Turn{g, q, s, r, e, w}, bs), loaded(g, q, s, r, e, w, w0, bs, wide(d, N.Prog.two(g), w, bs, f), l)), a, bs, m, x), loaded(g, q, s, r, e, w, w0, bs, wide(d, N.Prog.two(g), w, bs, f), l))

def begun.mid(+fr: Maybe<&2, N.Far>, +t: N.Turn, +w0: Nat, +bs: Mm.Buffers, +a0: S.All, h: Begun(fr, t, w0, bs, a0)) -> N.Mid.far(fr, t, 0n, w0, bs):
  match h:
    case (a, (m, (x, _))):
      (a, (m, x))

def opens.turn(+fr: Maybe<&2, N.Far>, +t: N.Turn, +d: M.Disp, +w0: Nat, +a: S.All, +bs: Mm.Buffers, +o: Gc.Le(1n, w0), +f: M.Fits(d, M.Turn.two(t), M.Turn.w(t), bs), m: N.Means(t, a), h: N.Between.far(fr, M.Turn.last(t, w0), a, bs)) -> N.Mid.far(fr, t, 0n, w0, bs):
  begun.mid(fr, t, w0, bs, a, opens.from(fr, t, d, w0, a, bs, o, f, m, h))

# LAW: Open.law of lanes_main.bend
def open() -> M.Open.law():
  +t => +d => +w0 => +a => +bs => +o => f => _ => m => h => opens.turn(None{}, t, d, w0, a, bs, o, f, m, h)

# the same, with the turns that the first lane has left in its call
def open.far(+fr: Maybe<&2, N.Far>, +t: N.Turn, +d: M.Disp, +w0: Nat, +a: S.All, +bs: Mm.Buffers, +o: Gc.Le(1n, w0), +f: M.Fits(d, M.Turn.two(t), M.Turn.w(t), bs), m: N.Means(t, a), h: N.Between.far(fr, M.Turn.last(t, w0), a, bs)) -> N.Mid.far(fr, t, 0n, w0, bs):
  opens.turn(fr, t, d, w0, a, bs, o, f, m, h)
