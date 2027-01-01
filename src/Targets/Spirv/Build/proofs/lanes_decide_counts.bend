import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Qn
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ./lanes_taken.bend as T
import ./lanes_calm.bend as Cm
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_give.bend as Gv
import ./lanes_lists.bend as Ls
import ./lanes_counted.bend as C
import ./lanes_counted_proof.bend as Cp
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rest_others.bend as Ot
import ./lanes_lane.bend as L

# A lane decides: what is not of the lane, before its pass writes a word
# =======================================================================
#
# From the state after the first l lanes (N.Mid.on) to the state in which the lane l has its turn, without what the lane itself has (Body.but and Reads of ./lanes_rest_all.bend). The offers that others take from the lane are given now.
# All ways of a lane that decides begin so: then Buts.law of ./lanes_rest_all.bend goes on over the words that the pass writes, and Fill.law puts in what the lane has at the end.

# The tasks of the others
# -----------------------

def kept.if(b: Bool, +ix: Maybe<&2, N.Far>, +t: N.Turn, +o: Nat, +l: Nat, +n: Nat, +said: Re.Nats(), +cs: S.Cells, +bs: Mm.Buffers, +own: Maybe<&2, S.Own>, +i: Nat, +p: S.Point, +es: T.Entries(), +rest: T.Tasks(), +more: Re.Tasks(), +e: {Nat.is_eq(l, i) == b : Bool},
  h: N.Tasks.now.far(ix, Bool.pick(T.Tasks(), Bool.or(b, False{}), C.Less(l, rest), Con{S.Task{own, S.Hand.runs{i}, p, es}, C.Less(l, rest)}), t, o, said, cs, bs), ih: N.Tasks.now.far(ix, C.Less(l, rest), t, o, said, cs, bs) -> N.Tasks.now.far(ix, more, t, o, said, cs, bs)) ->
    N.Tasks.now.far(ix, Bool.pick(Re.Tasks(), Bool.not(Bool.or(b, False{})), Con{S.Task{own, S.Hand.runs{i}, p, Gv.Give.if(Nat.is_eq(i, l), n, es)}, more}, more), t, o, said, cs, bs):
  match b h:
    case True{} h:
      ih(h)
    case False{} Tuple{a, r}:
      %Equal.sym(Bool, Nat.is_eq(i, l), False{}, Equal.trans(Bool, Nat.is_eq(i, l), Nat.is_eq(l, i), False{}, Qn.neq.sym(i, l), e)) : N.Tasks.now.far(ix, Con{S.Task{own, S.Hand.runs{i}, p, Gv.Give.if(_, n, es)}, more}, t, o, said, cs, bs)
      (a, ih(r))

def leaves.if(b: Bool, +ix: Maybe<&2, N.Far>, +t: N.Turn, +o: Nat, +l: Nat, +said: Re.Nats(), +cs: S.Cells, +bs: Mm.Buffers, +u: S.Task, +rest: T.Tasks(), +more: Re.Tasks(),
  h: N.Tasks.now.far(ix, Bool.pick(T.Tasks(), b, C.Less(l, rest), Con{u, C.Less(l, rest)}), t, o, said, cs, bs), ih: N.Tasks.now.far(ix, C.Less(l, rest), t, o, said, cs, bs) -> N.Tasks.now.far(ix, more, t, o, said, cs, bs)) -> N.Tasks.now.far(ix, Bool.pick(Re.Tasks(), Bool.not(b), Con{u, more}, more), t, o, said, cs, bs):
  match b h:
    case True{} h:
      ih(h)
    case False{} Tuple{a, r}:
      (a, ih(r))

def parks.if(b: Bool, +ix: Maybe<&2, N.Far>, +t: N.Turn, +o: Nat, +said: Re.Nats(), +cs: S.Cells, +bs: Mm.Buffers, +u: S.Task, +more: Re.Tasks(), a: N.Task.now.far(ix, t, o, said, cs, bs, u), r: N.Tasks.now.far(ix, more, t, o, said, cs, bs)) -> N.Tasks.now.far(ix, Bool.pick(Re.Tasks(), b, Con{u, more}, more), t, o, said, cs, bs):
  match b:
    case True{}:
      (a, r)
    case False{}:
      r

# LEMMA
def tasks(ts: T.Tasks(), +ix: Maybe<&2, N.Far>, +t: N.Turn, +o: Nat, +l: Nat, +n: Nat, +said: Re.Nats(), +cs: S.Cells, +bs: Mm.Buffers, h: N.Tasks.now.far(ix, C.Less(l, ts), t, o, said, cs, bs)) -> N.Tasks.now.far(ix, Re.Tasks.but(Gv.Tasks.give(l, n, ts), l), t, o, said, cs, bs):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{S.Task{+own, S.Hand.runs{+i}, +p, +es}, +rest} h:
      kept.if(Nat.is_eq(l, i), ix, t, o, l, n, said, cs, bs, own, i, p, es, rest, Re.Tasks.but(Gv.Tasks.give(l, n, rest), l), {==}, h, r => tasks(rest, ix, t, o, l, n, said, cs, bs, r))
    case Con{S.Task{+own, S.Hand.leaves{+i}, +p, +es}, +rest} h:
      leaves.if(S.Nats.has([i], l), ix, t, o, l, said, cs, bs, S.Task{own, S.Hand.leaves{i}, p, es}, rest, Re.Tasks.but(Gv.Tasks.give(l, n, rest), l), h, r => tasks(rest, ix, t, o, l, n, said, cs, bs, r))
    case Con{S.Task{+own, S.Hand.left{}, +p, +es}, +rest} Tuple{a, r}:
      (a, tasks(rest, ix, t, o, l, n, said, cs, bs, r))
    case Con{S.Task{+own, S.Hand.parks{}, +p, +es}, +rest} Tuple{a, r}:
      parks.if(Re.Hand.not([0n], l), ix, t, o, said, cs, bs, S.Task{own, S.Hand.parks{}, p, es}, Re.Tasks.but(Gv.Tasks.give(l, n, rest), l), a, tasks(rest, ix, t, o, l, n, said, cs, bs, r))

# What the lanes before it said
# -----------------------------

def under(+i: Nat, +l: Nat, +h: Gc.Le(1n+i, l)) -> {Nat.is_eq(i, l) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_eq(i, l), Nat.is_eq(l, i), False{}, Qn.neq.sym(i, l), Cp.not.same(i, l, h))

def ids(x: S.Board, +ts: T.Tasks(), +l: Nat, +n: Nat, +i: Nat, +ne: {Nat.is_eq(i, l) == False{} : Bool}, h: S.Board.ids.fine(x, ts, i)) -> S.Board.ids.fine(x, Gv.Tasks.give(l, n, ts), i):
  match x h:
    case S.Board{+free, +xs, _, _} Tuple{Tuple{a, b}, c}:
      ((a, (%Equal.sym(T.Nats(), S.Tasks.offers(Gv.Tasks.give(l, n, ts), i), S.Tasks.offers(ts, i), Gv.offers(ts, l, n, i, ne)) : S.Nats.start(xs, _); b)), (%Equal.sym(T.Nats(), S.Tasks.lanes(Gv.Tasks.give(l, n, ts)), S.Tasks.lanes(ts), Gv.lanes(ts, l, n)) : Gc.Alt({free == False{} : Bool}, S.Yes(Bool.not(S.Nats.has(_, i)))); c))

def board(+bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, +ts: T.Tasks(), +l: Nat, +n: Nat, +i: Nat, +ne: {Nat.is_eq(i, l) == False{} : Bool}, h: N.Board.now(bs, two, r, e, ts, i)) -> N.Board.now(bs, two, r, e, Gv.Tasks.give(l, n, ts), i):
  match h:
    case Tuple{+v, Tuple{a, Tuple{+w, Tuple{b, Inl{c}}}}}:
      (v, (a, (w, (b, Inl{c}))))
    case Tuple{+v, Tuple{a, Tuple{+w, Tuple{b, Inr{Tuple{c, Tuple{+x, Tuple{d, Tuple{Tuple{f, g}, j}}}}}}}}}:
      (v, (a, (w, (b, Inr{(c, (x, (d, ((ids(x, ts, l, n, i, ne, f), g), j))))}))))

def boards(k: Nat, +bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, +ts: T.Tasks(), +l: Nat, +n: Nat, +le: Gc.Le(k, l), h: N.Boards.now(k, bs, two, r, e, ts)) -> N.Boards.now(k, bs, two, r, e, Gv.Tasks.give(l, n, ts)):
  match k le h:
    case 0n _ _:
      Unit{}
    case 1n++i +le Tuple{a, b}:
      (board(bs, two, r, e, ts, l, n, i, under(i, l, le), a), boards(i, bs, two, r, e, ts, l, n, K.le.trans(i, 1n+i, l, K.le.succ(i, i, K.le.refl(i)), le), b))

def mode(+bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, +ts: T.Tasks(), +l: Nat, +n: Nat, +m: U32, h: N.Mode.now(bs, two, r, e, ts, l, m)) -> N.Mode.now(bs, two, r, e, Gv.Tasks.give(l, n, ts), l, m):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Tuple{Tuple{a, b}, c}}:
      Inr{((Gv.alone(ts, l, n, a), (%Equal.sym(T.Nats(), S.Tasks.lanes(Gv.Tasks.give(l, n, ts)), S.Tasks.lanes(ts), Gv.lanes(ts, l, n)) : S.Yes(S.Nats.has(_, 0n)); b)), c)}

# The first lane has what it had
# ------------------------------

def idle(l: Nat, +g: N.Prog, +ts: T.Tasks(), +n: Nat, +r: U32, +cs: S.Cells, +bs: Mm.Buffers, h: Gc.And(N.Root.idle(g, ts, cs, bs), N.Echo.first(l, bs, N.Prog.two(g), r))) -> Al.Not.first(l, Gc.And(N.Root.idle(g, Gv.Tasks.give(l, n, ts), cs, bs), N.Echo.first(1n, bs, N.Prog.two(g), r))):
  match l h:
    case 0n _:
      Unit{}
    case 1n++i Tuple{a, b}:
      ((%Equal.sym(T.Nats(), S.Tasks.lanes(Gv.Tasks.give(1n+i, n, ts)), S.Tasks.lanes(ts), Gv.lanes(ts, 1n+i, n)) :
        Gc.Alt(S.Yes(S.Nats.has(_, 0n)), Gc.And(Gc.And(S.Link.is(bs, N.Prog.two(g), 17, 0), Gc.And(S.Link.is(bs, N.Prog.two(g), 44, 0), S.Link.is(bs, N.Prog.two(g), 45, 0))), Hp.Ex(S.Space, s => Gc.And({S.Spaces.of(N.Cells.lanes(cs), 0n) == Some{s} : Maybe<&2, S.Space>}, N.Room.rests(N.Prog.nums(g), cs, bs, s))))); a), b)

def not.first(l: Nat, -P: Data, h: P) -> Al.Not.first(l, P):
  match l:
    case 0n:
      Unit{}
    case 1n+_:
      h

# The join
# --------

def Turn.of(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat) -> N.Turn:
  N.Turn{g, q, s, r, e, w}

def others(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, +n: Nat, +ts: T.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32,
  h: N.Others.now.far(ix, N.Turn{g, q, s, r, e, w}, 1n+l, Gv.All.give(l, n, S.All{ts, ss, ck}), C.Less(l, ts), cs, bs, p, k, c)) -> Al.Others.but(ix, N.Turn{g, q, s, r, e, w}, l, Gv.All.give(l, n, S.All{ts, ss, ck}), Gv.Tasks.give(l, n, ts), cs, bs, p, k, c):
  match h:
    case Tuple{a, Tuple{tk, Tuple{sa, Tuple{rc, Tuple{Tuple{ec, sl}, la}}}}}:
      +t = {N.Turn{g, q, s, r, e, w} : N.Turn}
      +vs = {S.Said.ids(ss) : T.Nats()}
      +us = {Gv.Tasks.give(l, n, ts) : T.Tasks()}
      (a, (tasks(ts, ix, t, 1n+l, l, n, vs, cs, bs, tk), (sa, (rc, ((not.first(l, N.Echo.now(t, 1n+l, N.Prog.two(g), bs, bs, N.Cells.notes(cs), us, vs), ec), sl), Ot.forget(Nat.sub(N.Lanes.most(), 1n), l, t, g, e, 1n+l, us, vs, cs, bs, p, k, c, la))))))

def Out(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +l: Nat, +b: S.All, +cs: S.Cells, +bs: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32) -> Data:
  Gc.And(Al.Body.but(ix, N.Turn{g, q, s, r, e, w}, l, b, cs, bs, m, p, k, c), Al.Reads(N.Turn{g, q, s, r, e, w}, l, w0, b, cs, bs, m, p, k, c))

def join(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +l: Nat, +n: Nat, +ts: T.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +bs: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32,
  y: C.Now(ix, g, q, s, r, e, w, 1n+l, w0, Gv.All.give(l, n, S.All{ts, ss, ck}), C.Less(l, ts), cs, bs, p, k, c), h: N.Body.far(ix, N.Turn{g, q, s, r, e, w}, l, S.All{ts, ss, ck}, cs, bs, m, p, k, c), +rp: Gc.And(L.Heard.now(l, bs, N.Prog.two(g), w, cs, m, p, k, c), N.Read.pieces(bs, N.Prog.two(g), N.Other(r), p, k, c, cs)),
  fi: N.Said.first(l, N.Firsts(bs, N.Prog.two(g), r, e, w, m, p, k, c)), ba: N.Banks.now(bs, N.Prog.two(g), r, l, w)) -> Out(ix, g, q, s, r, e, w, w0, l, Gv.All.give(l, n, S.All{ts, ss, ck}), cs, bs, m, p, k, c):
  match y h:
    case Tuple{ot, Tuple{rd, dl}} Tuple{_, Tuple{Tuple{Tuple{b1, b2}, b3}, Tuple{Tuple{b4, Tuple{b5, Tuple{b6, b7}}}, Tuple{b8, Tuple{Tuple{b9, id}, more}}}}}:
      +two = {N.Prog.two(g) : Nat}
      ((others(ix, g, q, s, r, e, w, l, n, ts, ss, ck, cs, bs, p, k, c, ot), (((boards(l, bs, two, r, e, ts, l, n, K.le.refl(l), b1), b2), b3), ((Cm.forget(l, bs, two, r, e, Gv.Tasks.give(l, n, ts), l, m, mode(bs, two, r, e, ts, l, n, m, b4)), (Gv.done(ts, l, n, m, b5), (not.first(l, N.New.now(bs, two, m), b6), b7))), (b8, ((b9, idle(l, g, ts, n, r, cs, bs, id)), more))))),
        ((rd, (dl, rp)), (fi, ba)))

# LEMMA. From the state after the first l lanes to what is not of the lane l in its turn. xs: the boards that the lane reads
def begins(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +l: Nat, a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, +xs: Ls.Words(),
  sz: Gc.And(Gc.And(Gc.Le(1n+l, w), Gc.Le(w, N.Lanes.most())), Gc.And(S.Yes(U32.is_lt(r, 2)), Gc.And(M.Whole(bs, 1), Sw.Small(N.Prog.two(g))))), qu: C.Quits(bs, N.Prog.two(g), l, r), xb: C.Boards(xs, g, r, e, w, w0, bs), +hb: N.Body.far(ix, N.Turn{g, q, s, r, e, w}, l, a, cs, bs, m, p, k, c),
  rd: N.Read.now(N.Turn{g, q, s, r, e, w}, l, w0, N.All.tasks(a), bs), dl: N.Deal.now(N.Turn{g, q, s, r, e, w}, l, w0, N.All.tasks(a), cs, bs), +rp: Gc.And(L.Heard.now(l, bs, N.Prog.two(g), w, cs, m, p, k, c), N.Read.pieces(bs, N.Prog.two(g), N.Other(r), p, k, c, cs)), fi: N.Said.first(l, N.Firsts(bs, N.Prog.two(g), r, e, w, m, p, k, c)), ba: N.Banks.now(bs, N.Prog.two(g), r, l, w)) ->
    Out(ix, g, q, s, r, e, w, w0, l, Gv.All.give(l, As.Gives(xs, l), a), cs, bs, m, p, k, c):
  match a hb rd dl:
    case S.All{+ts, +ss, +ck} Tuple{+ot, +more} rd dl:
      join(ix, g, q, s, r, e, w, w0, l, As.Gives(xs, l), ts, ss, ck, cs, bs, m, p, k, c, Cp.counted()(ix)(g)(q)(s)(r)(e)(w)(l)(w0)(S.All{ts, ss, ck})(ts)(cs)(bs)(p)(k)(c)(xs)(sz)(qu)(xb)((ot, (rd, dl))), (ot, more), rp, fi, ba)
