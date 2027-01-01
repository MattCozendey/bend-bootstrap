# What stays of the state: the holes are filled, the proof
# ========================================================
#
# Fill.law of ./lanes_rest_all.bend. ts are the tasks before the turn of the lane l, us those after it. They differ only in what the lane l has in its hand, so all that another lane asks of them is the same: what a lane offers (offers), if it has a
# task (busy), and each task that is not of l (inner, outer).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/assign.bend as As
import ../../../../Shared/proofs/u32_group.bend as Gr
import ./lanes_lane_call.bend as Lc
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_rest.bend as Re
import ./lanes_rest_boards.bend as Bo
import ./lanes_calm.bend as Cm
import ./lanes_rest_first.bend as Fi
import ./lanes_rest_others.bend as Ot
import ./lanes_rest_all.bend as Al
import ./lanes_fresh_code.bend as Fc
import ../../../../Compiler/Native/impl.bend as Nt
import ./lanes_sole.bend as Ec

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Ns() -> Data:
  List<&2, Nat>

# If a lane has a task
# --------------------

def Busy(+ts: Re.Tasks(), +j: Nat) -> Bool:
  S.Nats.has(S.Tasks.lanes(ts), j)

# the lane j is not l, and l is the lane k: so j is not k
def not.mine(+l: Nat, +j: Nat, +k: Nat, +e: S.Yes(Nat.is_eq(l, k)), +ne: No(Nat.is_eq(j, l))) -> No(Nat.is_eq(j, k)):
  %K.eq.nat(l, k, e) : No(Nat.is_eq(j, _))
  ne

def busy.runs(b: Bool, +l: Nat, +j: Nat, +k: Nat, +own: Maybe<&2, S.Own>, +p: S.Point, +es: List<&2, S.Entry>, +rest: Re.Tasks(), +less: Re.Tasks(), +e: {Nat.is_eq(l, k) == b : Bool}, +ne: No(Nat.is_eq(j, l)), +ih: {Busy(rest, j) == Busy(less, j) : Bool}) ->
  {Bool.or(Nat.is_eq(j, k), Busy(rest, j)) == Busy(Bool.pick(Re.Tasks(), Bool.not(Bool.or(b, False{})), Con{S.Task{own, S.Hand.runs{k}, p, es}, less}, less), j) : Bool}:
  match b:
    case True{}:
      %Equal.sym(Bool, Nat.is_eq(j, k), False{}, not.mine(l, j, k, e, ne)) : {Bool.or(_, Busy(rest, j)) == Busy(less, j) : Bool}
      ih
    case False{}:
      Equal.cong(Bool, Bool, x => Bool.or(Nat.is_eq(j, k), x), Busy(rest, j), Busy(less, j), ih)

def busy.leaves(b: Bool, +l: Nat, +j: Nat, +k: Nat, +own: Maybe<&2, S.Own>, +p: S.Point, +es: List<&2, S.Entry>, +rest: Re.Tasks(), +less: Re.Tasks(), +e: {Nat.is_eq(l, k) == b : Bool}, +ne: No(Nat.is_eq(j, l)), +ih: {Busy(rest, j) == Busy(less, j) : Bool}) ->
  {Bool.or(Nat.is_eq(j, k), Busy(rest, j)) == Busy(Bool.pick(Re.Tasks(), Bool.not(Bool.or(b, False{})), Con{S.Task{own, S.Hand.leaves{k}, p, es}, less}, less), j) : Bool}:
  match b:
    case True{}:
      %Equal.sym(Bool, Nat.is_eq(j, k), False{}, not.mine(l, j, k, e, ne)) : {Bool.or(_, Busy(rest, j)) == Busy(less, j) : Bool}
      ih
    case False{}:
      Equal.cong(Bool, Bool, x => Bool.or(Nat.is_eq(j, k), x), Busy(rest, j), Busy(less, j), ih)

def busy.parks(b: Bool, +j: Nat, +own: Maybe<&2, S.Own>, +p: S.Point, +es: List<&2, S.Entry>, +rest: Re.Tasks(), +less: Re.Tasks(), ih: {Busy(rest, j) == Busy(less, j) : Bool}) ->
  {Busy(rest, j) == Busy(Bool.pick(Re.Tasks(), b, Con{S.Task{own, S.Hand.parks{}, p, es}, less}, less), j) : Bool}:
  match b:
    case True{}:
      ih
    case False{}:
      ih

# LEMMA
def busy.but(ts: Re.Tasks(), +l: Nat, +j: Nat, +ne: No(Nat.is_eq(j, l))) -> {Busy(ts, j) == Busy(Re.Tasks.but(ts, l), j) : Bool}:
  match ts:
    case Nil{}:
      {==}
    case Con{S.Task{+own, S.Hand.runs{+k}, +p, +es}, +rest}:
      busy.runs(Nat.is_eq(l, k), l, j, k, own, p, es, rest, Re.Tasks.but(rest, l), {==}, ne, busy.but(rest, l, j, ne))
    case Con{S.Task{+own, S.Hand.leaves{+k}, +p, +es}, +rest}:
      busy.leaves(Nat.is_eq(l, k), l, j, k, own, p, es, rest, Re.Tasks.but(rest, l), {==}, ne, busy.but(rest, l, j, ne))
    case Con{S.Task{+own, S.Hand.parks{}, +p, +es}, +rest}:
      busy.parks(Bool.not(Bool.or(Nat.is_eq(l, 0n), False{})), j, own, p, es, rest, Re.Tasks.but(rest, l), busy.but(rest, l, j, ne))
    case Con{S.Task{+own, S.Hand.left{}, +p, +es}, +rest}:
      busy.but(rest, l, j, ne)

def Buts(+ts: Re.Tasks(), +us: Re.Tasks(), +l: Nat) -> Data:
  {Re.Tasks.but(ts, l) == Re.Tasks.but(us, l) : Re.Tasks()}

def busy(+ts: Re.Tasks(), +us: Re.Tasks(), +l: Nat, +j: Nat, +ne: No(Nat.is_eq(j, l)), +e: Buts(ts, us, l)) -> {Busy(ts, j) == Busy(us, j) : Bool}:
  K.trans3(Bool, Busy(ts, j), Busy(Re.Tasks.but(ts, l), j), Busy(Re.Tasks.but(us, l), j), Busy(us, j), busy.but(ts, l, j, ne), Equal.cong(Re.Tasks(), Bool, x => Busy(x, j), Re.Tasks.but(ts, l), Re.Tasks.but(us, l), e),
    Equal.sym(Bool, Busy(us, j), Busy(Re.Tasks.but(us, l), j), busy.but(us, l, j, ne)))

# What a lane offers
# ------------------

def offers.runs(b: Bool, +l: Nat, +j: Nat, +k: Nat, +own: Maybe<&2, S.Own>, +p: S.Point, +es: List<&2, S.Entry>, +rest: Re.Tasks(), +less: Re.Tasks(), +e: {Nat.is_eq(l, k) == b : Bool}, +ne: No(Nat.is_eq(j, l)), +ih: {S.Tasks.offers(rest, j) == S.Tasks.offers(less, j) : Ns()}) ->
  {List.append(&2, Nat, Bool.pick(Ns(), Nat.is_eq(k, j), S.Entries.open(es), Nil{}), S.Tasks.offers(rest, j)) == S.Tasks.offers(Bool.pick(Re.Tasks(), Bool.not(Bool.or(b, False{})), Con{S.Task{own, S.Hand.runs{k}, p, es}, less}, less), j) : Ns()}:
  match b:
    case True{}:
      %Equal.sym(Bool, Nat.is_eq(k, j), False{}, Fi.eq.flip(j, k, not.mine(l, j, k, e, ne))) : {List.append(&2, Nat, Bool.pick(Ns(), _, S.Entries.open(es), Nil{}), S.Tasks.offers(rest, j)) == S.Tasks.offers(less, j) : Ns()}
      ih
    case False{}:
      Equal.cong(Ns(), Ns(), x => List.append(&2, Nat, Bool.pick(Ns(), Nat.is_eq(k, j), S.Entries.open(es), Nil{}), x), S.Tasks.offers(rest, j), S.Tasks.offers(less, j), ih)

def offers.leaves(b: Bool, +j: Nat, +k: Nat, +own: Maybe<&2, S.Own>, +p: S.Point, +es: List<&2, S.Entry>, +rest: Re.Tasks(), +less: Re.Tasks(), ih: {S.Tasks.offers(rest, j) == S.Tasks.offers(less, j) : Ns()}) ->
  {S.Tasks.offers(rest, j) == S.Tasks.offers(Bool.pick(Re.Tasks(), b, Con{S.Task{own, S.Hand.leaves{k}, p, es}, less}, less), j) : Ns()}:
  match b:
    case True{}:
      ih
    case False{}:
      ih

def offers.parks(b: Bool, +j: Nat, +own: Maybe<&2, S.Own>, +p: S.Point, +es: List<&2, S.Entry>, +rest: Re.Tasks(), +less: Re.Tasks(), ih: {S.Tasks.offers(rest, j) == S.Tasks.offers(less, j) : Ns()}) ->
  {S.Tasks.offers(rest, j) == S.Tasks.offers(Bool.pick(Re.Tasks(), b, Con{S.Task{own, S.Hand.parks{}, p, es}, less}, less), j) : Ns()}:
  match b:
    case True{}:
      ih
    case False{}:
      ih

# LEMMA
def offers.but(ts: Re.Tasks(), +l: Nat, +j: Nat, +ne: No(Nat.is_eq(j, l))) -> {S.Tasks.offers(ts, j) == S.Tasks.offers(Re.Tasks.but(ts, l), j) : Ns()}:
  match ts:
    case Nil{}:
      {==}
    case Con{S.Task{+own, S.Hand.runs{+k}, +p, +es}, +rest}:
      offers.runs(Nat.is_eq(l, k), l, j, k, own, p, es, rest, Re.Tasks.but(rest, l), {==}, ne, offers.but(rest, l, j, ne))
    case Con{S.Task{+own, S.Hand.leaves{+k}, +p, +es}, +rest}:
      offers.leaves(Bool.not(Bool.or(Nat.is_eq(l, k), False{})), j, k, own, p, es, rest, Re.Tasks.but(rest, l), offers.but(rest, l, j, ne))
    case Con{S.Task{+own, S.Hand.parks{}, +p, +es}, +rest}:
      offers.parks(Bool.not(Bool.or(Nat.is_eq(l, 0n), False{})), j, own, p, es, rest, Re.Tasks.but(rest, l), offers.but(rest, l, j, ne))
    case Con{S.Task{+own, S.Hand.left{}, +p, +es}, +rest}:
      offers.but(rest, l, j, ne)

def offers(+ts: Re.Tasks(), +us: Re.Tasks(), +l: Nat, +j: Nat, +ne: No(Nat.is_eq(j, l)), +e: Buts(ts, us, l)) -> {S.Tasks.offers(ts, j) == S.Tasks.offers(us, j) : Ns()}:
  K.trans3(Ns(), S.Tasks.offers(ts, j), S.Tasks.offers(Re.Tasks.but(ts, l), j), S.Tasks.offers(Re.Tasks.but(us, l), j), S.Tasks.offers(us, j), offers.but(ts, l, j, ne), Equal.cong(Re.Tasks(), Ns(), x => S.Tasks.offers(x, j), Re.Tasks.but(ts, l), Re.Tasks.but(us, l), e),
    Equal.sym(Ns(), S.Tasks.offers(us, j), S.Tasks.offers(Re.Tasks.but(us, l), j), offers.but(us, l, j, ne)))

# The task of another lane
# ------------------------

# the lane l has not the task h, when the lane j has it
def Apart(+h: S.Hand, +l: Nat) -> Data:
  S.Yes(Re.Hand.not(Re.Hand.lanes(h), l))

def first(xs: Ns()) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{x, _}:
      x

def of.lane(+l: Nat, +j: Nat, +k: Nat, +ne: No(Nat.is_eq(j, l)), e: {[k] == [j] : Ns()}) -> S.Yes(Bool.not(Bool.or(Nat.is_eq(l, k), False{}))):
  +f = {Equal.cong(Ns(), Nat, x => first(x), [k], [j], e) : {k == j : Nat}}
  %Equal.sym(Nat, k, j, f) : S.Yes(Bool.not(Bool.or(Nat.is_eq(l, _), False{})))
  %Equal.sym(Bool, Nat.is_eq(l, j), False{}, Fi.eq.flip(j, l, ne)) : S.Yes(Bool.not(Bool.or(_, False{})))
  {==}

def none(-A: Data, +j: Nat, e: {Nil{} == [j] : Ns()}) -> A:
  K.ff(A, Equal.trans(Bool, False{}, S.Nats.has([j], j), True{}, Equal.cong(Ns(), Bool, x => S.Nats.has(x, j), Nil{}, [j], e), (%Equal.sym(Bool, Nat.is_eq(j, j), True{}, K.eq.refl(j)) : {Bool.or(_, False{}) == True{} : Bool}; {==})))

def apart(+own: Maybe<&2, S.Own>, h: S.Hand, +p: S.Point, +es: List<&2, S.Entry>, +l: Nat, +j: Nat, +ne: No(Nat.is_eq(j, l)), e: {S.Tasks.lanes([S.Task{own, h, p, es}]) == [j] : Ns()}) -> Apart(h, l):
  match h e:
    case S.Hand.runs{+k} e:
      of.lane(l, j, k, ne, e)
    case S.Hand.leaves{+k} e:
      of.lane(l, j, k, ne, e)
    case S.Hand.parks{} e:
      none(Apart(S.Hand.parks{}, l), j, e)
    case S.Hand.left{} e:
      none(Apart(S.Hand.left{}, l), j, e)

def inner.head(b: Bool, +x: S.Task, +less: Re.Tasks(), +u: S.Task, +y: S.Yes(b), e: {x == u : S.Task}) -> N.Task.in(Bool.pick(Re.Tasks(), b, Con{x, less}, less), u):
  match b y:
    case True{} _:
      Inl{e}
    case False{} y:
      K.ff(N.Task.in(less, u), y)

def inner.tail(b: Bool, +x: S.Task, +less: Re.Tasks(), +u: S.Task, h: N.Task.in(less, u)) -> N.Task.in(Bool.pick(Re.Tasks(), b, Con{x, less}, less), u):
  match b:
    case True{}:
      Inr{h}
    case False{}:
      h

# LEMMA: it is among the tasks that are not of l
def inner(ts: Re.Tasks(), +l: Nat, +j: Nat, +u: S.Task, +ne: No(Nat.is_eq(j, l)), +o: {S.Tasks.lanes([u]) == [j] : Ns()}, h: N.Task.in(ts, u)) -> N.Task.in(Re.Tasks.but(ts, l), u):
  match ts h:
    case Nil{} no:
      no
    case Con{S.Task{+own, +h, +p, +es}, +rest} Inl{+e}:
      inner.head(Re.Hand.not(Re.Hand.lanes(h), l), S.Task{own, h, p, es}, Re.Tasks.but(rest, l), u, apart(own, h, p, es, l, j, ne, (%Equal.sym(S.Task, S.Task{own, h, p, es}, u, e) : {S.Tasks.lanes([_]) == [j] : Ns()}; o)), e)
    case Con{S.Task{+own, +h, +p, +es}, +rest} Inr{x}:
      inner.tail(Re.Hand.not(Re.Hand.lanes(h), l), S.Task{own, h, p, es}, Re.Tasks.but(rest, l), u, inner(rest, l, j, u, ne, o, x))

def outer.if(b: Bool, +x: S.Task, +less: Re.Tasks(), +rest: Re.Tasks(), +u: S.Task, ih: N.Task.in(less, u) -> N.Task.in(rest, u), h: N.Task.in(Bool.pick(Re.Tasks(), b, Con{x, less}, less), u)) -> Gc.Alt({x == u : S.Task}, N.Task.in(rest, u)):
  match b h:
    case True{} Inl{e}:
      Inl{e}
    case True{} Inr{y}:
      Inr{ih(y)}
    case False{} y:
      Inr{ih(y)}

# LEMMA
def outer(ts: Re.Tasks(), +l: Nat, +u: S.Task, h: N.Task.in(Re.Tasks.but(ts, l), u)) -> N.Task.in(ts, u):
  match ts h:
    case Nil{} no:
      no
    case Con{S.Task{+own, +h, +p, +es}, +rest} x:
      outer.if(Re.Hand.not(Re.Hand.lanes(h), l), S.Task{own, h, p, es}, Re.Tasks.but(rest, l), rest, u, y => outer(rest, l, u, y), x)

def in.new(+ts: Re.Tasks(), +us: Re.Tasks(), +l: Nat, +j: Nat, +u: S.Task, +ne: No(Nat.is_eq(j, l)), +e: Buts(ts, us, l), +o: {S.Tasks.lanes([u]) == [j] : Ns()}, h: N.Task.in(ts, u)) -> N.Task.in(us, u):
  outer(us, l, u, (%e : N.Task.in(_, u); inner(ts, l, j, u, ne, o, h)))

# All tasks
# ---------

def tasks.if(+nr: Maybe<&2, N.Far>, b: Bool, +x: S.Task, +less: Re.Tasks(), +t: N.Turn, +o: Nat, +said: Re.Nats(), +cs: S.Cells, +bs: Mm.Buffers, own: Gc.Alt(S.Yes(b), N.Task.now.far(nr, t, o, said, cs, bs, x)), h: N.Tasks.now.far(nr, Bool.pick(Re.Tasks(), b, Con{x, less}, less), t, o, said, cs, bs)) ->
  Gc.And(N.Task.now.far(nr, t, o, said, cs, bs, x), N.Tasks.now.far(nr, less, t, o, said, cs, bs)):
  match b own h:
    case True{} _ h:
      h
    case False{} Inl{no} _:
      K.ff(Gc.And(N.Task.now.far(nr, t, o, said, cs, bs, x), N.Tasks.now.far(nr, less, t, o, said, cs, bs)), no)
    case False{} Inr{y} h:
      (y, h)

def tasks.con(+nr: Maybe<&2, N.Far>, +x: S.Task, +less: Re.Tasks(), +rest: Re.Tasks(), +t: N.Turn, +o: Nat, +said: Re.Nats(), +cs: S.Cells, +bs: Mm.Buffers, ih: N.Tasks.now.far(nr, less, t, o, said, cs, bs) -> N.Tasks.now.far(nr, rest, t, o, said, cs, bs), h: Gc.And(N.Task.now.far(nr, t, o, said, cs, bs, x), N.Tasks.now.far(nr, less, t, o, said, cs, bs))) ->
  Gc.And(N.Task.now.far(nr, t, o, said, cs, bs, x), N.Tasks.now.far(nr, rest, t, o, said, cs, bs)):
  match h:
    case Tuple{a, b}:
      (a, ih(b))

# LEMMA: with those of l, all tasks hold
def tasks(+nr: Maybe<&2, N.Far>, ts: Re.Tasks(), +l: Nat, +t: N.Turn, +said: Re.Nats(), +cs: S.Cells, +bs: Mm.Buffers, own: Al.Tasks.own(nr, ts, l, t, said, cs, bs), h: N.Tasks.now.far(nr, Re.Tasks.but(ts, l), t, 1n+l, said, cs, bs)) -> N.Tasks.now.far(nr, ts, t, 1n+l, said, cs, bs):
  match ts own h:
    case Nil{} _ _:
      Unit{}
    case Con{S.Task{+ow, +h, +p, +es}, +rest} Tuple{a, r} x:
      tasks.con(nr, S.Task{ow, h, p, es}, Re.Tasks.but(rest, l), rest, t, 1n+l, said, cs, bs, y => tasks(nr, rest, l, t, said, cs, bs, r, y), tasks.if(nr, Re.Hand.not(Re.Hand.lanes(h), l), S.Task{ow, h, p, es}, Re.Tasks.but(rest, l), t, 1n+l, said, cs, bs, a, x))

# What another lane says
# ----------------------

# N.Echo.now, of the numbers that it asks for
def Echo.of(+t: N.Turn, +o: Nat, +two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +notes: Re.Spots(), +ow: Ns(), +op: Ns(), +wa: Ns(), +said: Ns()) -> Data:
  Gc.Alt(S.Link.is(v, two, G.At.echo(), 0), Hp.Ex(Nat, id => Hp.Ex(U32, i => Hp.Ex(U32, x => Gc.And(S.Link.is(v, two, G.At.echo(), U32.add(S.Bytes(id), U32.shln(i, 2n))), Gc.And(S.Link.is(v, two, U32.inc(G.At.echo()), x),
    Gc.And(Gc.And(Gc.Alt({i == 2 : U32}, {i == 3 : U32}), S.Note.is(bs, id, U32.sub(5, i), x)), Gc.And(Gc.Spots.has(notes, id, S.Record.words()), Gc.And(S.Yes(Bool.not(S.Nats.has(ow, id))),
      Gc.Alt(Gc.And(Gc.And({x == 3 : U32}, S.Yes(Bool.not(S.Nats.has(said, id)))), Gc.Alt(S.Yes(Bool.not(S.Nats.has(op, id))), N.Taken(t, o, bs, id))),
        Gc.And({x == 2 : U32}, Gc.Alt(S.Yes(S.Nats.has(said, id)), S.Yes(Bool.not(S.Nats.has(wa, id)))))))))))))))

# Re.Own.lane, of the same
def Own.of(+t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ow: Ns(), +op: Ns(), +wa: Ns(), +busy: Bool, +said: Ns(), +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32, +l: Nat) -> Data:
  Hp.Ex(Mm.Buffers, v => Gc.And(Gc.And(S.View.of(bs, 1n+l, N.Prog.two(g), v), Gc.And(N.Status.right(v), Fc.Helper(N.Prog.nums(g), v))), Gc.Alt(Gc.And(Hp.Ex(U32, x => Gc.And(S.Link.is(v, N.Prog.two(g), G.At.epoch(), x), S.Yes(U32.is_lt(x, e)))), Gc.And(N.Made.before(v, N.Prog.two(g), e), N.Piece.free(l, cs, p, n, c))),
    Gc.And(S.Link.is(v, N.Prog.two(g), G.At.epoch(), e), Gc.And(N.Full.right(N.Prog.two(g), v), Gc.And(Echo.of(t, o, N.Prog.two(g), v, bs, N.Cells.notes(cs), ow, op, wa, said),
      Gc.And(Gc.Alt(S.Yes(busy), N.Lane.free(N.Prog.two(g), v, bs, N.Cells.notes(cs), ow, wa, said)), N.Piece.now(g, e, l, cs, bs, v, p, n, c, busy))))))))

# what the tasks have in common
def Same(+ts: Re.Tasks(), +us: Re.Tasks(), +l: Nat) -> Data:
  Gc.And(Buts(ts, us, l), Gc.And({S.Tasks.owns(ts) == S.Tasks.owns(us) : Ns()}, Gc.And({N.Tasks.open(ts) == N.Tasks.open(us) : Ns()}, {S.Tasks.wants(ts) == S.Tasks.wants(us) : Ns()})))

def echo(+ts: Re.Tasks(), +us: Re.Tasks(), +l: Nat, +t: N.Turn, +o: Nat, +two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +notes: Re.Spots(), +said: Ns(), s: Same(ts, us, l), h: N.Echo.now(t, o, two, v, bs, notes, ts, said)) -> N.Echo.now(t, o, two, v, bs, notes, us, said):
  match s:
    case Tuple{_, Tuple{+a, Tuple{+b, +c}}}:
      %a : Echo.of(t, o, two, v, bs, notes, _, N.Tasks.open(us), S.Tasks.wants(us), said)
      %b : Echo.of(t, o, two, v, bs, notes, S.Tasks.owns(ts), _, S.Tasks.wants(us), said)
      %c : Echo.of(t, o, two, v, bs, notes, S.Tasks.owns(ts), N.Tasks.open(ts), _, said)
      h

def own.lane(+ts: Re.Tasks(), +us: Re.Tasks(), +l: Nat, +i: Nat, +ne: No(Nat.is_eq(1n+i, l)), s: Same(ts, us, l), +t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +said: Ns(), +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32, h: Re.Own.lane(t, g, e, o, ts, said, cs, bs, p, n, c, i)) -> Re.Own.lane(t, g, e, o, us, said, cs, bs, p, n, c, i):
  match s:
    case Tuple{+q, Tuple{+a, Tuple{+b, +d}}}:
      %a : Own.of(t, g, e, o, _, N.Tasks.open(us), S.Tasks.wants(us), Busy(us, 1n+i), said, cs, bs, p, n, c, i)
      %b : Own.of(t, g, e, o, S.Tasks.owns(ts), _, S.Tasks.wants(us), Busy(us, 1n+i), said, cs, bs, p, n, c, i)
      %d : Own.of(t, g, e, o, S.Tasks.owns(ts), N.Tasks.open(ts), _, Busy(us, 1n+i), said, cs, bs, p, n, c, i)
      %busy(ts, us, l, 1n+i, ne, q) : Own.of(t, g, e, o, S.Tasks.owns(ts), N.Tasks.open(ts), S.Tasks.wants(ts), _, said, cs, bs, p, n, c, i)
      h

def lane.if(b: Bool, +ts: Re.Tasks(), +us: Re.Tasks(), +l: Nat, +i: Nat, +q: {Nat.is_eq(1n+i, l) == b : Bool}, +s: Same(ts, us, l), +t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +said: Ns(), +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32, h: Gc.Alt({1n+i == l : Nat}, Re.Own.lane(t, g, e, o, ts, said, cs, bs, p, n, c, i))) ->
  Gc.Alt({1n+i == l : Nat}, Re.Own.lane(t, g, e, o, us, said, cs, bs, p, n, c, i)):
  match b h:
    case True{} _:
      Inl{K.eq.nat(1n+i, l, q)}
    case False{} Inl{x}:
      Inl{x}
    case False{} Inr{x}:
      Inr{own.lane(ts, us, l, i, q, s, t, g, e, o, said, cs, bs, p, n, c, x)}

def lanes(k: Nat, +ts: Re.Tasks(), +us: Re.Tasks(), +l: Nat, +s: Same(ts, us, l), +t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +said: Ns(), +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32, h: Re.Lanes.but(k, l, t, g, e, o, ts, said, cs, bs, p, n, c)) -> Re.Lanes.but(k, l, t, g, e, o, us, said, cs, bs, p, n, c):
  match k h:
    case 0n _:
      Unit{}
    case 1n++i Tuple{a, r}:
      (lane.if(Nat.is_eq(1n+i, l), ts, us, l, i, {==}, s, t, g, e, o, said, cs, bs, p, n, c, a), lanes(i, ts, us, l, s, t, g, e, o, said, cs, bs, p, n, c, r))

def zero.if(+i: Nat, -A: Data, h: Gc.Alt({1n+i == 0n : Nat}, A)) -> A:
  match h:
    case Inl{e}:
      K.ff(A, Equal.cong(Nat, Bool, x => Nat.is_eq(x, 0n), 1n+i, 0n, e))
    case Inr{a}:
      a

# no lane from 1 on is the first one
def lanes.zero(k: Nat, +t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ts: Re.Tasks(), +said: Ns(), +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32, h: Re.Lanes.but(k, 0n, t, g, e, o, ts, said, cs, bs, p, n, c)) -> N.Lanes.now(k, t, g, e, o, ts, said, cs, bs, p, n, c):
  match k h:
    case 0n _:
      Unit{}
    case 1n++i Tuple{a, r}:
      (zero.if(i, Re.Own.lane(t, g, e, o, ts, said, cs, bs, p, n, c, i), a), lanes.zero(i, t, g, e, o, ts, said, cs, bs, p, n, c, r))

# The clauses of the first lane and of the lane l
# -----------------------------------------------

def Root.of(+g: N.Prog, +busy: Bool, +cs: S.Cells, +bs: Mm.Buffers) -> Data:
  Gc.Alt(S.Yes(busy), Gc.And(Gc.And(S.Link.is(bs, N.Prog.two(g), 17, 0), Gc.And(S.Link.is(bs, N.Prog.two(g), 44, 0), S.Link.is(bs, N.Prog.two(g), 45, 0))), Hp.Ex(S.Space, s => Gc.And({S.Spaces.of(N.Cells.lanes(cs), 0n) == Some{s} : Maybe<&2, S.Space>}, N.Room.rests(N.Prog.nums(g), cs, bs, s)))))

def root(+ts: Re.Tasks(), +us: Re.Tasks(), l: Nat, +g: N.Prog, +cs: S.Cells, +bs: Mm.Buffers, +r: U32, s: Same(ts, us, l), h: Al.Not.first(l, Gc.And(N.Root.idle(g, ts, cs, bs), N.Echo.first(1n, bs, N.Prog.two(g), r)))) -> Al.Not.first(l, Gc.And(N.Root.idle(g, us, cs, bs), N.Echo.first(1n, bs, N.Prog.two(g), r))):
  match l s h:
    case 0n _ _:
      Unit{}
    case 1n++i Tuple{+q, _} h:
      %busy(ts, us, 1n+i, 0n, {==}, q) : Gc.And(Root.of(g, _, cs, bs), N.Echo.first(1n, bs, N.Prog.two(g), r))
      h

def echo.old(l: Nat, +ts: Re.Tasks(), +us: Re.Tasks(), +t: N.Turn, +two: Nat, +bs: Mm.Buffers, +notes: Re.Spots(), +said: Ns(), s: Same(ts, us, l), h: Al.Not.first(l, N.Echo.now(t, 1n+l, two, bs, bs, notes, ts, said))) -> Al.Not.first(l, N.Echo.now(t, 1n+l, two, bs, bs, notes, us, said)):
  match l s h:
    case 0n _ _:
      Unit{}
    case 1n++i s h:
      echo(ts, us, 1n+i, t, 2n+i, two, bs, bs, notes, said, s, h)

def heads(l: Nat, +k: Nat, +t: N.Turn, +g: N.Prog, +e: U32, +b: S.All, +cs: S.Cells, +bs: Mm.Buffers, +r: U32, +m: U32, +p: U32, +n: U32, +c: U32, h: Re.Lanes.but(k, l, t, g, e, 1n+l, N.All.tasks(b), S.Said.ids(N.All.said(b)), cs, bs, p, n, c), ec: Al.Not.first(l, N.Echo.now(t, 1n+l, N.Prog.two(g), bs, bs, N.Cells.notes(cs), N.All.tasks(b), S.Said.ids(N.All.said(b)))), sl: Ec.Sole(N.Lanes.most(), bs, N.Prog.two(g), e),
  ro: Al.Not.first(l, Gc.And(N.Root.idle(g, N.All.tasks(b), cs, bs), N.Echo.first(1n, bs, N.Prog.two(g), r))), nw: Al.Not.first(l, N.New.now(bs, N.Prog.two(g), m)), so: Al.Slot.own(l, t, g, e, b, cs, bs, r, m, p, n, c)) ->
  Gc.And(Gc.And(Gc.And(N.Echo.now(t, 1n+l, N.Prog.two(g), bs, bs, N.Cells.notes(cs), N.All.tasks(b), S.Said.ids(N.All.said(b))), Ec.Sole(N.Lanes.most(), bs, N.Prog.two(g), e)), N.Lanes.now(k, t, g, e, 1n+l, N.All.tasks(b), S.Said.ids(N.All.said(b)), cs, bs, p, n, c)), Gc.And(Gc.And(N.Root.idle(g, N.All.tasks(b), cs, bs), N.Echo.first(1n, bs, N.Prog.two(g), r)), N.New.now(bs, N.Prog.two(g), m))):
  match l h ec ro nw so:
    case 0n h _ _ _ Tuple{Tuple{x, y}, Tuple{y2, y3}}:
      (((x, sl), lanes.zero(k, t, g, e, 1n, N.All.tasks(b), S.Said.ids(N.All.said(b)), cs, bs, p, n, c, h)), ((y, y3), y2))
    case 1n++i h ec ro nw so:
      (((ec, sl), Ot.fill(k, t, g, e, i, N.All.tasks(b), S.Said.ids(N.All.said(b)), 2n+i, cs, bs, p, n, c, h, so)), (ro, nw))

# The boards
# ----------

def ids.fine(x: S.Board, +ts: Re.Tasks(), +us: Re.Tasks(), +j: Nat, +a: {S.Tasks.offers(ts, j) == S.Tasks.offers(us, j) : Ns()}, +b: {Busy(ts, j) == Busy(us, j) : Bool}, h: S.Board.ids.fine(x, ts, j)) -> S.Board.ids.fine(x, us, j):
  match x h:
    case S.Board{+free, +ids, _, _} h:
      %a : Gc.And(Gc.And(Gc.Le(List.length(&2, Nat, ids), 4n), S.Nats.start(ids, _)), Gc.Alt({free == False{} : Bool}, S.Yes(Bool.not(Busy(us, j)))))
      %b : Gc.And(Gc.And(Gc.Le(List.length(&2, Nat, ids), 4n), S.Nats.start(ids, S.Tasks.offers(ts, j))), Gc.Alt({free == False{} : Bool}, S.Yes(Bool.not(_))))
      h

def board(+ts: Re.Tasks(), +us: Re.Tasks(), +l: Nat, +j: Nat, +ne: No(Nat.is_eq(j, l)), +q: Buts(ts, us, l), +bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, h: N.Board.now(bs, two, r, e, ts, j)) -> N.Board.now(bs, two, r, e, us, j):
  match h:
    case Tuple{+v, Tuple{vw, Tuple{+w, Tuple{a, Inl{b}}}}}:
      (v, (vw, (w, (a, Inl{b}))))
    case Tuple{+v, Tuple{vw, Tuple{+w, Tuple{a, Inr{Tuple{b, Tuple{+x, Tuple{c, Tuple{Tuple{d, f}, y}}}}}}}}}:
      (v, (vw, (w, (a, Inr{(b, (x, (c, ((ids.fine(x, ts, us, j, offers(ts, us, l, j, ne, q), busy(ts, us, l, j, ne, q), d), f), y))))}))))

def boards(k: Nat, +ts: Re.Tasks(), +us: Re.Tasks(), +l: Nat, +hk: Gc.Le(k, l), +q: Buts(ts, us, l), +bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, h: N.Boards.now(k, bs, two, r, e, ts)) -> N.Boards.now(k, bs, two, r, e, us):
  match k hk h:
    case 0n _ _:
      Unit{}
    case 1n++j +hk Tuple{a, b}:
      (board(ts, us, l, j, Bo.before(j, l, hk), q, bs, two, r, e, a), boards(j, ts, us, l, K.le.trans(j, 1n+j, l, K.le.succ(j, j, K.le.refl(j)), hk), q, bs, two, r, e, b))

# in each mode but the one with many lanes, the first lane has the task when its own turn ends, and another lane is calm
def Holds(+l: Nat, +ts: Re.Tasks(), +m: U32, +bs: Mm.Buffers, +two: Nat, +e: U32) -> Data:
  Gc.Alt({m == G.Mode.many() : U32}, Gc.Alt(Gc.And({Nat.is_eq(0n, l) == False{} : Bool}, Gc.Alt(S.Yes(Busy(ts, l)), N.Lane.calm(bs, two, e, l))), Gc.And({l == 0n : Nat}, S.Yes(Busy(ts, 0n)))))

def holds(+ts: Re.Tasks(), +us: Re.Tasks(), +l: Nat, +q: Buts(ts, us, l), +ne: {Nat.is_eq(0n, l) == False{} : Bool}, b: S.Yes(Busy(ts, 0n))) -> S.Yes(Busy(us, 0n)):
  %busy(ts, us, l, 0n, ne, q) : S.Yes(_)
  b

# the lane l is calm: with the program alone at the first lane it has no task
def own(l: Nat, +us: Re.Tasks(), +bs: Mm.Buffers, +two: Nat, +e: U32, +a: S.Tasks.are_one(us), +z: S.Yes(Busy(us, 0n)), h: Gc.Alt(S.Yes(Busy(us, l)), N.Lane.calm(bs, two, e, l))) -> Cm.Own(l, bs, two, e):
  match l h:
    case 0n _:
      Unit{}
    case 1n++i Inr{b}:
      b
    case 1n++i Inl{b}:
      K.ff(N.Lane.calm(bs, two, e, 1n+i), Equal.trans(Bool, False{}, Busy(us, 1n+i), True{}, Equal.sym(Bool, Busy(us, 1n+i), False{}, Cm.alone(us, i, a, z)), b))

def own.first(+l: Nat, +bs: Mm.Buffers, +two: Nat, +e: U32, +h: {l == 0n : Nat}) -> Cm.Own(l, bs, two, e):
  %Equal.sym(Nat, l, 0n, h) : Cm.Own(_, bs, two, e)
  Unit{}

def mode(+l: Nat, +ts: Re.Tasks(), +us: Re.Tasks(), +q: Buts(ts, us, l), +bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, +o: Nat, +m: U32, one: Gc.Alt({m == G.Mode.many() : U32}, S.Tasks.are_one(us)), h: N.Mode.but(l, bs, two, r, e, ts, o, m), hs: Holds(l, us, m, bs, two, e)) -> N.Mode.now(bs, two, r, e, us, o, m):
  match one h hs:
    case Inl{a} _ _:
      Inl{a}
    case Inr{_} Inl{a} _:
      Inl{a}
    case Inr{_} Inr{_} Inl{a}:
      Inl{a}
    case Inr{+a} Inr{Tuple{Tuple{_, c}, Tuple{b, d}}} Inr{Inl{Tuple{+ne, x}}}:
      +z = {holds(ts, us, l, q, ne, c) : S.Yes(Busy(us, 0n))}
      Inr{((a, z), (b, Cm.fill(63n, l, bs, two, e, own(l, us, bs, two, e, a, z, x), d)))}
    case Inr{a} Inr{Tuple{Tuple{_, c}, Tuple{b, d}}} Inr{Inr{Tuple{+l0, x}}}:
      Inr{((a, x), (b, Cm.fill(63n, l, bs, two, e, own.first(l, bs, two, e, l0), d)))}

# What the lanes after l read
# ---------------------------

def after(+l: Nat, +j: Nat, +h: Gc.Le(1n+l, j)) -> No(Nat.is_eq(j, l)):
  Fi.eq.flip(l, j, Bo.before(l, j, h))

def reads(n: Nat, +o: Nat, +ts: Re.Tasks(), +us: Re.Tasks(), +l: Nat, +ho: Gc.Le(1n+l, o), +q: Buts(ts, us, l), +ts0: Re.Tasks(), h: N.Offers.same(n, o, ts0, ts)) -> N.Offers.same(n, o, ts0, us):
  match n h:
    case 0n _:
      Unit{}
    case 1n+k Tuple{a, b}:
      (Equal.trans(Ns(), S.Tasks.offers(ts0, o), S.Tasks.offers(ts, o), S.Tasks.offers(us, o), a, offers(ts, us, l, o, after(l, o, ho), q)), reads(k, 1n+o, ts, us, l, K.le.succ(1n+l, o, ho), q, ts0, b))

def read(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +ts: Re.Tasks(), +us: Re.Tasks(), +bs: Mm.Buffers, +y: Buts(ts, us, l), h: N.Read.now(N.Turn{g, q, s, r, e, wd}, 1n+l, w0, ts, bs)) -> N.Read.now(N.Turn{g, q, s, r, e, wd}, 1n+l, w0, us, bs):
  match h:
    case Tuple{z, Tuple{a, Tuple{+ts0, Tuple{b, c}}}}:
      (z, (a, (ts0, (b, reads(Nat.sub(wd, 1n+l), 1n+l, ts, us, l, K.le.refl(1n+l), y, ts0, c)))))

def taker(+t: N.Turn, +o: Nat, +cs: S.Cells, +bs: Mm.Buffers, +xs: List<&2, U32>, +ts: Re.Tasks(), +us: Re.Tasks(), +l: Nat, +j: Nat, +ne: No(Nat.is_eq(j, l)), +q: Buts(ts, us, l), h: N.Taker.now(t, o, cs, bs, xs, ts, j)) -> N.Taker.now(t, o, cs, bs, xs, us, j):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Inl{a}}:
      Inr{Inl{a}}
    case Inr{Inr{Tuple{+u, Tuple{a, Tuple{+b, c}}}}}:
      Inr{Inr{(u, (in.new(ts, us, l, j, u, ne, q, b, a), (b, c)))}}

def takers(n: Nat, +j: Nat, +t: N.Turn, +o: Nat, +cs: S.Cells, +bs: Mm.Buffers, +xs: List<&2, U32>, +ts: Re.Tasks(), +us: Re.Tasks(), +l: Nat, +hj: Gc.Le(1n+l, j), +q: Buts(ts, us, l), h: N.Takers.now(n, j, t, o, cs, bs, xs, ts)) -> N.Takers.now(n, j, t, o, cs, bs, xs, us):
  match n h:
    case 0n _:
      Unit{}
    case 1n+k Tuple{a, b}:
      (taker(t, o, cs, bs, xs, ts, us, l, j, after(l, j, hj), q, a), takers(k, 1n+j, t, o, cs, bs, xs, ts, us, l, K.le.succ(1n+l, j, hj), q, b))

def deal(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +ts: Re.Tasks(), +us: Re.Tasks(), +cs: S.Cells, +bs: Mm.Buffers, +y: Buts(ts, us, l), h: N.Deal.now(N.Turn{g, q, s, r, e, wd}, 1n+l, w0, ts, cs, bs)) -> N.Deal.now(N.Turn{g, q, s, r, e, wd}, 1n+l, w0, us, cs, bs):
  match h:
    case Tuple{+xs, Tuple{a, Tuple{b, c}}}:
      (xs, (a, (b, takers(Nat.sub(wd, 1n+l), 1n+l, N.Turn{g, q, s, r, e, wd}, 1n+l, cs, bs, xs, ts, us, l, K.le.refl(1n+l), y, c))))

# All
# ---

# what a and b have in common
def Both(+a: S.All, +b: S.All, +l: Nat) -> Data:
  +ts = N.All.tasks(a)
  +us = N.All.tasks(b)
  Gc.And(Same(ts, us, l), Gc.And({N.Tasks.lefts(ts) == N.Tasks.lefts(us) : Ns()}, Gc.And({N.All.said(a) == N.All.said(b) : List<&2, S.Said>}, {N.All.check(a) == N.All.check(b) : Maybe<&2, Ss.Call>})))

def both(+a: S.All, +b: S.All, +l: Nat, h: Al.Alike(a, b, l)) -> Both(a, b, l):
  match h:
    case Tuple{Tuple{Tuple{x1, x2}, Tuple{Tuple{x3, x4}, Tuple{x5, Tuple{x6, x7}}}}, _}:
      ((x1, (x2, (x4, x3))), (x5, (x6, x7)))

# the clauses on the others, the first lane without a task, and what the mode new says
def Rest.of(+nr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +cs: S.Cells, +w: Mm.Buffers, +b: S.All, +m: U32, +p: U32, +k: U32, +c: U32) -> Data:
  Gc.And(N.Others.now.far(nr, N.Turn{g, q, s, r, e, wd}, 1n+l, b, N.All.tasks(b), cs, w, p, k, c), Gc.And(Gc.And(N.Root.idle(g, N.All.tasks(b), cs, w), N.Echo.first(1n, w, N.Prog.two(g), r)), N.New.now(w, N.Prog.two(g), m)))

def close(+nr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +cs: S.Cells, +w: Mm.Buffers, +b: S.All, +m: U32, +p: U32, +k: U32, +c: U32,
  h1: Gc.And(Gc.And(S.Cells.fine(N.Prog.layout(g), cs), Gc.And(N.Cells.real(N.Prog.layout(g), w, cs), Se.Cells.told(N.Prog.nums(g), N.Prog.marks(g), w, cs))), Gc.And(Gc.And(N.Spaces.order(N.Cells.lanes(cs), N.Prog.layout(g)), N.Spaces.few(N.Cells.lanes(cs))), S.All.once(b))),
  h2: N.Tasks.now.far(nr, N.All.tasks(b), N.Turn{g, q, s, r, e, wd}, 1n+l, S.Said.ids(N.All.said(b)), cs, w), h3: N.Saids.now(N.All.said(b), N.Turn{g, q, s, r, e, wd}, 1n+l, cs, w),
  h4: Gc.And(Gc.And(N.Records.quiet(S.Tasks.wants(N.All.tasks(b)), S.Said.ids(N.All.said(b)), w), N.Noted(N.Numbers(b), N.Cells.notes(cs))), Gc.And(N.Opens.now(N.Tasks.open(N.All.tasks(b)), N.Turn{g, q, s, r, e, wd}, 1n+l, List.append(&2, Nat, S.Tasks.owns(N.All.tasks(b)), S.Said.ids(N.All.said(b))), w),
    Gc.And(N.Flags.now(List.append(&2, Nat, S.Tasks.owns(N.All.tasks(b)), N.Tasks.open(N.All.tasks(b))), N.Tasks.lefts(N.All.tasks(b)), w), N.Fresh.now(List.append(&2, Nat, S.Tasks.owns(N.All.tasks(b)), N.Tasks.open(N.All.tasks(b))), N.Turn{g, q, s, r, e, wd}, 1n+l, S.Tasks.owns(N.All.tasks(b)), w)))),
  h5: Gc.And(Gc.And(Gc.And(N.Echo.now(N.Turn{g, q, s, r, e, wd}, 1n+l, N.Prog.two(g), w, w, N.Cells.notes(cs), N.All.tasks(b), S.Said.ids(N.All.said(b))), Ec.Sole(N.Lanes.most(), w, N.Prog.two(g), e)), N.Lanes.now(Nat.sub(N.Lanes.most(), 1n), N.Turn{g, q, s, r, e, wd}, g, e, 1n+l, N.All.tasks(b), S.Said.ids(N.All.said(b)), cs, w, p, k, c)), Gc.And(Gc.And(N.Root.idle(g, N.All.tasks(b), cs, w), N.Echo.first(1n, w, N.Prog.two(g), r)), N.New.now(w, N.Prog.two(g), m)))) ->
  Rest.of(nr, g, q, s, r, e, wd, l, cs, w, b, m, p, k, c):
  match h5:
    case Tuple{Tuple{x, y}, z}:
      ((h1, (h2, (h3, (h4, (x, y))))), z)

def others(+nr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +cs: S.Cells, +w: Mm.Buffers, +a: S.All, +b: S.All, +m: U32, +p: U32, +k: U32, +c: U32, +y: Both(a, b, l), on: S.All.once(b), ta: Al.Tasks.own(nr, N.All.tasks(b), l, N.Turn{g, q, s, r, e, wd}, S.Said.ids(N.All.said(b)), cs, w),
  so: Al.Slot.own(l, N.Turn{g, q, s, r, e, wd}, g, e, b, cs, w, r, m, p, k, c), ro: Al.Not.first(l, Gc.And(N.Root.idle(g, N.All.tasks(a), cs, w), N.Echo.first(1n, w, N.Prog.two(g), r))), nw: Al.Not.first(l, N.New.now(w, N.Prog.two(g), m)), h: Al.Others.but(nr, N.Turn{g, q, s, r, e, wd}, l, a, N.All.tasks(a), cs, w, p, k, c)) ->
  Rest.of(nr, g, q, s, r, e, wd, l, cs, w, b, m, p, k, c):
  match y h:
    case Tuple{Tuple{+q1, Tuple{+q2, Tuple{+q3, +q4}}}, Tuple{+q5, Tuple{+q6, _}}} Tuple{Tuple{h1, Tuple{h2, _}}, Tuple{h3, Tuple{h4, Tuple{Tuple{Tuple{h5, hn}, Tuple{h6, Tuple{h7, hf}}}, Tuple{Tuple{h8, sl}, h9}}}}}:
      +ts = N.All.tasks(a)
      +us = N.All.tasks(b)
      +sa = N.All.said(a)
      +sb = N.All.said(b)
      +t = {N.Turn{g, q, s, r, e, wd} : N.Turn}
      close(nr, g, q, s, r, e, wd, l, cs, w, b, m, p, k, c,
        (h1, (h2, on)),
        tasks(nr, us, l, t, S.Said.ids(sb), cs, w, ta, (%q1 : N.Tasks.now.far(nr, _, t, 1n+l, S.Said.ids(sb), cs, w); %q6 : N.Tasks.now.far(nr, Re.Tasks.but(ts, l), t, 1n+l, S.Said.ids(_), cs, w); h3)),
        (%q6 : N.Saids.now(_, t, 1n+l, cs, w); h4),
        (((%q4 : N.Records.quiet(_, S.Said.ids(sb), w); %q6 : N.Records.quiet(S.Tasks.wants(ts), S.Said.ids(_), w); h5),
            (%q2 : N.Noted(List.append(&2, Nat, _, List.append(&2, Nat, S.Tasks.wants(us), S.Said.ids(sb))), N.Cells.notes(cs)); %q4 : N.Noted(List.append(&2, Nat, S.Tasks.owns(ts), List.append(&2, Nat, _, S.Said.ids(sb))), N.Cells.notes(cs)); %q6 : N.Noted(List.append(&2, Nat, S.Tasks.owns(ts), List.append(&2, Nat, S.Tasks.wants(ts), S.Said.ids(_))), N.Cells.notes(cs)); hn)),
          ((%q3 : N.Opens.now(_, t, 1n+l, List.append(&2, Nat, S.Tasks.owns(us), S.Said.ids(sb)), w); %q2 : N.Opens.now(N.Tasks.open(ts), t, 1n+l, List.append(&2, Nat, _, S.Said.ids(sb)), w); %q6 : N.Opens.now(N.Tasks.open(ts), t, 1n+l, List.append(&2, Nat, S.Tasks.owns(ts), S.Said.ids(_)), w); h6),
            ((%q2 : N.Flags.now(List.append(&2, Nat, _, N.Tasks.open(us)), N.Tasks.lefts(us), w); %q3 : N.Flags.now(List.append(&2, Nat, S.Tasks.owns(ts), _), N.Tasks.lefts(us), w); %q5 : N.Flags.now(List.append(&2, Nat, S.Tasks.owns(ts), N.Tasks.open(ts)), _, w); h7),
              (%q2 : N.Fresh.now(List.append(&2, Nat, _, N.Tasks.open(us)), t, 1n+l, _, w); %q3 : N.Fresh.now(List.append(&2, Nat, S.Tasks.owns(ts), _), t, 1n+l, S.Tasks.owns(ts), w); hf)))),
        heads(l, Nat.sub(N.Lanes.most(), 1n), t, g, e, b, cs, w, r, m, p, k, c,
          (%q6 : Re.Lanes.but(Nat.sub(N.Lanes.most(), 1n), l, t, g, e, 1n+l, us, S.Said.ids(_), cs, w, p, k, c); lanes(Nat.sub(N.Lanes.most(), 1n), ts, us, l, (q1, (q2, (q3, q4))), t, g, e, 1n+l, S.Said.ids(sa), cs, w, p, k, c, h9)),
          (%q6 : Al.Not.first(l, N.Echo.now(t, 1n+l, N.Prog.two(g), w, w, N.Cells.notes(cs), us, S.Said.ids(_))); echo.old(l, ts, us, t, N.Prog.two(g), w, N.Cells.notes(cs), S.Said.ids(sa), (q1, (q2, (q3, q4))), h8)), sl,
          root(ts, us, l, g, cs, w, r, (q1, (q2, (q3, q4))), ro), nw, so))

def join(+nr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +cs: S.Cells, +w: Mm.Buffers, +b: S.All, +m: U32, +p: U32, +k: U32, +c: U32, o: Rest.of(nr, g, q, s, r, e, wd, l, cs, w, b, m, p, k, c),
  bo: Gc.And(Gc.And(N.Boards.now(l, w, N.Prog.two(g), r, e, N.All.tasks(b)), N.Lines(l, 0n, w, N.Prog.two(g), r, e)), N.Boards.pages(Nat.sub(l, 1n), w, N.Prog.two(g), r, e, cs, p, k, c)), mo: Gc.And(N.Mode.now(w, N.Prog.two(g), r, e, N.All.tasks(b), l, m), N.Done.mode(N.All.tasks(b), m)), asd: N.Asked.now(w, N.Prog.two(g), m), me: N.Memory.now(g, q, cs, w, m, N.All.check(b)),
  ro: Gc.And(S.Link.is(w, N.Prog.two(g), G.At.epoch(), e), N.Root.now(w, N.Prog.two(g))), re: Gc.And(S.Link.is(w, N.Prog.two(g), G.At.mode(), m), Gc.And(N.Pieces.are(w, N.Prog.two(g), m, p, k, c, cs), S.Yes(U32.is_lt(e, N.Epoch.top(m, N.All.check(b))))))) -> L.Body.far(nr, N.Turn{g, q, s, r, e, wd}, l, b, cs, w, m, p, k, c):
  match o mo:
    case Tuple{x, Tuple{y, z}} Tuple{m1, m2}:
      (x, (bo, ((m1, (m2, (z, asd))), (me, ((ro, y), re)))))

def buts(+a: S.All, +b: S.All, +l: Nat, y: Both(a, b, l)) -> Buts(N.All.tasks(a), N.All.tasks(b), l):
  match y:
    case Tuple{Tuple{x, _}, _}:
      x

def check(+g: N.Prog, +q: Ss.Fix, +cs: S.Cells, +w: Mm.Buffers, +m: U32, +a: S.All, +b: S.All, +l: Nat, y: Both(a, b, l), h: N.Memory.now(g, q, cs, w, m, N.All.check(a))) -> N.Memory.now(g, q, cs, w, m, N.All.check(b)):
  match y:
    case Tuple{_, Tuple{_, Tuple{_, +x}}}:
      %x : N.Memory.now(g, q, cs, w, m, _)
      h

def top(+m: U32, +e: U32, +a: S.All, +b: S.All, +l: Nat, y: Both(a, b, l), h: S.Yes(U32.is_lt(e, N.Epoch.top(m, N.All.check(a))))) -> S.Yes(U32.is_lt(e, N.Epoch.top(m, N.All.check(b)))):
  match y:
    case Tuple{_, Tuple{_, Tuple{_, +x}}}:
      %x : S.Yes(U32.is_lt(e, N.Epoch.top(m, _)))
      h

def body(+nr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +cs: S.Cells, +w: Mm.Buffers, +a: S.All, +b: S.All, +m: U32, +p: U32, +k: U32, +c: U32, +y: Both(a, b, l), on: S.All.once(b), dm: N.Done.mode(N.All.tasks(b), m), one: Gc.Alt({m == G.Mode.many() : U32}, S.Tasks.are_one(N.All.tasks(b))), hs: Holds(l, N.All.tasks(b), m, w, N.Prog.two(g), e),
  ta: Al.Tasks.own(nr, N.All.tasks(b), l, N.Turn{g, q, s, r, e, wd}, S.Said.ids(N.All.said(b)), cs, w), so: Al.Slot.own(l, N.Turn{g, q, s, r, e, wd}, g, e, b, cs, w, r, m, p, k, c), h: Al.Body.but(nr, N.Turn{g, q, s, r, e, wd}, l, a, cs, w, m, p, k, c)) -> L.Body.far(nr, N.Turn{g, q, s, r, e, wd}, l, b, cs, w, m, p, k, c):
  match h:
    case Tuple{h1, Tuple{Tuple{Tuple{h2, hl}, h3}, Tuple{Tuple{h4, Tuple{_, Tuple{hn, ha}}}, Tuple{h5, Tuple{Tuple{h6, h7}, Tuple{h8, Tuple{h9, ht}}}}}}}:
      join(nr, g, q, s, r, e, wd, l, cs, w, b, m, p, k, c, others(nr, g, q, s, r, e, wd, l, cs, w, a, b, m, p, k, c, y, on, ta, so, h7, hn, h1), ((boards(l, N.All.tasks(a), N.All.tasks(b), l, K.le.refl(l), buts(a, b, l, y), w, N.Prog.two(g), r, e, h2), hl), h3),
        (mode(l, N.All.tasks(a), N.All.tasks(b), buts(a, b, l, y), w, N.Prog.two(g), r, e, l, m, one, h4, hs), dm), ha, check(g, q, cs, w, m, a, b, l, y, h5), h6, (h8, (h9, top(m, e, a, b, l, y, ht))))

def whole(+nr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +cs: S.Cells, +w: Mm.Buffers, +a: S.All, +b: S.All, +w0: Nat, +m: U32, +p: U32, +k: U32, +c: U32, +y: Both(a, b, l), on: S.All.once(b), dm: N.Done.mode(N.All.tasks(b), m), one: Gc.Alt({m == G.Mode.many() : U32}, S.Tasks.are_one(N.All.tasks(b))), hs: Holds(l, N.All.tasks(b), m, w, N.Prog.two(g), e),
  ta: Al.Tasks.own(nr, N.All.tasks(b), l, N.Turn{g, q, s, r, e, wd}, S.Said.ids(N.All.said(b)), cs, w), so: Al.Slot.own(l, N.Turn{g, q, s, r, e, wd}, g, e, b, cs, w, r, m, p, k, c),
  h: Gc.And(Al.Body.but(nr, N.Turn{g, q, s, r, e, wd}, l, a, cs, w, m, p, k, c), Al.Reads(N.Turn{g, q, s, r, e, wd}, l, w0, a, cs, w, m, p, k, c))) -> Lc.On.with(nr, N.Turn{g, q, s, r, e, wd}, l, w0, b, w, cs):
  match h:
    case Tuple{x, Tuple{Tuple{h1, Tuple{h2, h4}}, h3}}:
      (m, (p, (k, (c, (body(nr, g, q, s, r, e, wd, l, cs, w, a, b, m, p, k, c, y, on, dm, one, hs, ta, so, x),
        ((read(g, q, s, r, e, wd, l, w0, N.All.tasks(a), N.All.tasks(b), w, buts(a, b, l, y), h1), (deal(g, q, s, r, e, wd, l, w0, N.All.tasks(a), N.All.tasks(b), cs, w, buts(a, b, l, y), h2), h4)), h3))))))

# LAW: Al.Fill.law with one more premise, Holds. N.Mode.now says now that the first lane has the task, and nothing else tells it of b when l is 0 and the first lane has parked its place
def Fill.law() -> Type:
  @+nr: Maybe<&2, N.Far> -> @+g: N.Prog -> @+q: Ss.Fix -> @+s: Fl.Step -> @+r: U32 -> @+e: U32 -> @+wd: Nat -> @+l: Nat -> @+cs: S.Cells -> @+w: Mm.Buffers -> @+a: S.All -> @+b: S.All -> @+w0: Nat -> @+m: U32 -> @+p: U32 -> @+k: U32 -> @+c: U32 -> Al.Alike(a, b, l) -> S.All.once(b) ->
    N.Done.mode(N.All.tasks(b), m) -> Gc.Alt({m == G.Mode.many() : U32}, S.Tasks.are_one(N.All.tasks(b))) -> Holds(l, N.All.tasks(b), m, w, N.Prog.two(g), e) -> Al.Tasks.own(nr, N.All.tasks(b), l, N.Turn{g, q, s, r, e, wd}, S.Said.ids(N.All.said(b)), cs, w) -> Al.Slot.own(l, N.Turn{g, q, s, r, e, wd}, g, e, b, cs, w, r, m, p, k, c) ->
      Gc.And(Al.Body.but(nr, N.Turn{g, q, s, r, e, wd}, l, a, cs, w, m, p, k, c), Al.Reads(N.Turn{g, q, s, r, e, wd}, l, w0, a, cs, w, m, p, k, c)) -> Lc.On.with(nr, N.Turn{g, q, s, r, e, wd}, l, w0, b, w, cs)

def fill() -> Fill.law():
  +nr => +g => +q => +s => +r => +e => +wd => +l => +cs => +w => +a => +b => +w0 => +m => +p => +k => +c => al => on => dm => one => hs => ta => so => h => whole(nr, g, q, s, r, e, wd, l, cs, w, a, b, w0, m, p, k, c, both(a, b, l, al), on, dm, one, hs, ta, so, h)
