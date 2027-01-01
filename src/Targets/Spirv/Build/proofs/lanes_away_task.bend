# What the first lane does while its program is parked
# ====================================================
#
# In the state (Parked of ./lanes_away_state.bend) the lane 0 has a task of its own, or none. It is idle (Idle), at the work of an offer (Works), it is about to begin one (Due), or it said that it leaves one (Leaves).

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_away_state.bend as Ap
import ./lanes_left_which.bend as Lh
import ./lanes_now.bend as N
import ../../../../Compiler/Native/calls.bend as Nc
import ./lanes_away_words.bend as Aw
import ./lanes_state.bend as S

def Ts() -> Data:
  List<&2, S.Task>

def Ids() -> Data:
  List<&2, Nat>

# A task of the lane l
# --------------------

def Is(+i: Maybe<&2, N.Far>, +t: N.Turn, +said: Ids(), +cs: S.Cells, +bs: Mm.Buffers, +l: Nat, +u: S.Task) -> Data:
  Gc.And(S.Yes(S.Nats.has(S.Tasks.lanes([u]), l)), N.Task.now.far(i, t, 0n, said, cs, bs, u))

def In(+ts: Ts(), +i: Maybe<&2, N.Far>, +t: N.Turn, +said: Ids(), +cs: S.Cells, +bs: Mm.Buffers, +l: Nat) -> Data:
  Hp.Ex(S.Task, u => Gc.And(N.Task.in(ts, u), Is(i, t, said, cs, bs, l, u)))

def in.rest(+x: S.Task, +rest: Ts(), +i: Maybe<&2, N.Far>, +t: N.Turn, +said: Ids(), +cs: S.Cells, +bs: Mm.Buffers, +l: Nat, h: In(rest, i, t, said, cs, bs, l)) -> In(Con{x, rest}, i, t, said, cs, bs, l):
  match h:
    case (+u, (a, b)):
      (u, (Inr{a}, b))

def in.if(z: Bool, +x: S.Task, +rest: Ts(), +i: Maybe<&2, N.Far>, +t: N.Turn, +said: Ids(), +cs: S.Cells, +bs: Mm.Buffers, +l: Nat, +ez: {S.Nats.has(S.Tasks.lanes([x]), l) == z : Bool}, h: {Bool.or(z, S.Nats.has(S.Tasks.lanes(rest), l)) == True{} : Bool}, a: N.Task.now.far(i, t, 0n, said, cs, bs, x), f: S.Yes(S.Nats.has(S.Tasks.lanes(rest), l)) -> In(rest, i, t, said, cs, bs, l)) -> In(Con{x, rest}, i, t, said, cs, bs, l):
  match z:
    case True{}:
      (x, (Inl{{==}}, (ez, a)))
    case False{}:
      in.rest(x, rest, i, t, said, cs, bs, l, f(h))

def find(ts: Ts(), +i: Maybe<&2, N.Far>, +t: N.Turn, +said: Ids(), +cs: S.Cells, +bs: Mm.Buffers, +l: Nat, h: S.Yes(S.Nats.has(S.Tasks.lanes(ts), l)), a: N.Tasks.now.far(i, ts, t, 0n, said, cs, bs)) -> In(ts, i, t, said, cs, bs, l):
  match ts h a:
    case Nil{} h _:
      K.ff(In(Nil{}, i, t, said, cs, bs, l), h)
    case Con{+x, +rest} +h Tuple{b, +more}:
      in.if(S.Nats.has(S.Tasks.lanes([x]), l), x, rest, i, t, said, cs, bs, l, {==}, (%Lh.one(x, rest, l) : {_ == True{} : Bool}; h), b, g => find(rest, i, t, said, cs, bs, l, g, more))

# What it does
# ------------

def Works(+i: Maybe<&2, N.Far>, +g: N.Prog, +e: U32, +said: Ids(), +cs: S.Cells, +bs: Mm.Buffers, +z: S.Task) -> Data:
  Hp.Ex(S.Own, w => Hp.Ex(Ss.Call, c => Hp.Ex(List<&2, S.Entry>, es => Gc.And({z == S.Task{Some{w}, S.Hand.runs{0n}, S.Point.call{c}, es} : S.Task}, N.Task.goes.far(i, g, e, said, cs, bs, S.Task{Some{w}, S.Hand.runs{0n}, S.Point.call{c}, es})))))

def Due(+t: N.Turn, +cs: S.Cells, +bs: Mm.Buffers, +z: S.Task) -> Data:
  Hp.Ex(Nat, id => Hp.Ex(S.Offer, o => Hp.Ex(S.Frames(), fs => Gc.And({z == S.Task.new(id, o, fs, 0n) : S.Task}, N.Task.due(t, 0n, cs, bs, S.Task.new(id, o, fs, 0n))))))

def Leaves(+g: N.Prog, +b: U32, +e: U32, +said: Ids(), +cs: S.Cells, +bs: Mm.Buffers, +z: S.Task) -> Data:
  Hp.Ex(Maybe<&2, S.Own>, own => Hp.Ex(Nat, id => Hp.Ex(S.Offer, o => Hp.Ex(Nc.Beside, q => Hp.Ex(S.Frames(), fs => Hp.Ex(List<&2, S.Entry>, es =>
    Gc.And({z == S.Task{own, S.Hand.leaves{0n}, S.Point.waits{id, o, q, fs}, es} : S.Task}, N.Task.leaves(g, b, e, said, cs, bs, S.Task{own, S.Hand.leaves{0n}, S.Point.waits{id, o, q, fs}, es}))))))))

def Does(+i: Maybe<&2, N.Far>, t: N.Turn, +said: Ids(), +cs: S.Cells, +bs: Mm.Buffers, +z: S.Task) -> Data:
  match t:
    case N.Turn{+g, +q, +s, +r, +e, +w}:
      Gc.Alt(Works(i, g, e, said, cs, bs, z), Gc.Alt(Due(N.Turn{g, q, s, r, e, w}, cs, bs, z), Gc.Alt(Leaves(g, r, e, said, cs, bs, z), Leaves(g, N.Other(r), e, said, cs, bs, z))))

def zero(+m: Nat, h: {S.Nats.has([m], 0n) == True{} : Bool}) -> {0n == m : Nat}:
  Lh.own.lane(0n, m, h)

def works(+i: Maybe<&2, N.Far>, +t: N.Turn, +g: N.Prog, +r: U32, +e: U32, +said: Ids(), +cs: S.Cells, +bs: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), no: Ap.Place(bs, N.Prog.two(g)), +z: S.Task, u: S.Task, +ez: {z == u : S.Task}, h: {S.Nats.has(S.Tasks.lanes([u]), 0n) == True{} : Bool}, a: N.Task.goes.far(i, g, e, said, cs, bs, u)) -> Works(i, g, e, said, cs, bs, z):
  match u ez h a:
    case S.Task{None{}, S.Hand.runs{+m}, S.Point.call{+c}, +es} +ez +h Tuple{_, Tuple{+v, Tuple{+vw, Tuple{_, Tuple{Tuple{_, Tuple{+pl, _}}, _}}}}}:
      Empty.absurd(Works(i, g, e, said, cs, bs, z), no(Aw.seen(N.Prog.two(g), bs, v, 119n, G.At.park(), 0, sm, (%Equal.sym(Nat, 0n, m, zero(m, h)) : S.View.of(bs, _, N.Prog.two(g), v); vw), {==}, pl)))
    case S.Task{Some{+w}, S.Hand.runs{+m}, S.Point.call{+c}, +es} +ez +h +a:
      (w, (c, (es, ((%Equal.sym(Nat, 0n, m, zero(m, h)) : {z == S.Task{Some{w}, S.Hand.runs{_}, S.Point.call{c}, es} : S.Task}; ez), (%Equal.sym(Nat, 0n, m, zero(m, h)) : N.Task.goes.far(i, g, e, said, cs, bs, S.Task{Some{w}, S.Hand.runs{_}, S.Point.call{c}, es}); a)))))
    case S.Task{_, S.Hand.runs{_}, S.Point.waits{_, _, _, _}, _} _ _ a:
      Empty.absurd(Works(i, g, e, said, cs, bs, z), a)
    case S.Task{_, S.Hand.parks{}, _, _} _ _ a:
      Empty.absurd(Works(i, g, e, said, cs, bs, z), a)
    case S.Task{_, S.Hand.leaves{_}, _, _} _ _ a:
      Empty.absurd(Works(i, g, e, said, cs, bs, z), a)
    case S.Task{_, S.Hand.left{}, _, _} _ _ a:
      Empty.absurd(Works(i, g, e, said, cs, bs, z), a)

def due.at(+t: N.Turn, +cs: S.Cells, +bs: Mm.Buffers, +z: S.Task, +id: Nat, +o: S.Offer, +fs: S.Frames(), +p: S.Point, +es: List<&2, S.Entry>, +ez: {z == S.Task{Some{S.Own{id, o, fs}}, S.Hand.runs{0n}, p, es} : S.Task}, +en: {S.Task{Some{S.Own{id, o, fs}}, S.Hand.runs{0n}, p, es} == S.Task.new(id, o, fs, 0n) : S.Task}, a: N.Task.due(t, 0n, cs, bs, S.Task{Some{S.Own{id, o, fs}}, S.Hand.runs{0n}, p, es})) -> Due(t, cs, bs, z):
  (id, (o, (fs, (Equal.trans(S.Task, z, S.Task{Some{S.Own{id, o, fs}}, S.Hand.runs{0n}, p, es}, S.Task.new(id, o, fs, 0n), ez, en), (%en : N.Task.due(t, 0n, cs, bs, _); a)))))

def due(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +cs: S.Cells, +bs: Mm.Buffers, +z: S.Task, u: S.Task, +ez: {z == u : S.Task}, h: {S.Nats.has(S.Tasks.lanes([u]), 0n) == True{} : Bool}, a: N.Task.due(N.Turn{g, q, s, r, e, w}, 0n, cs, bs, u)) -> Due(N.Turn{g, q, s, r, e, w}, cs, bs, z):
  match u ez h a:
    case S.Task{Some{S.Own{+id, +o, +fs}}, S.Hand.runs{0n}, +p, +es} +ez +h Tuple{+a, Tuple{+en, +b}}:
      due.at(N.Turn{g, q, s, r, e, w}, cs, bs, z, id, o, fs, p, es, ez, en, (a, (en, b)))
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.runs{1n+(+m)}, _, _} _ h _:
      K.ff(Due(N.Turn{g, q, s, r, e, w}, cs, bs, z), h)
    case S.Task{None{}, _, _, _} _ _ a:
      Empty.absurd(Due(N.Turn{g, q, s, r, e, w}, cs, bs, z), a)
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.parks{}, _, _} _ _ a:
      Empty.absurd(Due(N.Turn{g, q, s, r, e, w}, cs, bs, z), a)
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.leaves{_}, _, _} _ _ a:
      Empty.absurd(Due(N.Turn{g, q, s, r, e, w}, cs, bs, z), a)
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.left{}, _, _} _ _ a:
      Empty.absurd(Due(N.Turn{g, q, s, r, e, w}, cs, bs, z), a)

def leaves(+g: N.Prog, +b: U32, +e: U32, +said: Ids(), +cs: S.Cells, +bs: Mm.Buffers, +z: S.Task, u: S.Task, +ez: {z == u : S.Task}, h: {S.Nats.has(S.Tasks.lanes([u]), 0n) == True{} : Bool}, a: N.Task.leaves(g, b, e, said, cs, bs, u)) -> Leaves(g, b, e, said, cs, bs, z):
  match u ez h a:
    case S.Task{+own, S.Hand.leaves{+m}, S.Point.waits{+id, +o, +q, +fs}, +es} +ez +h +a:
      (own, (id, (o, (q, (fs, (es, ((%Equal.sym(Nat, 0n, m, zero(m, h)) : {z == S.Task{own, S.Hand.leaves{_}, S.Point.waits{id, o, q, fs}, es} : S.Task}; ez), (%Equal.sym(Nat, 0n, m, zero(m, h)) : N.Task.leaves(g, b, e, said, cs, bs, S.Task{own, S.Hand.leaves{_}, S.Point.waits{id, o, q, fs}, es}); a))))))))
    case S.Task{_, S.Hand.leaves{_}, S.Point.call{_}, _} _ _ a:
      Empty.absurd(Leaves(g, b, e, said, cs, bs, z), a)
    case S.Task{_, S.Hand.runs{_}, _, _} _ _ a:
      Empty.absurd(Leaves(g, b, e, said, cs, bs, z), a)
    case S.Task{_, S.Hand.parks{}, _, _} _ _ a:
      Empty.absurd(Leaves(g, b, e, said, cs, bs, z), a)
    case S.Task{_, S.Hand.left{}, _, _} _ _ a:
      Empty.absurd(Leaves(g, b, e, said, cs, bs, z), a)

def left(+r: U32, +cs: S.Cells, +bs: Mm.Buffers, u: S.Task, h: {S.Nats.has(S.Tasks.lanes([u]), 0n) == True{} : Bool}, a: N.Task.left(r, cs, bs, u)) -> Empty:
  match u h a:
    case S.Task{_, S.Hand.left{}, _, _} h _:
      K.ff(Empty, h)
    case S.Task{_, S.Hand.runs{_}, _, _} _ a:
      a
    case S.Task{_, S.Hand.parks{}, _, _} _ a:
      a
    case S.Task{_, S.Hand.leaves{_}, _, _} _ a:
      a

def parks(+g: N.Prog, +said: Ids(), +cs: S.Cells, +bs: Mm.Buffers, u: S.Task, h: {S.Nats.has(S.Tasks.lanes([u]), 0n) == True{} : Bool}, a: N.Task.parks(g, said, cs, bs, u)) -> Empty:
  match u h a:
    case S.Task{_, S.Hand.parks{}, _, _} h _:
      K.ff(Empty, h)
    case S.Task{None{}, S.Hand.runs{_}, _, _} _ a:
      a
    case S.Task{Some{_}, S.Hand.runs{_}, _, _} _ a:
      a
    case S.Task{None{}, S.Hand.left{}, _, _} _ a:
      a
    case S.Task{Some{_}, S.Hand.left{}, _, _} _ a:
      a
    case S.Task{None{}, S.Hand.leaves{_}, _, _} _ a:
      a
    case S.Task{Some{_}, S.Hand.leaves{_}, _, _} _ a:
      a

# LEMMA. One task
def does(+i: Maybe<&2, N.Far>, t: N.Turn, +said: Ids(), +cs: S.Cells, +bs: Mm.Buffers, +sm: Sw.Small(N.Turn.two(t)), no: Ap.Place(bs, N.Turn.two(t)), +u: S.Task, h: {S.Nats.has(S.Tasks.lanes([u]), 0n) == True{} : Bool}, a: N.Task.now.far(i, t, 0n, said, cs, bs, u)) -> Does(i, t, said, cs, bs, u):
  match t sm no a:
    case N.Turn{+g, +q, +s, +r, +e, +w} +sm no Inl{a}:
      Inl{works(i, N.Turn{g, q, s, r, e, w}, g, r, e, said, cs, bs, sm, no, u, u, {==}, h, a)}
    case N.Turn{+g, +q, +s, +r, +e, +w} +sm no Inr{Inl{a}}:
      Inr{Inl{due(g, q, s, r, e, w, cs, bs, u, u, {==}, h, a)}}
    case N.Turn{+g, +q, +s, +r, +e, +w} +sm no Inr{Inr{Inl{a}}}:
      Inr{Inr{Inl{leaves(g, r, e, said, cs, bs, u, u, {==}, h, a)}}}
    case N.Turn{+g, +q, +s, +r, +e, +w} +sm no Inr{Inr{Inr{Inl{a}}}}:
      Inr{Inr{Inr{leaves(g, N.Other(r), e, said, cs, bs, u, u, {==}, h, a)}}}
    case N.Turn{+g, +q, +s, +r, +e, +w} +sm no Inr{Inr{Inr{Inr{Inl{Tuple{a, _}}}}}}:
      Empty.absurd(Does(i, N.Turn{g, q, s, r, e, w}, said, cs, bs, u), left(r, cs, bs, u, h, a))
    case N.Turn{+g, +q, +s, +r, +e, +w} +sm no Inr{Inr{Inr{Inr{Inr{a}}}}}:
      Empty.absurd(Does(i, N.Turn{g, q, s, r, e, w}, said, cs, bs, u), parks(g, said, cs, bs, u, h, a))

# The lane
# --------

def Busy(+ts: Ts(), +i: Maybe<&2, N.Far>, +t: N.Turn, +said: Ids(), +cs: S.Cells, +bs: Mm.Buffers) -> Data:
  Hp.Ex(S.Task, u => Gc.And(N.Task.in(ts, u), Does(i, t, said, cs, bs, u)))

def busy(+ts: Ts(), +i: Maybe<&2, N.Far>, +t: N.Turn, +said: Ids(), +cs: S.Cells, +bs: Mm.Buffers, +sm: Sw.Small(N.Turn.two(t)), no: Ap.Place(bs, N.Turn.two(t)), h: In(ts, i, t, said, cs, bs, 0n)) -> Busy(ts, i, t, said, cs, bs):
  match h:
    case (+u, (a, (b, c))):
      (u, (a, does(i, t, said, cs, bs, sm, no, u, b, c)))

# it has no task
def Idle(+ts: Ts(), +two: Nat, +bs: Mm.Buffers) -> Data:
  Gc.And({S.Nats.has(S.Tasks.lanes(ts), 0n) == False{} : Bool}, Gc.And(S.Link.is(bs, two, 17, 0), Gc.And(S.Link.is(bs, two, 44, 0), S.Link.is(bs, two, 45, 0))))

def which.if(z: Bool, +ts: Ts(), +i: Maybe<&2, N.Far>, +t: N.Turn, +said: Ids(), +cs: S.Cells, +bs: Mm.Buffers, +sm: Sw.Small(N.Turn.two(t)), no: Ap.Place(bs, N.Turn.two(t)), +ez: {S.Nats.has(S.Tasks.lanes(ts), 0n) == z : Bool}, d: Gc.Alt(S.Yes(z), Gc.And(S.Link.is(bs, N.Turn.two(t), 17, 0), Gc.And(S.Link.is(bs, N.Turn.two(t), 44, 0), S.Link.is(bs, N.Turn.two(t), 45, 0)))), a: N.Tasks.now.far(i, ts, t, 0n, said, cs, bs)) ->
    Gc.Alt(Idle(ts, N.Turn.two(t), bs), Busy(ts, i, t, said, cs, bs)):
  match z d:
    case True{} _:
      Inr{busy(ts, i, t, said, cs, bs, sm, no, find(ts, i, t, said, cs, bs, 0n, ez, a))}
    case False{} Inl{h}:
      K.ff(Gc.Alt(Idle(ts, N.Turn.two(t), bs), Busy(ts, i, t, said, cs, bs)), h)
    case False{} Inr{h}:
      Inl{(ez, h)}

def idle(+g: N.Prog, +ts: Ts(), +cs: S.Cells, +bs: Mm.Buffers, h: N.Root.idle(g, ts, cs, bs)) -> Gc.Alt(S.Yes(S.Nats.has(S.Tasks.lanes(ts), 0n)), Gc.And(S.Link.is(bs, N.Prog.two(g), 17, 0), Gc.And(S.Link.is(bs, N.Prog.two(g), 44, 0), S.Link.is(bs, N.Prog.two(g), 45, 0)))):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Tuple{a, _}}:
      Inr{a}

# LEMMA
def which(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +ts: Ts(), +said: Ids(), +cs: S.Cells, +bs: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), no: Ap.Place(bs, N.Prog.two(g)), d: N.Root.idle(g, ts, cs, bs), a: N.Tasks.now.far(i, ts, N.Turn{g, q, s, r, e, w}, 0n, said, cs, bs)) -> Gc.Alt(Idle(ts, N.Prog.two(g), bs), Busy(ts, i, N.Turn{g, q, s, r, e, w}, said, cs, bs)):
  which.if(S.Nats.has(S.Tasks.lanes(ts), 0n), ts, i, N.Turn{g, q, s, r, e, w}, said, cs, bs, sm, no, {==}, idle(g, ts, cs, bs, d), a)
