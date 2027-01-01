# The state of a lane with more offers
# ====================================
#
# When a lane shows its calls, its task has more offers than before: ds, with new records. Each clause of ./lanes_now.bend that speaks of the numbers of a lane is so for the old ones (./lanes_rest_join.bend) and for the new ones.
# To say both at once there is one more task in the list, in the hand of the same lane, that has the new offers alone (Fake). fewer of ./lanes_joins_on.bend goes from there to the task that has all of them.
#
#   more   LEMMA

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rest_others.bend as Ot
import ./lanes_rest_whole.bend as Wh
import ./lanes_rest_join.bend as Rj
import ./lanes_fewer.bend as Fw
import ./lanes_fewer_state.bend as Fs
import ./lanes_sole.bend as Ec

def Far() -> Data:
  Maybe<&2, N.Far>

def Es() -> Data:
  List<&2, S.Entry>

def Ns() -> Data:
  List<&2, Nat>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def On(+xs: Ns(), +ys: Ns()) -> Ns():
  List.append(&2, Nat, xs, ys)

def Idle() -> S.Point:
  S.Point.call{Ss.Call.eval{Fl.Val.opq{}, Nil{}}}

def Fake(+l: Nat, +ds: Es(), +ts: Re.Tasks()) -> Re.Tasks():
  Con{S.Task{None{}, S.Hand.runs{l}, Idle(), ds}, ts}

def fake.if(b: Bool, +x: S.Task, +r: Re.Tasks(), e: {b == True{} : Bool}) -> {r == Bool.pick(Re.Tasks(), Bool.not(Bool.or(b, False{})), Con{x, r}, r) : Re.Tasks()}:
  match b:
    case True{}:
      {==}
    case False{}:
      K.ff({r == Con{x, r} : Re.Tasks()}, e)

def fake.but(+l: Nat, +ds: Es(), +ts: Re.Tasks()) -> Wh.Buts(ts, Fake(l, ds, ts), l):
  fake.if(Nat.is_eq(l, l), S.Task{None{}, S.Hand.runs{l}, Idle(), ds}, Re.Tasks.but(ts, l), K.eq.refl(l))

# The new numbers are not among the old notes
# -------------------------------------------

def Starts(ps: Re.Spots()) -> Ns():
  match ps:
    case Nil{}:
      Nil{}
    case Con{Gc.Spot{a, _}, rest}:
      Con{a, Starts(rest)}

def Old(ds: Ns(), +notes: Re.Spots()) -> Data:
  match ds:
    case Nil{}:
      Unit
    case Con{+d, rest}:
      Gc.And(Fw.No(Starts(notes), d), Old(rest, notes))

def starts(ps: Re.Spots(), +id: Nat, +n: Nat, h: Gc.Spots.has(ps, id, n)) -> Yes(S.Nats.has(Starts(ps), id)):
  match ps h:
    case Nil{} h:
      Empty.absurd(Yes(False{}), h)
    case Con{Gc.Spot{+b, +m}, +rest} Inl{Tuple{e, _}}:
      %Equal.sym(Nat, b, id, e) : Yes(Bool.or(Nat.is_eq(id, _), S.Nats.has(Starts(rest), id)))
      %Equal.sym(Bool, Nat.is_eq(id, id), True{}, K.eq.refl(id)) : Yes(Bool.or(_, S.Nats.has(Starts(rest), id)))
      {==}
    case Con{Gc.Spot{+b, +m}, +rest} Inr{r}:
      Fw.or.right(Nat.is_eq(id, b), S.Nats.has(Starts(rest), id), starts(rest, id, n, r))

def clash(b: Bool, -A: Data, y: Yes(b), n: Yes(Bool.not(b))) -> A:
  match b:
    case True{}:
      K.ff(A, n)
    case False{}:
      K.ff(A, y)

def not.at(q: Bool, +id: Nat, +d: Nat, +more: Bool, +ss: Ns(), +e: {Nat.is_eq(id, d) == q : Bool}, n: Fw.No(ss, d), +y: Yes(S.Nats.has(ss, id)), r: Yes(Bool.not(more))) -> Yes(Bool.not(Bool.or(q, more))):
  match q:
    case True{}:
      clash(S.Nats.has(ss, d), {False{} == True{} : Bool}, (%K.eq.nat(id, d, e) : Yes(S.Nats.has(ss, _)); y), n)
    case False{}:
      r

def old.not(ds: Ns(), +notes: Re.Spots(), +id: Nat, +y: Yes(S.Nats.has(Starts(notes), id)), h: Old(ds, notes)) -> Fw.No(ds, id):
  match ds h:
    case Nil{} _:
      {==}
    case Con{+d, +rest} Tuple{a, r}:
      not.at(Nat.is_eq(id, d), id, d, S.Nats.has(rest, id), Starts(notes), {==}, a, y, old.not(rest, notes, id, y, r))

def nor(p: Bool, +m: Bool, +k: Bool, h: Yes(Bool.not(Bool.or(p, m))), f: Yes(Bool.not(m)) -> Yes(Bool.not(k))) -> Yes(Bool.not(Bool.or(p, k))):
  match p:
    case True{}:
      h
    case False{}:
      f(h)

def no.on(xs: Ns(), +ys: Ns(), +id: Nat, a: Fw.No(xs, id), +b: Fw.No(ys, id)) -> Fw.No(On(xs, ys), id):
  match xs:
    case Nil{}:
      b
    case Con{+x, +rest}:
      nor(Nat.is_eq(id, x), S.Nats.has(rest, id), S.Nats.has(On(rest, ys), id), a, g => no.on(rest, ys, id, g, b))

# What the other lanes say
# ------------------------

def Olds(+ds: Es(), +notes: Re.Spots()) -> Data:
  Gc.And(Old(S.Entries.ids(ds), notes), Old(S.Entries.open(ds), notes))

def tells(+l: Nat, +ds: Es(), +ts: Re.Tasks(), +t: N.Turn, +o: Nat, +bs: Mm.Buffers, +said: Ns(), +id: Nat, +x: U32, a: Fw.No(S.Entries.ids(ds), id), b: Fw.No(S.Entries.open(ds), id), h: Gc.Alt(Fw.Said.first(t, o, bs, ts, said, id, x), Fw.Said.next(ts, said, id, x))) ->
  Gc.Alt(Fw.Said.first(t, o, bs, Fake(l, ds, ts), said, id, x), Fw.Said.next(Fake(l, ds, ts), said, id, x)):
  match h:
    case Inl{Tuple{e, Inl{n}}}:
      Inl{(e, Inl{no.on(S.Entries.open(ds), N.Tasks.open(ts), id, b, n)})}
    case Inl{Tuple{e, Inr{k}}}:
      Inl{(e, Inr{k})}
    case Inr{Tuple{k, Inl{s}}}:
      Inr{(k, Inl{s})}
    case Inr{Tuple{k, Inr{n}}}:
      Inr{(k, Inr{no.on(S.Entries.ids(ds), S.Tasks.wants(ts), id, a, n)})}

def echo(+l: Nat, +ds: Es(), +ts: Re.Tasks(), +t: N.Turn, +o: Nat, +two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +notes: Re.Spots(), +said: Ns(), od: Olds(ds, notes), h: N.Echo.now(t, o, two, v, bs, notes, ts, said)) -> N.Echo.now(t, o, two, v, bs, notes, Fake(l, ds, ts), said):
  match od h:
    case _ Inl{a}:
      Inl{a}
    case Tuple{o1, o2} Inr{Tuple{+id, Tuple{+i, Tuple{+x, Tuple{a, Tuple{b, Tuple{c, Tuple{+d, Tuple{n, e}}}}}}}}}:
      +y = starts(notes, id, S.Record.words(), d)
      Inr{(id, (i, (x, (a, (b, (c, (d, (n, tells(l, ds, ts, t, o, bs, said, id, x, old.not(S.Entries.ids(ds), notes, id, y, o1), old.not(S.Entries.open(ds), notes, id, y, o2), e)))))))))}

def free(+l: Nat, +ds: Es(), +ts: Re.Tasks(), +two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +notes: Re.Spots(), +said: Ns(), od: Olds(ds, notes), h: N.Lane.free(two, v, bs, notes, S.Tasks.owns(ts), S.Tasks.wants(ts), said)) -> N.Lane.free(two, v, bs, notes, S.Tasks.owns(ts), S.Tasks.wants(Fake(l, ds, ts)), said):
  match od h:
    case _ Inl{a}:
      Inl{a}
    case Tuple{o1, _} Inr{Tuple{a, Tuple{b, Tuple{+id, Tuple{+k, Tuple{c, Tuple{d, Tuple{e, Tuple{+g, Tuple{n, r}}}}}}}}}}:
      Inr{(a, (b, (id, (k, (c, (d, (e, (g, (no.on(S.Entries.ids(ds), S.Tasks.wants(ts), id, old.not(S.Entries.ids(ds), notes, id, starts(notes, id, S.Record.words(), g), o1), n), r)))))))))}

def busy.free(+b: Bool, +l: Nat, +ds: Es(), +ts: Re.Tasks(), +two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +notes: Re.Spots(), +said: Ns(), od: Olds(ds, notes), h: Gc.Alt(S.Yes(b), N.Lane.free(two, v, bs, notes, S.Tasks.owns(ts), S.Tasks.wants(ts), said))) -> Gc.Alt(S.Yes(b), N.Lane.free(two, v, bs, notes, S.Tasks.owns(ts), S.Tasks.wants(Fake(l, ds, ts)), said)):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{a}:
      Inr{free(l, ds, ts, two, v, bs, notes, said, od, a)}

def lane(+l: Nat, +ds: Es(), +ts: Re.Tasks(), +i: Nat, +ne: No(Nat.is_eq(1n+i, l)), +t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +said: Ns(), +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32, +od: Olds(ds, N.Cells.notes(cs)), h: Re.Own.lane(t, g, e, o, ts, said, cs, bs, p, n, c, i)) -> Re.Own.lane(t, g, e, o, Fake(l, ds, ts), said, cs, bs, p, n, c, i):
  match h:
    case Tuple{+v, Tuple{a, Inl{b}}}:
      (v, (a, Inl{b}))
    case Tuple{+v, Tuple{a, Inr{Tuple{b, Tuple{f, Tuple{ec, Tuple{fr, k}}}}}}}:
      +two = N.Prog.two(g)
      +u = Fake(l, ds, ts)
      (v, (a, Inr{(b, (f, (echo(l, ds, ts, t, o, two, v, bs, N.Cells.notes(cs), said, od, ec),
        (%Equal.sym(Bool, Nat.is_eq(1n+i, l), False{}, ne) : Gc.And(Gc.Alt(S.Yes(Bool.or(_, S.Nats.has(S.Tasks.lanes(ts), 1n+i))), N.Lane.free(two, v, bs, N.Cells.notes(cs), S.Tasks.owns(ts), S.Tasks.wants(u), said)), N.Piece.now(g, e, i, cs, bs, v, p, n, c, Bool.or(_, S.Nats.has(S.Tasks.lanes(ts), 1n+i))));
          (busy.free(S.Nats.has(S.Tasks.lanes(ts), 1n+i), l, ds, ts, two, v, bs, N.Cells.notes(cs), said, od, fr), k)))))}))

def lane.if(b: Bool, +l: Nat, +ds: Es(), +ts: Re.Tasks(), +i: Nat, +q: {Nat.is_eq(1n+i, l) == b : Bool}, +t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +said: Ns(), +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32, +od: Olds(ds, N.Cells.notes(cs)), h: Gc.Alt({1n+i == l : Nat}, Re.Own.lane(t, g, e, o, ts, said, cs, bs, p, n, c, i))) ->
  Gc.Alt({1n+i == l : Nat}, Re.Own.lane(t, g, e, o, Fake(l, ds, ts), said, cs, bs, p, n, c, i)):
  match b h:
    case True{} _:
      Inl{K.eq.nat(1n+i, l, q)}
    case False{} Inl{x}:
      Inl{x}
    case False{} Inr{x}:
      Inr{lane(l, ds, ts, i, q, t, g, e, o, said, cs, bs, p, n, c, od, x)}

def lanes(k: Nat, +l: Nat, +ds: Es(), +ts: Re.Tasks(), +t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +said: Ns(), +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32, +od: Olds(ds, N.Cells.notes(cs)), h: Re.Lanes.but(k, l, t, g, e, o, ts, said, cs, bs, p, n, c)) -> Re.Lanes.but(k, l, t, g, e, o, Fake(l, ds, ts), said, cs, bs, p, n, c):
  match k h:
    case 0n _:
      Unit{}
    case 1n++i Tuple{a, r}:
      (lane.if(Nat.is_eq(1n+i, l), l, ds, ts, i, {==}, t, g, e, o, said, cs, bs, p, n, c, od, a), lanes(i, l, ds, ts, t, g, e, o, said, cs, bs, p, n, c, od, r))

def echo.old(l: Nat, +ds: Es(), +ts: Re.Tasks(), +t: N.Turn, +two: Nat, +bs: Mm.Buffers, +notes: Re.Spots(), +said: Ns(), od: Olds(ds, notes), h: Al.Not.first(l, N.Echo.now(t, 1n+l, two, bs, bs, notes, ts, said))) -> Al.Not.first(l, N.Echo.now(t, 1n+l, two, bs, bs, notes, Fake(l, ds, ts), said)):
  match l h:
    case 0n _:
      Unit{}
    case 1n++i h:
      echo(1n+i, ds, ts, t, 2n+i, two, bs, bs, notes, said, od, h)

# What the records say
# --------------------

# of the new ones
def Recs(+ds: Es(), +ts: Re.Tasks(), +said: Ns(), +t: N.Turn, +l: Nat, +cs: S.Cells, +bs: Mm.Buffers) -> Data:
  +ids = S.Entries.ids(ds)
  +os = S.Entries.open(ds)
  Gc.And(Gc.And(N.Records.quiet(ids, said, bs), N.Noted(ids, N.Cells.notes(cs))), Gc.And(N.Opens.now(os, t, 1n+l, On(S.Tasks.owns(ts), said), bs), Gc.And(N.Flags.now(os, N.Tasks.lefts(ts), bs), N.Fresh.now(os, t, 1n+l, S.Tasks.owns(ts), bs))))

def quiet.on(xs: Ns(), +ys: Ns(), +vs: Ns(), +bs: Mm.Buffers, a: N.Records.quiet(xs, vs, bs), b: N.Records.quiet(ys, vs, bs)) -> N.Records.quiet(On(xs, ys), vs, bs):
  match xs a:
    case Nil{} _:
      b
    case Con{+x, +rest} Tuple{h, r}:
      (h, quiet.on(rest, ys, vs, bs, r, b))

def noted.on(xs: Ns(), +ys: Ns(), +notes: Re.Spots(), a: N.Noted(xs, notes), b: N.Noted(ys, notes)) -> N.Noted(On(xs, ys), notes):
  match xs a:
    case Nil{} _:
      b
    case Con{+x, +rest} Tuple{h, r}:
      (h, noted.on(rest, ys, notes, r, b))

def opens.on(xs: Ns(), +ys: Ns(), +t: N.Turn, +o: Nat, +owns: Ns(), +bs: Mm.Buffers, a: N.Opens.now(xs, t, o, owns, bs), b: N.Opens.now(ys, t, o, owns, bs)) -> N.Opens.now(On(xs, ys), t, o, owns, bs):
  match xs a:
    case Nil{} _:
      b
    case Con{+x, +rest} Tuple{h, r}:
      (h, opens.on(rest, ys, t, o, owns, bs, r, b))

def flags.on(xs: Ns(), +ys: Ns(), +vs: Ns(), +bs: Mm.Buffers, a: N.Flags.now(xs, vs, bs), b: N.Flags.now(ys, vs, bs)) -> N.Flags.now(On(xs, ys), vs, bs):
  match xs a:
    case Nil{} _:
      b
    case Con{+x, +rest} Tuple{h, r}:
      (h, flags.on(rest, ys, vs, bs, r, b))

def fresh.on(xs: Ns(), +ys: Ns(), +t: N.Turn, +o: Nat, +owns: Ns(), +bs: Mm.Buffers, a: N.Fresh.now(xs, t, o, owns, bs), b: N.Fresh.now(ys, t, o, owns, bs)) -> N.Fresh.now(On(xs, ys), t, o, owns, bs):
  match xs a:
    case Nil{} _:
      b
    case Con{+x, +rest} Tuple{h, r}:
      (h, fresh.on(rest, ys, t, o, owns, bs, r, b))

# the new ones in the middle
def among(+as: Ns(), +ds: Ns(), +bs: Ns()) -> Fw.Fewer(On(as, On(ds, bs)), On(ds, On(as, bs))):
  Fw.app(as, On(ds, bs), On(ds, On(as, bs)), Fw.behind(ds, as, On(as, bs), Fw.ahead(as, as, bs, Fw.self(as))), Fw.both(ds, ds, bs, On(as, bs), Fw.self(ds), Fw.behind(as, bs, bs, Fw.self(bs))))

def among.two(+as: Ns(), +ds: Ns(), +bs: Ns(), +vs: Ns()) -> Fw.Fewer(On(as, On(On(ds, bs), vs)), On(ds, On(as, On(bs, vs)))):
  +z = On(ds, On(as, On(bs, vs)))
  Fw.app(as, On(On(ds, bs), vs), z, Fw.behind(ds, as, On(as, On(bs, vs)), Fw.ahead(as, as, On(bs, vs), Fw.self(as))),
    Fw.app(On(ds, bs), vs, z, Fw.both(ds, ds, bs, On(as, On(bs, vs)), Fw.self(ds), Fw.behind(as, bs, On(bs, vs), Fw.ahead(bs, bs, vs, Fw.self(bs)))), Fw.behind(ds, vs, On(as, On(bs, vs)), Fw.behind(as, vs, On(bs, vs), Fw.behind(bs, vs, vs, Fw.self(vs))))))

def records(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +ds: Es(), +ts: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +bs: Mm.Buffers, nw: Recs(ds, ts, S.Said.ids(ss), N.Turn{g, q, s, r, e, wd}, l, cs, bs), h: Fs.Records.but(N.Turn{g, q, s, r, e, wd}, l, S.All{ts, ss, ck}, cs, bs)) ->
  Fs.Records.but(N.Turn{g, q, s, r, e, wd}, l, S.All{Fake(l, ds, ts), ss, ck}, cs, bs):
  match nw h:
    case Tuple{Tuple{n1, n2}, Tuple{n3, Tuple{n4, n5}}} Tuple{sa, Tuple{Tuple{a, b}, Tuple{c, Tuple{d, f}}}}:
      +t = {N.Turn{g, q, s, r, e, wd} : N.Turn}
      +ids = S.Entries.ids(ds)
      +os = S.Entries.open(ds)
      +ow = S.Tasks.owns(ts)
      +wa = S.Tasks.wants(ts)
      +op = N.Tasks.open(ts)
      +sd = S.Said.ids(ss)
      (sa, ((quiet.on(ids, wa, sd, bs, n1, a), Fw.noted(On(ow, On(On(ids, wa), sd)), On(ids, On(ow, On(wa, sd))), N.Cells.notes(cs), among.two(ow, ids, wa, sd), noted.on(ids, On(ow, On(wa, sd)), N.Cells.notes(cs), n2, b))),
        (opens.on(os, op, t, 1n+l, On(ow, sd), bs, n3, c), (Fw.flags(On(ow, On(os, op)), On(os, On(ow, op)), N.Tasks.lefts(ts), bs, among(ow, os, op), flags.on(os, On(ow, op), N.Tasks.lefts(ts), bs, n4, d)),
          Fw.freshes(On(ow, On(os, op)), On(os, On(ow, op)), t, 1n+l, ow, ow, bs, among(ow, os, op), Fw.self(ow), fresh.on(os, On(ow, op), t, 1n+l, ow, bs, n5, f))))))

# The state
# ---------

def not.same(l: Nat, -P: Data, h: Al.Not.first(l, P)) -> Fs.Not.first(l, P):
  match l h:
    case 0n _:
      Unit{}
    case 1n+_ h:
      h

def not.fst(l: Nat, -P: Data, -Q: Data, h: Al.Not.first(l, Gc.And(P, Q))) -> Fs.Not.first(l, P):
  match l h:
    case 0n _:
      Unit{}
    case 1n+_ Tuple{a, _}:
      a

def not.snd(l: Nat, -P: Data, -Q: Data, h: Al.Not.first(l, Gc.And(P, Q))) -> Fs.Not.first(l, Q):
  match l h:
    case 0n _:
      Unit{}
    case 1n+_ Tuple{_, b}:
      b

def join(+nr: Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +ds: Es(), +ts: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +w: Mm.Buffers, +p: U32, +k: U32, +c: U32, +y: Wh.Buts(ts, Fake(l, ds, ts), l), nw: Recs(ds, ts, S.Said.ids(ss), N.Turn{g, q, s, r, e, wd}, l, cs, w),
  ec: Gc.And(Al.Not.first(l, N.Echo.now(N.Turn{g, q, s, r, e, wd}, 1n+l, N.Prog.two(g), w, w, N.Cells.notes(cs), Fake(l, ds, ts), S.Said.ids(ss))), Ec.Sole(N.Lanes.most(), w, N.Prog.two(g), e)), la: Re.Lanes.but(Nat.sub(N.Lanes.most(), 1n), l, N.Turn{g, q, s, r, e, wd}, g, e, 1n+l, Fake(l, ds, ts), S.Said.ids(ss), cs, w, p, k, c),
  h: Gc.And(Al.Body.but(nr, N.Turn{g, q, s, r, e, wd}, l, S.All{ts, ss, ck}, cs, w, G.Mode.many(), p, k, c), Al.Reads(N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, ss, ck}, cs, w, G.Mode.many(), p, k, c))) ->
    Fs.But(nr, N.Turn{g, q, s, r, e, wd}, l, w0, S.All{Fake(l, ds, ts), ss, ck}, cs, w, G.Mode.many(), p, k, c):
  match ec h:
    case Tuple{ec, sl} Tuple{Tuple{Tuple{Tuple{c1, Tuple{c2, _}}, Tuple{tk, Tuple{sa, Tuple{rc, Tuple{_, _}}}}}, Tuple{Tuple{Tuple{b1, b2}, b3}, Tuple{Tuple{_, Tuple{_, Tuple{_, _}}}, Tuple{me, Tuple{Tuple{Tuple{ep, ro}, +fi}, Tuple{md, pi}}}}}}, Tuple{Tuple{x1, Tuple{x2, x3}}, x4}}:
      +t = {N.Turn{g, q, s, r, e, wd} : N.Turn}
      +us = Fake(l, ds, ts)
      ((c1, c2), ((%y : N.Tasks.now.far(nr, _, t, 1n+l, S.Said.ids(ss), cs, w); tk), (records(g, q, s, r, e, wd, l, ds, ts, ss, ck, cs, w, nw, (sa, rc)),
        (((not.same(l, N.Echo.now(t, 1n+l, N.Prog.two(g), w, w, N.Cells.notes(cs), us, S.Said.ids(ss)), ec), sl), la), (((Wh.boards(l, ts, us, l, K.le.refl(l), y, w, N.Prog.two(g), r, e, b1), b2), b3),
          (((Unit{}, me), ((((ep, ro)), (Fs.idle.old(ts, us, l, g, cs, w, y, not.fst(l, N.Root.idle(g, ts, cs, w), N.Echo.first(1n, w, N.Prog.two(g), r), fi)), not.snd(l, N.Root.idle(g, ts, cs, w), N.Echo.first(1n, w, N.Prog.two(g), r), fi))), (md, pi))),
            ((Fs.read(g, q, s, r, e, wd, l, w0, ts, us, w, y, x1), (Wh.deal(g, q, s, r, e, wd, l, w0, ts, us, cs, w, y, x2), x3)), x4)))))))
