# The jump of a lane that has fewer entries behind it
# ===================================================
#
# As ./lanes_behind_tasked.bend and the end of ./lanes_behind_ends.bend, when the task of the lane had the entries es0 and goes on with es, each of which it had or is new (Old of ./lanes_stay_kind.bend). LEMMAs tasked and goes.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/passes.bend as Pa
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_all.bend as Tl
import ./lanes_behind_count.bend as Bc
import ./lanes_behind_ends.bend as Be2
import ./lanes_behind_tasked.bend as Tk
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_lane_named.bend as Ln
import ./lanes_main.bend as M
import ./lanes_next_call.bend as Nc
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_stay_kind.bend as Sk

# the offer id is one of ks: so it is one of js, or new
def One(+js: Tk.Nats(), +cs: S.Cells, +id: Nat) -> Data:
  Gc.Alt(S.Yes(S.Nats.has(js, id)), S.Yes(S.Spots.miss(N.Cells.notes(cs), Gc.Spot{id, S.Record.words()})))

def Left(+js: Tk.Nats(), +cs: S.Cells, +id: Nat, +ks: Tk.Nats(), b: Bool) -> Data:
  match b:
    case True{}:
      One(js, cs, id)
    case False{}:
      S.Yes(S.Nats.has(ks, id))

def here(b: Bool, +js: Tk.Nats(), +cs: S.Cells, +id: Nat, +k: Nat, +ks: Tk.Nats(), +e: {Nat.is_eq(id, k) == b : Bool}, a: One(js, cs, k), h: S.Yes(Bool.or(b, S.Nats.has(ks, id)))) -> Left(js, cs, id, ks, b):
  match b:
    case True{}:
      %Equal.sym(Nat, id, k, K.eq.nat(id, k, e)) : One(js, cs, _)
      a
    case False{}:
      h

def rest.of(b: Bool, +js: Tk.Nats(), +cs: S.Cells, +id: Nat, +ks: Tk.Nats(), sb: Sk.Old(ks, js, cs), f: Left(js, cs, id, ks, b), go: Sk.Old(ks, js, cs) -> S.Yes(S.Nats.has(ks, id)) -> One(js, cs, id)) -> One(js, cs, id):
  match b:
    case True{}:
      f
    case False{}:
      go(sb, f)

def one(ks: Tk.Nats(), +js: Tk.Nats(), +cs: S.Cells, +id: Nat, sb: Sk.Old(ks, js, cs), h: S.Yes(S.Nats.has(ks, id))) -> One(js, cs, id):
  match ks sb:
    case Nil{} _:
      K.ff(One(js, cs, id), h)
    case Con{+k, +rest} Tuple{a, r}:
      rest.of(Nat.is_eq(id, k), js, cs, id, rest, r, here(Nat.is_eq(id, k), js, cs, id, k, rest, {==}, a, h), s => q => one(rest, js, cs, id, s, q))

def trans(ids: Tk.Nats(), +ks: Tk.Nats(), +js: Tk.Nats(), +cs: S.Cells, +ds: S.Cells, +e: {N.Cells.notes(ds) == N.Cells.notes(cs) : List<&2, Gc.Spot>}, +sb: Sk.Old(ks, js, cs), h: Sk.Old(ids, ks, ds)) -> Sk.Old(ids, js, cs):
  match ids h:
    case Nil{} _:
      Unit{}
    case Con{+id, rest} Tuple{Inl{a}, h}:
      (one(ks, js, cs, id, sb, a), trans(rest, ks, js, cs, ds, e, sb, h))
    case Con{+id, rest} Tuple{Inr{b}, h}:
      (Inr{(%e : S.Yes(S.Spots.miss(_, Gc.Spot{id, S.Record.words()})); b)}, trans(rest, ks, js, cs, ds, e, sb, h))

def own.at(+l: Nat, +own: Tk.Own(), +c: Ss.Call, +e: Ss.Call, +es0: Tk.Es(), +es: Tk.Es(), +xs: Tk.Ts(), +ys: Tk.Ts(), +x: S.Task, h: Gc.Alt({Nc.Runs(l, own, e, es) == x : S.Task}, Tk.Sides(xs, ys, x))) -> Gc.Alt({Tl.Task.hand(x) == S.Hand.runs{l} : S.Hand}, Sk.Has(Tk.At(xs, Nc.Runs(l, own, c, es0), ys), x)):
  match h:
    case Inl{q}:
      Inl{Equal.cong(S.Task, S.Hand, t => Tl.Task.hand(t), x, Nc.Runs(l, own, e, es), Equal.sym(S.Task, Nc.Runs(l, own, e, es), x, q))}
    case Inr{k}:
      Inr{Tk.sides(xs, Nc.Runs(l, own, c, es0), ys, x, k)}

def others(vs: Tk.Ts(), +l: Nat, +own: Tk.Own(), +c: Ss.Call, +e: Ss.Call, +es0: Tk.Es(), +es: Tk.Es(), +xs: Tk.Ts(), +ys: Tk.Ts(), h: Sk.Others(vs, l, Tk.At(xs, Nc.Runs(l, own, e, es), ys))) -> Sk.Others(vs, l, Tk.At(xs, Nc.Runs(l, own, c, es0), ys)):
  match vs h:
    case Nil{} _:
      Unit{}
    case Con{+x, rest} Tuple{Inl{a}, h}:
      (Inl{a}, others(rest, l, own, c, e, es0, es, xs, ys, h))
    case Con{+x, rest} Tuple{Inr{b}, h}:
      (own.at(l, own, c, e, es0, es, xs, ys, x, Tk.split(xs, Nc.Runs(l, own, e, es), ys, x, b)), others(rest, l, own, c, e, es0, es, xs, ys, h))

def took.at(+xs: Tk.Ts(), +ys: Tk.Ts(), +l: Nat, +own: Tk.Own(), +c: Ss.Call, +e: Ss.Call, +es0: Tk.Es(), +es: Tk.Es(), +own2: Tk.Own(), +fs: Tk.Es(), +t: S.Task, k: Sk.Took(own, t, own2, fs), h: Gc.Alt({Nc.Runs(l, own, e, es) == t : S.Task}, Tk.Sides(xs, ys, t))) -> Gc.And(Sk.Has(Tk.At(xs, Nc.Runs(l, own, c, es0), ys), t), Sk.Took(own, t, own2, fs)):
  match h:
    case Inl{q}:
      Empty.absurd(Gc.And(Sk.Has(Tk.At(xs, Nc.Runs(l, own, c, es0), ys), t), Sk.Took(own, t, own2, fs)), Tk.took.not(own, l, e, es, own2, fs, (%Equal.sym(S.Task, Nc.Runs(l, own, e, es), t, q) : Sk.Took(own, _, own2, fs); k)))
    case Inr{s}:
      (Tk.sides(xs, Nc.Runs(l, own, c, es0), ys, t, s), k)

def kept(+xs: Tk.Ts(), +ys: Tk.Ts(), +l: Nat, +own: Tk.Own(), +c: Ss.Call, +e: Ss.Call, +es0: Tk.Es(), +es: Tk.Es(), +own2: Tk.Own(), +fs: Tk.Es(), +cs: S.Cells, +ds: S.Cells, +sb: Sk.Old(S.Entries.ids(es), S.Entries.ids(es0), cs), +nt: {N.Cells.notes(ds) == N.Cells.notes(cs) : List<&2, Gc.Spot>}, h: Tk.Kept(own, es, own2, fs, ds, Tk.At(xs, Nc.Runs(l, own, e, es), ys))) -> Tk.Kept(own, es0, own2, fs, cs, Tk.At(xs, Nc.Runs(l, own, c, es0), ys)):
  match h:
    case Inl{Tuple{a, b}}:
      Inl{(a, trans(S.Entries.ids(fs), S.Entries.ids(es), S.Entries.ids(es0), cs, ds, nt, sb, b))}
    case Inr{Tuple{+t, Tuple{a, b}}}:
      Inr{(t, took.at(xs, ys, l, own, c, e, es0, es, own2, fs, t, b, Tk.split(xs, Nc.Runs(l, own, e, es), ys, t, a)))}

def on(+xs: Tk.Ts(), +ys: Tk.Ts(), +l: Nat, +own: Tk.Own(), +c: Ss.Call, +e: Ss.Call, +es0: Tk.Es(), +es: Tk.Es(), +cs: S.Cells, +ds: S.Cells, +vs: Tk.Ts(), +sb: Sk.Old(S.Entries.ids(es), S.Entries.ids(es0), cs), +nt: {N.Cells.notes(ds) == N.Cells.notes(cs) : List<&2, Gc.Spot>}, +own1: Tk.Own(), +c1: Ss.Call, +es1: Tk.Es(), +own2: Tk.Own(), +e2: Ss.Call, +fs: Tk.Es(), h2: Sk.Has(vs, Nc.Runs(l, own2, e2, fs)),
  o: Sk.Others(vs, l, Tk.At(xs, Nc.Runs(l, own, e, es), ys)), k: Tk.Kept(own1, es1, own2, fs, ds, Tk.At(xs, Nc.Runs(l, own, e, es), ys)), +q: {Nc.Runs(l, own, e, es) == Nc.Runs(l, own1, c1, es1) : S.Task}) -> Sk.Tasked.on(l, cs, Tk.At(xs, Nc.Runs(l, own, c, es0), ys), vs):
  +qo = {Equal.cong(S.Task, Tk.Own(), t => Tk.Task.own(t), Nc.Runs(l, own1, c1, es1), Nc.Runs(l, own, e, es), Equal.sym(S.Task, Nc.Runs(l, own, e, es), Nc.Runs(l, own1, c1, es1), q)) : {own1 == own : Tk.Own()}}
  +qe = {Equal.cong(S.Task, Tk.Es(), t => Tk.Task.entries(t), Nc.Runs(l, own1, c1, es1), Nc.Runs(l, own, e, es), Equal.sym(S.Task, Nc.Runs(l, own, e, es), Nc.Runs(l, own1, c1, es1), q)) : {es1 == es : Tk.Es()}}
  (own, (c, (es0, (own2, (e2, (fs, ((Tk.has.mid(xs, Nc.Runs(l, own, c, es0), ys), h2), (others(vs, l, own, c, e, es0, es, xs, ys, o), kept(xs, ys, l, own, c, e, es0, es, own2, fs, cs, ds, sb, nt,
    (%qo : Tk.Kept(_, es, own2, fs, ds, Tk.At(xs, Nc.Runs(l, own, e, es), ys)); (%qe : Tk.Kept(own1, _, own2, fs, ds, Tk.At(xs, Nc.Runs(l, own, e, es), ys)); k)))))))))))

def jump(+xs: Tk.Ts(), +ys: Tk.Ts(), +l: Nat, +own: Tk.Own(), +c: Ss.Call, +e: Ss.Call, +es0: Tk.Es(), +es: Tk.Es(), +cs: S.Cells, +sb: Sk.Old(S.Entries.ids(es), S.Entries.ids(es0), cs)) -> Sk.Tasked.on(l, cs, Tk.At(xs, Nc.Runs(l, own, c, es0), ys), Tk.At(xs, Nc.Runs(l, own, e, es), ys)):
  (own, (c, (es0, (own, (e, (es, ((Tk.has.mid(xs, Nc.Runs(l, own, c, es0), ys), Tk.has.mid(xs, Nc.Runs(l, own, e, es), ys)),
    (others(Tk.At(xs, Nc.Runs(l, own, e, es), ys), l, own, c, e, es0, es, xs, ys, Tk.others.self(Tk.At(xs, Nc.Runs(l, own, e, es), ys), l)), Inl{({==}, sb)}))))))))

# LEMMA
def tasked(+xs: Tk.Ts(), +ys: Tk.Ts(), +l: Nat, +own: Tk.Own(), +c: Ss.Call, +e: Ss.Call, +es0: Tk.Es(), +es: Tk.Es(), +cs: S.Cells, +ds: S.Cells, +vs: Tk.Ts(), +sb: Sk.Old(S.Entries.ids(es), S.Entries.ids(es0), cs), +nt: {N.Cells.notes(ds) == N.Cells.notes(cs) : List<&2, Gc.Spot>}, +o: Tk.Once(Tk.At(xs, Nc.Runs(l, own, e, es), ys)), h: Sk.Tasked(Some{ds}, l, Tk.At(xs, Nc.Runs(l, own, e, es), ys), vs)) ->
  Sk.Tasked(Some{cs}, l, Tk.At(xs, Nc.Runs(l, own, c, es0), ys), vs):
  match h:
    case Inl{q}:
      Inr{(%Equal.sym(Tk.Ts(), vs, Tk.At(xs, Nc.Runs(l, own, e, es), ys), q) : Sk.Tasked.on(l, cs, Tk.At(xs, Nc.Runs(l, own, c, es0), ys), _); jump(xs, ys, l, own, c, e, es0, es, cs, sb))}
    case Inr{Tuple{+own1, Tuple{+c1, Tuple{+es1, Tuple{+own2, Tuple{+e2, Tuple{+fs, Tuple{Tuple{h1, h2}, Tuple{ot, k}}}}}}}}}:
      Inr{on(xs, ys, l, own, c, e, es0, es, cs, ds, vs, sb, nt, own1, c1, es1, own2, e2, fs, h2, ot, k, Tk.one.of(xs, own, S.Point.call{e}, es, ys, l, own1, S.Point.call{c1}, es1, o, Tk.split(xs, Nc.Runs(l, own, e, es), ys, Nc.Runs(l, own1, c1, es1), h1)))}

# The pass
# --------

def ends(+h: L.Here, +u: Me.St, +w: Me.St, +y: Me.St, +z2: Me.St, +cs: S.Cells, +ds: S.Cells, +xs: Be2.Ts(), +ys: Be2.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es0: Be2.Es(), +es: Be2.Es(), +b2: S.All, +i2: N.Far, +sb: Sk.Old(S.Entries.ids(es), S.Entries.ids(es0), cs), +f: Be2.Front(h, cs, ds), +o: S.All.once(Be2.With(xs, L.Here.l(h), own, e, es, ys, sd, ck)),
  k: Sk.Ends(h, Some{ds}, Be2.With(xs, L.Here.l(h), own, e, es, ys, sd, ck), w, y, z2, b2, i2)) -> Sk.Ends(h, Some{cs}, Be2.With(xs, L.Here.l(h), own, c, es0, ys, sd, ck), u, y, z2, b2, i2):
  match k:
    case Tuple{+v, Tuple{Tuple{a, t}, Inl{Tuple{n, tk}}}}:
      (v, ((a, Be2.turned(v, h, C.St.bs(u), C.St.bs(w), cs, ds, f, t)), Inl{(n, tasked(xs, ys, L.Here.l(h), own, c, e, es0, es, cs, ds, N.All.tasks(b2), sb, Be2.front.notes(h, cs, ds, f), Bc.once.of(xs, L.Here.l(h), own, e, es, ys, sd, ck, o), tk))}))
    case Tuple{+v, Tuple{Tuple{a, t}, Inr{n}}}:
      (v, ((a, Be2.turned(v, h, C.St.bs(u), C.St.bs(w), cs, ds, f, t)), Inr{n}))

def more(+h: L.Here, +z: Me.St, +u: Me.St, +w: Me.St, +cs: S.Cells, +ds: S.Cells, +xs: Be2.Ts(), +ys: Be2.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es0: Be2.Es(), +es: Be2.Es(), +sb: Sk.Old(S.Entries.ids(es), S.Entries.ids(es0), cs), +f: Be2.Front(h, cs, ds), +o: S.All.once(Be2.With(xs, L.Here.l(h), own, e, es, ys, sd, ck)),
  g: Ln.After.at(h, z, ds, Be2.With(xs, L.Here.l(h), own, e, es, ys, sd, ck), w)) -> Be2.Goes.on(h, z, u, cs, Be2.With(xs, L.Here.l(h), own, c, es0, ys, sd, ck)):
  (+y, (+z2, (+b2, (+i2, (me, (+r, +k)))))) = g
  (y, (z2, (b2, (i2, (me, (r, ends(h, u, w, y, z2, cs, ds, xs, ys, sd, ck, own, c, e, es0, es, b2, i2, sb, f, o, k)))))))

# LEMMA
def goes(+h: L.Here, +x: Me.St, +u: Me.St, +z: Me.St, +w: Me.St, +cs: S.Cells, +ds: S.Cells, +xs: Be2.Ts(), +ys: Be2.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es0: Be2.Es(), +es: Be2.Es(), +i: N.Far, +bd: Lc.Bound(h), +run: L.Var(x, Ma.Run(), 1), +er: {L.Run(Pa.Pass(), L.Here.n(h), x) == L.Does(Lc.After.code(), L.Here.n(h), z) : Be2.Mst()},
  +on: {Lc.Known.fn(L.Here.n(h), z) == True{} : Bool}, +sb: Sk.Old(S.Entries.ids(es), S.Entries.ids(es0), cs), +f: Be2.Front(h, cs, ds), +o: S.All.once(Be2.With(xs, L.Here.l(h), own, e, es, ys, sd, ck)), q: Ln.Called.at(Lc.After.code(), h, z, ds, Be2.With(xs, L.Here.l(h), own, e, es, ys, sd, ck), i, w), kn: M.Knows(L.Here.t(h)), halts: Ln.Halts.at(), wants: Ln.Wants.at(), shows: Ln.Shows.at()) ->
  Sk.Goes(h, x, u, Be2.With(xs, L.Here.l(h), own, c, es0, ys, sd, ck), Some{cs}):
  Be2.join(h, x, z, u, cs, Be2.With(xs, L.Here.l(h), own, c, es0, ys, sd, ck), run, er, more(h, z, u, w, cs, ds, xs, ys, sd, ck, own, c, e, es0, es, sb, f, o,
    Be2.after(L.Is(G.Due(), L.Here.n(h), z), h, z, w, cs, ds, Be2.With(xs, L.Here.l(h), own, e, es, ys, sd, ck), i, bd, f, q, kn, on, {==}, halts, wants, shows)))
