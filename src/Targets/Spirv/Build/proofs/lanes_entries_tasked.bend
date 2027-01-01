import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ./lanes_all.bend as Tl
import ./lanes_behind_tasked.bend as Tk
import ./lanes_next_call.bend as Nc
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_stay_kind.bend as Sk

# Tasked over a jump that changes the entries
# ===========================================
#
# As ./lanes_behind_tasked.bend, for a jump that gives an entry away or runs its call itself: es before it, gs behind it. LEMMA tasked: no offer of gs is new (Sub), and so what the rest of the pass does is Tasked from before the jump too


def Ts() -> Data:
  List<&2, S.Task>

def Es() -> Data:
  List<&2, S.Entry>

def Own() -> Data:
  Maybe<&2, S.Own>

def Nats() -> Data:
  List<&2, Nat>

def At(+xs: Ts(), +t: S.Task, +ys: Ts()) -> Ts():
  Tl.Tasks.at(xs, t, ys)

# The offers
# ----------

# each of ids is one of js
def Sub(ids: Nats(), +js: Nats()) -> Data:
  match ids:
    case Nil{}:
      Unit
    case Con{+id, rest}:
      Gc.And(S.Yes(S.Nats.has(js, id)), Sub(rest, js))

def sub.more(ids: Nats(), +y: Nat, +js: Nats(), h: Sub(ids, js)) -> Sub(ids, Con{y, js}):
  match ids h:
    case Nil{} _:
      Unit{}
    case Con{+id, rest} Tuple{a, h}:
      (Tk.or.right(Nat.is_eq(id, y), S.Nats.has(js, id), a), sub.more(rest, y, js, h))

def sub.self(ids: Nats()) -> Sub(ids, ids):
  match ids:
    case Nil{}:
      Unit{}
    case Con{+id, +rest}:
      (Tk.or.left(Nat.is_eq(id, id), S.Nats.has(rest, id), Tk.eq.self(id)), sub.more(rest, id, rest, sub.self(rest)))

def has.eq(+x: Nat, +y: Nat, +js: Nats(), e: S.Yes(Nat.is_eq(x, y)), h: S.Yes(S.Nats.has(js, y))) -> S.Yes(S.Nats.has(js, x)):
  %Equal.sym(Nat, x, y, K.eq.nat(x, y, e)) : S.Yes(S.Nats.has(js, _))
  h

def sub.has.by(b: Bool, +x: Nat, +y: Nat, +rest: Nats(), +js: Nats(), +e: {Nat.is_eq(x, y) == b : Bool}, s: Sub(Con{y, rest}, js), h: S.Yes(Bool.or(b, S.Nats.has(rest, x))), more: S.Yes(S.Nats.has(rest, x)) -> S.Yes(S.Nats.has(js, x))) -> S.Yes(S.Nats.has(js, x)):
  match b s:
    case True{} Tuple{+a, _}:
      has.eq(x, y, js, e, a)
    case False{} _:
      more(h)

def sub.has(ids: Nats(), +x: Nat, +js: Nats(), +s: Sub(ids, js), h: S.Yes(S.Nats.has(ids, x))) -> S.Yes(S.Nats.has(js, x)):
  match ids s h:
    case Nil{} _ h:
      K.ff(S.Yes(S.Nats.has(js, x)), h)
    case Con{+y, +rest} Tuple{+a, +s} h:
      sub.has.by(Nat.is_eq(x, y), x, y, rest, js, {==}, (a, s), h, k => sub.has(rest, x, js, s, k))

def old.sub(ids: Nats(), +gs: Nats(), +js: Nats(), +cs: S.Cells, +s: Sub(gs, js), h: Sk.Old(ids, gs, cs)) -> Sk.Old(ids, js, cs):
  match ids h:
    case Nil{} _:
      Unit{}
    case Con{+id, rest} Tuple{Inl{a}, h}:
      (Inl{sub.has(gs, id, js, s, a)}, old.sub(rest, gs, js, cs, s, h))
    case Con{+id, rest} Tuple{Inr{b}, h}:
      (Inr{b}, old.sub(rest, gs, js, cs, s, h))

# The entries without the last one, and with another phase of it
# --------------------------------------------------------------

def front.sub(as: Es(), +zs: Es()) -> Sub(S.Entries.ids(as), S.Entries.ids(List.append(&2, S.Entry, as, zs))):
  match as:
    case Nil{}:
      Unit{}
    case Con{S.Entry{+id, +o, +p, +fs}, +rest}:
      (Tk.or.left(Nat.is_eq(id, id), S.Nats.has(S.Entries.ids(List.append(&2, S.Entry, rest, zs)), id), Tk.eq.self(id)), sub.more(S.Entries.ids(rest), id, S.Entries.ids(List.append(&2, S.Entry, rest, zs)), front.sub(rest, zs)))
    case Con{S.Entry.closed{_, _}, +rest}:
      front.sub(rest, zs)

def last.same(as: Es(), +id: Nat, +o: S.Offer, +p: S.Phase, +fs: S.Frames(), +o2: S.Offer, +p2: S.Phase, +fs2: S.Frames()) -> {S.Entries.ids(List.append(&2, S.Entry, as, [S.Entry{id, o, p, fs}])) == S.Entries.ids(List.append(&2, S.Entry, as, [S.Entry{id, o2, p2, fs2}])) : Nats()}:
  match as:
    case Nil{}:
      {==}
    case Con{S.Entry{+i, _, _, _}, +rest}:
      Equal.cong(Nats(), Nats(), t => Con{i, t}, S.Entries.ids(List.append(&2, S.Entry, rest, [S.Entry{id, o, p, fs}])), S.Entries.ids(List.append(&2, S.Entry, rest, [S.Entry{id, o2, p2, fs2}])), last.same(rest, id, o, p, fs, o2, p2, fs2))
    case Con{S.Entry.closed{_, _}, +rest}:
      last.same(rest, id, o, p, fs, o2, p2, fs2)

def last.sub(+as: Es(), +id: Nat, +o: S.Offer, +p: S.Phase, +fs: S.Frames(), +o2: S.Offer, +p2: S.Phase, +fs2: S.Frames()) -> Sub(S.Entries.ids(List.append(&2, S.Entry, as, [S.Entry{id, o2, p2, fs2}])), S.Entries.ids(List.append(&2, S.Entry, as, [S.Entry{id, o, p, fs}]))):
  %last.same(as, id, o2, p2, fs2, o, p, fs) : Sub(S.Entries.ids(List.append(&2, S.Entry, as, [S.Entry{id, o2, p2, fs2}])), _)
  sub.self(S.Entries.ids(List.append(&2, S.Entry, as, [S.Entry{id, o2, p2, fs2}])))

# The tasks
# ---------

def own.at(+l: Nat, +own: Own(), +c: Ss.Call, +e: Ss.Call, +es: Es(), +gs: Es(), +xs: Ts(), +ys: Ts(), +x: S.Task, h: Gc.Alt({Nc.Runs(l, own, e, gs) == x : S.Task}, Tk.Sides(xs, ys, x))) -> Gc.Alt({Tl.Task.hand(x) == S.Hand.runs{l} : S.Hand}, Sk.Has(At(xs, Nc.Runs(l, own, c, es), ys), x)):
  match h:
    case Inl{q}:
      Inl{Equal.cong(S.Task, S.Hand, t => Tl.Task.hand(t), x, Nc.Runs(l, own, e, gs), Equal.sym(S.Task, Nc.Runs(l, own, e, gs), x, q))}
    case Inr{k}:
      Inr{Tk.sides(xs, Nc.Runs(l, own, c, es), ys, x, k)}

def others(vs: Ts(), +l: Nat, +own: Own(), +c: Ss.Call, +e: Ss.Call, +es: Es(), +gs: Es(), +xs: Ts(), +ys: Ts(), h: Sk.Others(vs, l, At(xs, Nc.Runs(l, own, e, gs), ys))) -> Sk.Others(vs, l, At(xs, Nc.Runs(l, own, c, es), ys)):
  match vs h:
    case Nil{} _:
      Unit{}
    case Con{+x, rest} Tuple{Inl{a}, h}:
      (Inl{a}, others(rest, l, own, c, e, es, gs, xs, ys, h))
    case Con{+x, rest} Tuple{Inr{b}, h}:
      (own.at(l, own, c, e, es, gs, xs, ys, x, Tk.split(xs, Nc.Runs(l, own, e, gs), ys, x, b)), others(rest, l, own, c, e, es, gs, xs, ys, h))

def took.at(+xs: Ts(), +ys: Ts(), +l: Nat, +own: Own(), +c: Ss.Call, +e: Ss.Call, +es: Es(), +gs: Es(), +own2: Own(), +fs: Es(), +t: S.Task, k: Sk.Took(own, t, own2, fs), h: Gc.Alt({Nc.Runs(l, own, e, gs) == t : S.Task}, Tk.Sides(xs, ys, t))) -> Gc.And(Sk.Has(At(xs, Nc.Runs(l, own, c, es), ys), t), Sk.Took(own, t, own2, fs)):
  match h:
    case Inl{q}:
      Empty.absurd(Gc.And(Sk.Has(At(xs, Nc.Runs(l, own, c, es), ys), t), Sk.Took(own, t, own2, fs)), Tk.took.not(own, l, e, gs, own2, fs, (%Equal.sym(S.Task, Nc.Runs(l, own, e, gs), t, q) : Sk.Took(own, _, own2, fs); k)))
    case Inr{s}:
      (Tk.sides(xs, Nc.Runs(l, own, c, es), ys, t, s), k)

def kept(+xs: Ts(), +ys: Ts(), +l: Nat, +own: Own(), +c: Ss.Call, +e: Ss.Call, +es: Es(), +gs: Es(), +sb: Sub(S.Entries.ids(gs), S.Entries.ids(es)), +own2: Own(), +fs: Es(), +cs: S.Cells, +ds: S.Cells, +nt: {N.Cells.notes(ds) == N.Cells.notes(cs) : List<&2, Gc.Spot>}, h: Tk.Kept(own, gs, own2, fs, ds, At(xs, Nc.Runs(l, own, e, gs), ys))) ->
  Tk.Kept(own, es, own2, fs, cs, At(xs, Nc.Runs(l, own, c, es), ys)):
  match h:
    case Inl{Tuple{a, b}}:
      Inl{(a, old.sub(S.Entries.ids(fs), S.Entries.ids(gs), S.Entries.ids(es), cs, sb, Tk.old.cells(S.Entries.ids(fs), S.Entries.ids(gs), cs, ds, nt, b)))}
    case Inr{Tuple{+t, Tuple{a, b}}}:
      Inr{(t, took.at(xs, ys, l, own, c, e, es, gs, own2, fs, t, b, Tk.split(xs, Nc.Runs(l, own, e, gs), ys, t, a)))}

def on(+xs: Ts(), +ys: Ts(), +l: Nat, +own: Own(), +c: Ss.Call, +e: Ss.Call, +es: Es(), +gs: Es(), +sb: Sub(S.Entries.ids(gs), S.Entries.ids(es)), +cs: S.Cells, +ds: S.Cells, +vs: Ts(), +nt: {N.Cells.notes(ds) == N.Cells.notes(cs) : List<&2, Gc.Spot>}, +own1: Own(), +c1: Ss.Call, +es1: Es(), +own2: Own(), +e2: Ss.Call, +fs: Es(), h2: Sk.Has(vs, Nc.Runs(l, own2, e2, fs)),
  o: Sk.Others(vs, l, At(xs, Nc.Runs(l, own, e, gs), ys)), k: Tk.Kept(own1, es1, own2, fs, ds, At(xs, Nc.Runs(l, own, e, gs), ys)), +q: {Nc.Runs(l, own, e, gs) == Nc.Runs(l, own1, c1, es1) : S.Task}) -> Sk.Tasked.on(l, cs, At(xs, Nc.Runs(l, own, c, es), ys), vs):
  +qo = {Equal.cong(S.Task, Own(), t => Tk.Task.own(t), Nc.Runs(l, own1, c1, es1), Nc.Runs(l, own, e, gs), Equal.sym(S.Task, Nc.Runs(l, own, e, gs), Nc.Runs(l, own1, c1, es1), q)) : {own1 == own : Own()}}
  +qe = {Equal.cong(S.Task, Es(), t => Tk.Task.entries(t), Nc.Runs(l, own1, c1, es1), Nc.Runs(l, own, e, gs), Equal.sym(S.Task, Nc.Runs(l, own, e, gs), Nc.Runs(l, own1, c1, es1), q)) : {es1 == gs : Es()}}
  (own, (c, (es, (own2, (e2, (fs, ((Tk.has.mid(xs, Nc.Runs(l, own, c, es), ys), h2), (others(vs, l, own, c, e, es, gs, xs, ys, o), kept(xs, ys, l, own, c, e, es, gs, sb, own2, fs, cs, ds, nt,
    (%qo : Tk.Kept(_, gs, own2, fs, ds, At(xs, Nc.Runs(l, own, e, gs), ys)); (%qe : Tk.Kept(own1, _, own2, fs, ds, At(xs, Nc.Runs(l, own, e, gs), ys)); k)))))))))))

# the jump alone
def jump(+xs: Ts(), +ys: Ts(), +l: Nat, +own: Own(), +c: Ss.Call, +e: Ss.Call, +es: Es(), +gs: Es(), +sb: Sub(S.Entries.ids(gs), S.Entries.ids(es)), +cs: S.Cells) -> Sk.Tasked.on(l, cs, At(xs, Nc.Runs(l, own, c, es), ys), At(xs, Nc.Runs(l, own, e, gs), ys)):
  (own, (c, (es, (own, (e, (gs, ((Tk.has.mid(xs, Nc.Runs(l, own, c, es), ys), Tk.has.mid(xs, Nc.Runs(l, own, e, gs), ys)),
    (others(At(xs, Nc.Runs(l, own, e, gs), ys), l, own, c, e, es, gs, xs, ys, Tk.others.self(At(xs, Nc.Runs(l, own, e, gs), ys), l)), Inl{({==}, old.sub(S.Entries.ids(gs), S.Entries.ids(gs), S.Entries.ids(es), cs, sb, Tk.old.self(S.Entries.ids(gs), cs)))}))))))))

# LEMMA
def tasked(+xs: Ts(), +ys: Ts(), +l: Nat, +own: Own(), +c: Ss.Call, +e: Ss.Call, +es: Es(), +gs: Es(), +sb: Sub(S.Entries.ids(gs), S.Entries.ids(es)), +cs: S.Cells, +ds: S.Cells, +vs: Ts(), +nt: {N.Cells.notes(ds) == N.Cells.notes(cs) : List<&2, Gc.Spot>}, +o: Tk.Once(At(xs, Nc.Runs(l, own, e, gs), ys)), h: Sk.Tasked(Some{ds}, l, At(xs, Nc.Runs(l, own, e, gs), ys), vs)) ->
  Sk.Tasked(Some{cs}, l, At(xs, Nc.Runs(l, own, c, es), ys), vs):
  match h:
    case Inl{q}:
      Inr{(%Equal.sym(Ts(), vs, At(xs, Nc.Runs(l, own, e, gs), ys), q) : Sk.Tasked.on(l, cs, At(xs, Nc.Runs(l, own, c, es), ys), _); jump(xs, ys, l, own, c, e, es, gs, sb, cs))}
    case Inr{Tuple{+own1, Tuple{+c1, Tuple{+es1, Tuple{+own2, Tuple{+e2, Tuple{+fs, Tuple{Tuple{h1, h2}, Tuple{ot, k}}}}}}}}}:
      Inr{on(xs, ys, l, own, c, e, es, gs, sb, cs, ds, vs, nt, own1, c1, es1, own2, e2, fs, h2, ot, k, Tk.one.of(xs, own, S.Point.call{e}, gs, ys, l, own1, S.Point.call{c1}, es1, o, Tk.split(xs, Nc.Runs(l, own, e, gs), ys, Nc.Runs(l, own1, c1, es1), h1)))}
