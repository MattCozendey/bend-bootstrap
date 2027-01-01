# The tasks with more offers
# ==========================
#
# For ./lanes_more_on.bend: the task of the lane l has the offers ds behind those that it had. What the tasks say then is said by the old ones with one more task that has ds alone (Fake of ./lanes_more_state.bend).
#
#   same, less   LEMMA

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_all.bend as Al
import ./lanes_rest.bend as Re
import ./lanes_rest_whole.bend as Wh
import ./lanes_next_call.bend as Nc
import ./lanes_fewer.bend as Fw
import ./lanes_fewer_state.bend as Fs
import ./lanes_more_state.bend as Mo

def Ts() -> Data:
  List<&2, S.Task>

def Es() -> Data:
  List<&2, S.Entry>

def Ns() -> Data:
  List<&2, Nat>

def On(+xs: Ns(), +ys: Ns()) -> Ns():
  List.append(&2, Nat, xs, ys)

def More(+es: Es(), +ds: Es()) -> Es():
  List.append(&2, S.Entry, es, ds)

# the tasks with the entries es of the lane l
def At(+xs: Ts(), +l: Nat, +ow: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +ys: Ts()) -> Ts():
  Al.Tasks.at(xs, Nc.Runs(l, ow, c, es), ys)

# The lists of an entry
# ---------------------

def ids(es: Es(), +ds: Es()) -> {S.Entries.ids(More(es, ds)) == On(S.Entries.ids(es), S.Entries.ids(ds)) : Ns()}:
  match es:
    case Nil{}:
      {==}
    case Con{S.Entry{+id, _, _, _}, +rest}:
      Equal.cong(Ns(), Ns(), q => Con{id, q}, S.Entries.ids(More(rest, ds)), On(S.Entries.ids(rest), S.Entries.ids(ds)), ids(rest, ds))
    case Con{S.Entry.closed{_, _}, +rest}:
      ids(rest, ds)

def open(es: Es(), +ds: Es()) -> {S.Entries.open(More(es, ds)) == On(S.Entries.open(es), S.Entries.open(ds)) : Ns()}:
  match es:
    case Nil{}:
      {==}
    case Con{S.Entry{+id, _, S.Phase.open{}, _}, +rest}:
      Equal.cong(Ns(), Ns(), q => Con{id, q}, S.Entries.open(More(rest, ds)), On(S.Entries.open(rest), S.Entries.open(ds)), open(rest, ds))
    case Con{S.Entry{_, _, S.Phase.given{}, _}, +rest}:
      open(rest, ds)
    case Con{S.Entry{_, _, S.Phase.self{_}, _}, +rest}:
      open(rest, ds)
    case Con{S.Entry.closed{_, _}, +rest}:
      open(rest, ds)

# Fewer
# -----

def trans(xs: Ns(), +ys: Ns(), +zs: Ns(), f: Fw.Fewer(xs, ys), +g: Fw.Fewer(ys, zs)) -> Fw.Fewer(xs, zs):
  match xs f:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{a, r}:
      (Fw.has(ys, zs, x, g, a), trans(rest, ys, zs, r, g))

# ds goes to the front
def front(+w: Ns(), +ds: Ns(), +y: Ns()) -> Fw.Fewer(On(On(w, ds), y), On(ds, On(w, y))):
  Fw.app(On(w, ds), y, On(ds, On(w, y)), Fw.app(w, ds, On(ds, On(w, y)), Fw.behind(ds, w, On(w, y), Fw.ahead(w, w, y, Fw.self(w))), Fw.ahead(ds, ds, On(w, y), Fw.self(ds))), Fw.behind(ds, y, On(w, y), Fw.behind(w, y, y, Fw.self(y))))

# one more list before both
def step(+w: Ns(), +r: Ns(), +ds: Ns(), +q: Ns(), +f: Fw.Fewer(r, On(ds, q))) -> Fw.Fewer(On(w, r), On(ds, On(w, q))):
  Fw.app(w, r, On(ds, On(w, q)), Fw.behind(ds, w, On(w, q), Fw.ahead(w, w, q, Fw.self(w))), trans(r, On(ds, q), On(ds, On(w, q)), f, Fw.both(ds, ds, q, On(w, q), Fw.self(ds), Fw.behind(w, q, q, Fw.self(q)))))

def wants(xs: Ts(), +l: Nat, +ow: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +ds: Es(), +ys: Ts()) -> Fw.Fewer(S.Tasks.wants(At(xs, l, ow, c, More(es, ds), ys)), On(S.Entries.ids(ds), S.Tasks.wants(At(xs, l, ow, c, es, ys)))):
  match xs:
    case Nil{}:
      %Equal.sym(Ns(), S.Entries.ids(More(es, ds)), On(S.Entries.ids(es), S.Entries.ids(ds)), ids(es, ds)) : Fw.Fewer(On(_, S.Tasks.wants(ys)), On(S.Entries.ids(ds), On(S.Entries.ids(es), S.Tasks.wants(ys))))
      front(S.Entries.ids(es), S.Entries.ids(ds), S.Tasks.wants(ys))
    case Con{S.Task{_, _, +p, +fs}, +rest}:
      +r = S.Tasks.wants(At(rest, l, ow, c, More(es, ds), ys))
      +q = S.Tasks.wants(At(rest, l, ow, c, es, ys))
      step(S.Point.ids(p), On(S.Entries.ids(fs), r), S.Entries.ids(ds), On(S.Entries.ids(fs), q), step(S.Entries.ids(fs), r, S.Entries.ids(ds), q, wants(rest, l, ow, c, es, ds, ys)))

def opens(xs: Ts(), +l: Nat, +ow: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +ds: Es(), +ys: Ts()) -> Fw.Fewer(N.Tasks.open(At(xs, l, ow, c, More(es, ds), ys)), On(S.Entries.open(ds), N.Tasks.open(At(xs, l, ow, c, es, ys)))):
  match xs:
    case Nil{}:
      %Equal.sym(Ns(), S.Entries.open(More(es, ds)), On(S.Entries.open(es), S.Entries.open(ds)), open(es, ds)) : Fw.Fewer(On(_, N.Tasks.open(ys)), On(S.Entries.open(ds), On(S.Entries.open(es), N.Tasks.open(ys))))
      front(S.Entries.open(es), S.Entries.open(ds), N.Tasks.open(ys))
    case Con{S.Task{_, _, _, +fs}, +rest}:
      step(S.Entries.open(fs), N.Tasks.open(At(rest, l, ow, c, More(es, ds), ys)), S.Entries.open(ds), N.Tasks.open(At(rest, l, ow, c, es, ys)), opens(rest, l, ow, c, es, ds, ys))

# What is the same
# ----------------

def owns.con(x: S.Task, +r: Ts(), +q: Ts(), e: {S.Tasks.owns(r) == S.Tasks.owns(q) : Ns()}) -> {S.Tasks.owns(Con{x, r}) == S.Tasks.owns(Con{x, q}) : Ns()}:
  match x:
    case S.Task{None{}, _, _, _}:
      e
    case S.Task{Some{S.Own{+id, _, _}}, _, _, _}:
      Equal.cong(Ns(), Ns(), k => Con{id, k}, S.Tasks.owns(r), S.Tasks.owns(q), e)

def owns(xs: Ts(), +l: Nat, +ow: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +fs: Es(), +ys: Ts()) -> {S.Tasks.owns(At(xs, l, ow, c, es, ys)) == S.Tasks.owns(At(xs, l, ow, c, fs, ys)) : Ns()}:
  match xs ow:
    case Nil{} None{}:
      {==}
    case Nil{} Some{S.Own{_, _, _}}:
      {==}
    case Con{+x, +rest} +ow:
      owns.con(x, At(rest, l, ow, c, es, ys), At(rest, l, ow, c, fs, ys), owns(rest, l, ow, c, es, fs, ys))

def lefts.con(x: S.Task, +r: Ts(), +q: Ts(), e: {N.Tasks.lefts(r) == N.Tasks.lefts(q) : Ns()}) -> {N.Tasks.lefts(Con{x, r}) == N.Tasks.lefts(Con{x, q}) : Ns()}:
  match x:
    case S.Task{_, S.Hand.left{}, S.Point.waits{+id, _, _, _}, _}:
      Equal.cong(Ns(), Ns(), k => Con{id, k}, N.Tasks.lefts(r), N.Tasks.lefts(q), e)
    case S.Task{_, S.Hand.leaves{_}, S.Point.waits{+id, _, _, _}, _}:
      Equal.cong(Ns(), Ns(), k => Con{id, k}, N.Tasks.lefts(r), N.Tasks.lefts(q), e)
    case S.Task{_, S.Hand.left{}, S.Point.call{_}, _}:
      e
    case S.Task{_, S.Hand.leaves{_}, S.Point.call{_}, _}:
      e
    case S.Task{_, S.Hand.runs{_}, _, _}:
      e
    case S.Task{_, S.Hand.parks{}, _, _}:
      e

def lefts(xs: Ts(), +l: Nat, +ow: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +fs: Es(), +ys: Ts()) -> {N.Tasks.lefts(At(xs, l, ow, c, es, ys)) == N.Tasks.lefts(At(xs, l, ow, c, fs, ys)) : Ns()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      lefts.con(x, At(rest, l, ow, c, es, ys), At(rest, l, ow, c, fs, ys), lefts(rest, l, ow, c, es, fs, ys))

def but.own(b: Bool, +x: S.Task, +y: S.Task, +r: Ts(), e: {b == True{} : Bool}) -> {Bool.pick(Ts(), Bool.not(Bool.or(b, False{})), Con{x, r}, r) == Bool.pick(Ts(), Bool.not(Bool.or(b, False{})), Con{y, r}, r) : Ts()}:
  match b:
    case True{}:
      {==}
    case False{}:
      K.ff({Con{x, r} == Con{y, r} : Ts()}, e)

def but(xs: Ts(), +l: Nat, +ow: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +fs: Es(), +ys: Ts()) -> {Re.Tasks.but(At(xs, l, ow, c, es, ys), l) == Re.Tasks.but(At(xs, l, ow, c, fs, ys), l) : Ts()}:
  match xs:
    case Nil{}:
      but.own(Nat.is_eq(l, l), Nc.Runs(l, ow, c, es), Nc.Runs(l, ow, c, fs), Re.Tasks.but(ys, l), K.eq.refl(l))
    case Con{S.Task{+own, +h, +p, +gs}, +rest}:
      Equal.cong(Ts(), Ts(), k => Bool.pick(Ts(), Re.Hand.not(Re.Hand.lanes(h), l), Con{S.Task{own, h, p, gs}, k}, k), Re.Tasks.but(At(rest, l, ow, c, es, ys), l), Re.Tasks.but(At(rest, l, ow, c, fs, ys), l), but(rest, l, ow, c, es, fs, ys))

def done.own(c: Ss.Call, +l: Nat, +ow: Maybe<&2, S.Own>, +es: Es(), +fs: Es(), +ys: Ts(), +m: U32, h: N.Done.mode(Con{Nc.Runs(l, ow, c, es), ys}, m)) -> N.Done.mode(Con{Nc.Runs(l, ow, c, fs), ys}, m):
  match c h:
    case Ss.Call.done{_} h:
      h
    case Ss.Call.block{_, _, _, _} _:
      Unit{}
    case Ss.Call.eval{_, _} _:
      Unit{}
    case Ss.Call.apply{_, _, _, _} _:
      Unit{}
    case Ss.Call.call{_, _, _, _, _} _:
      Unit{}

def done(xs: Ts(), +l: Nat, +ow: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +fs: Es(), +ys: Ts(), +m: U32, h: N.Done.mode(At(xs, l, ow, c, es, ys), m)) -> N.Done.mode(At(xs, l, ow, c, fs, ys), m):
  match xs h:
    case Nil{} h:
      done.own(c, l, ow, es, fs, ys, m, h)
    case Con{_, _} h:
      h

# All together
# ------------

def owned(+a: Ns(), +b: Ns(), e: {a == b : Ns()}) -> Fw.Fewer(b, a):
  %e : Fw.Fewer(_, a)
  Fw.self(a)

# what the numbers of both are
def Same(+ts: Ts(), +us: Ts(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +l: Nat) -> Data:
  Gc.And(Gc.And(Wh.Buts(ts, us, l), Fw.Few(ts, us)), Gc.And(Fw.Fewer(N.Numbers(S.All{us, ss, ck}), N.Numbers(S.All{ts, ss, ck})), {N.Tasks.lefts(ts) == N.Tasks.lefts(us) : Ns()}))

# LEMMA
def same(+xs: Ts(), +l: Nat, +ow: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +ds: Es(), +ys: Ts(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>) -> Same(Mo.Fake(l, ds, At(xs, l, ow, c, es, ys)), At(xs, l, ow, c, More(es, ds), ys), ss, ck, l):
  +ts = At(xs, l, ow, c, es, ys)
  +us = At(xs, l, ow, c, More(es, ds), ys)
  +fk = Mo.Fake(l, ds, ts)
  +sd = S.Said.ids(ss)
  +e = {owns(xs, l, ow, c, es, More(es, ds), ys) : {S.Tasks.owns(ts) == S.Tasks.owns(us) : Ns()}}
  +f1 = {owned(S.Tasks.owns(ts), S.Tasks.owns(us), e) : Fw.Fewer(S.Tasks.owns(us), S.Tasks.owns(ts))}
  +f2 = {wants(xs, l, ow, c, es, ds, ys) : Fw.Fewer(S.Tasks.wants(us), S.Tasks.wants(fk))}
  ((Equal.trans(Ts(), Re.Tasks.but(fk, l), Re.Tasks.but(ts, l), Re.Tasks.but(us, l), Equal.sym(Ts(), Re.Tasks.but(ts, l), Re.Tasks.but(fk, l), Mo.fake.but(l, ds, ts)), but(xs, l, ow, c, es, More(es, ds), ys)), (f1, (f2, opens(xs, l, ow, c, es, ds, ys)))),
    (Fw.both(S.Tasks.owns(us), S.Tasks.owns(ts), On(S.Tasks.wants(us), sd), On(S.Tasks.wants(fk), sd), f1, Fw.both(S.Tasks.wants(us), S.Tasks.wants(fk), sd, sd, f2, Fw.self(sd))), lefts(xs, l, ow, c, es, More(es, ds), ys)))

def less.of(+ts: Ts(), +us: Ts(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +l: Nat, +m: U32, d: N.Done.mode(us, m), on: S.All.once(S.All{us, ss, ck}), h: Same(ts, us, ss, ck, l)) -> Fs.Less(ts, us, ss, ck, l, m):
  (a, (n, lf)) = h
  (a, (n, (lf, (d, on))))

# LEMMA
def less(+xs: Ts(), +l: Nat, +ow: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +ds: Es(), +ys: Ts(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +m: U32, d: N.Done.mode(At(xs, l, ow, c, es, ys), m), on: S.All.once(S.All{At(xs, l, ow, c, More(es, ds), ys), ss, ck})) ->
  Fs.Less(Mo.Fake(l, ds, At(xs, l, ow, c, es, ys)), At(xs, l, ow, c, More(es, ds), ys), ss, ck, l, m):
  less.of(Mo.Fake(l, ds, At(xs, l, ow, c, es, ys)), At(xs, l, ow, c, More(es, ds), ys), ss, ck, l, m, done(xs, l, ow, c, es, More(es, ds), ys, m, d), on, same(xs, l, ow, c, es, ds, ys, ss, ck))
