# The task of a lane that quits, without its entries
# ==================================================
#
# The lane marks the records of its entries (the words 9 and 10), and while its task stands these are wanted ones, whose words 9 and 10 are 0 (Record.needed of ./lanes_now.bend). So the rest of the state is carried over the save with the bare task: the same offer and the same hand, and no entries.
# LEMMA less: the bare task is a change as Less of ./lanes_fewer_state.bend. LEMMA nones: no record of an entry is wanted by the tasks with the bare one.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Machine/group.bend as G
import ./lanes_all.bend as Al
import ./lanes_all_lists.bend as Ls
import ./lanes_all_more.bend as Am
import ./lanes_all_proof.bend as P
import ./lanes_fewer.bend as Fw
import ./lanes_fewer_state.bend as Fs
import ./lanes_fewer_task.bend as Ft
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_state.bend as S

def Nats() -> Data:
  List<&2, Nat>

def Es() -> Data:
  List<&2, S.Entry>

def Ts() -> Data:
  List<&2, S.Task>

def At(+zs: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +p: S.Point, +es: Es(), +ys: Ts()) -> Ts():
  Al.Tasks.at(zs, Ft.Work(id, o, fs, l, p, es), ys)

# What they have
# --------------

def owns.same(+zs: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +p: S.Point, +es: Es(), +ys: Ts()) -> {S.Tasks.owns(At(zs, id, o, fs, l, p, es, ys)) == S.Tasks.owns(At(zs, id, o, fs, l, p, Nil{}, ys)) : Nats()}:
  P.owns.swap(zs, Ft.Work(id, o, fs, l, p, es), Ft.Work(id, o, fs, l, p, Nil{}), ys, {==})

def fewer.same(+a: Nats(), +b: Nats(), e: {a == b : Nats()}) -> Fw.Fewer(b, a):
  %e : Fw.Fewer(_, a)
  Fw.self(a)

def wants(zs: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +p: S.Point, +es: Es(), +ys: Ts()) -> Fw.Fewer(S.Tasks.wants(At(zs, id, o, fs, l, p, Nil{}, ys)), S.Tasks.wants(At(zs, id, o, fs, l, p, es, ys))):
  match zs:
    case Nil{}:
      +w = S.Tasks.wants(ys)
      Fw.both(S.Point.ids(p), S.Point.ids(p), w, List.append(&2, Nat, S.Entries.ids(es), w), Fw.self(S.Point.ids(p)), Fw.behind(S.Entries.ids(es), w, w, Fw.self(w)))
    case Con{S.Task{_, _, +q, +ds}, +rest}:
      +a = S.Tasks.wants(At(rest, id, o, fs, l, p, Nil{}, ys))
      +b = S.Tasks.wants(At(rest, id, o, fs, l, p, es, ys))
      Fw.both(S.Point.ids(q), S.Point.ids(q), List.append(&2, Nat, S.Entries.ids(ds), a), List.append(&2, Nat, S.Entries.ids(ds), b), Fw.self(S.Point.ids(q)), Fw.both(S.Entries.ids(ds), S.Entries.ids(ds), a, b, Fw.self(S.Entries.ids(ds)), wants(rest, id, o, fs, l, p, es, ys)))

def open(zs: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +p: S.Point, +es: Es(), +ys: Ts()) -> Fw.Fewer(N.Tasks.open(At(zs, id, o, fs, l, p, Nil{}, ys)), N.Tasks.open(At(zs, id, o, fs, l, p, es, ys))):
  match zs:
    case Nil{}:
      Fw.behind(S.Entries.open(es), N.Tasks.open(ys), N.Tasks.open(ys), Fw.self(N.Tasks.open(ys)))
    case Con{S.Task{_, _, _, +ds}, +rest}:
      Fw.both(S.Entries.open(ds), S.Entries.open(ds), N.Tasks.open(At(rest, id, o, fs, l, p, Nil{}, ys)), N.Tasks.open(At(rest, id, o, fs, l, p, es, ys)), Fw.self(S.Entries.open(ds)), open(rest, id, o, fs, l, p, es, ys))

def few(+zs: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +p: S.Point, +es: Es(), +ys: Ts()) -> Fw.Few(At(zs, id, o, fs, l, p, es, ys), At(zs, id, o, fs, l, p, Nil{}, ys)):
  (fewer.same(S.Tasks.owns(At(zs, id, o, fs, l, p, es, ys)), S.Tasks.owns(At(zs, id, o, fs, l, p, Nil{}, ys)), owns.same(zs, id, o, fs, l, p, es, ys)), (wants(zs, id, o, fs, l, p, es, ys), open(zs, id, o, fs, l, p, es, ys)))

def numbers(+zs: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +p: S.Point, +es: Es(), +ys: Ts(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>) -> Fw.Fewer(N.Numbers(S.All{At(zs, id, o, fs, l, p, Nil{}, ys), ss, ck}), N.Numbers(S.All{At(zs, id, o, fs, l, p, es, ys), ss, ck})):
  +a = At(zs, id, o, fs, l, p, es, ys)
  +b = At(zs, id, o, fs, l, p, Nil{}, ys)
  +vs = S.Said.ids(ss)
  Fw.both(S.Tasks.owns(b), S.Tasks.owns(a), List.append(&2, Nat, S.Tasks.wants(b), vs), List.append(&2, Nat, S.Tasks.wants(a), vs), fewer.same(S.Tasks.owns(a), S.Tasks.owns(b), owns.same(zs, id, o, fs, l, p, es, ys)), Fw.both(S.Tasks.wants(b), S.Tasks.wants(a), vs, vs, wants(zs, id, o, fs, l, p, es, ys), Fw.self(vs)))

def buts(+zs: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +p: S.Point, +es: Es(), +ys: Ts()) -> {Re.Tasks.but(At(zs, id, o, fs, l, p, es, ys), l) == Re.Tasks.but(At(zs, id, o, fs, l, p, Nil{}, ys), l) : Ts()}:
  +m = Re.Tasks.but(Ft.Join(zs, ys), l)
  Equal.trans(Ts(), Re.Tasks.but(At(zs, id, o, fs, l, p, es, ys), l), m, Re.Tasks.but(At(zs, id, o, fs, l, p, Nil{}, ys), l), Ft.buts(zs, id, o, fs, l, p, es, ys), Equal.sym(Ts(), Re.Tasks.but(At(zs, id, o, fs, l, p, Nil{}, ys), l), m, Ft.buts(zs, id, o, fs, l, p, Nil{}, ys)))

def lefts(+zs: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +p: S.Point, +es: Es(), +ys: Ts()) -> {N.Tasks.lefts(At(zs, id, o, fs, l, p, es, ys)) == N.Tasks.lefts(At(zs, id, o, fs, l, p, Nil{}, ys)) : Nats()}:
  +m = N.Tasks.lefts(Ft.Join(zs, ys))
  Equal.trans(Nats(), N.Tasks.lefts(At(zs, id, o, fs, l, p, es, ys)), m, N.Tasks.lefts(At(zs, id, o, fs, l, p, Nil{}, ys)), Ft.lefts(zs, id, o, fs, l, p, es, ys), Equal.sym(Nats(), N.Tasks.lefts(At(zs, id, o, fs, l, p, Nil{}, ys)), m, Ft.lefts(zs, id, o, fs, l, p, Nil{}, ys)))

# All numbers are there once
# --------------------------

def few.ids(p: S.Point, +xs: Nats()) -> Al.Few(Ls.On(S.Point.ids(p), Nil{}), Ls.On(S.Point.ids(p), xs)):
  match p:
    case S.Point.waits{+i, _, _, _}:
      %Equal.sym(Bool, Nat.is_eq(i, i), True{}, K.eq.refl(i)) : {(Nat.is_le(Nat.add(Bool.pick(Nat, _, 1n, 0n), 0n), Nat.add(Bool.pick(Nat, _, 1n, 0n), Al.Count(xs, i))) && True{}) == True{} : Bool}
      {==}
    case S.Point.call{_}:
      {==}

def lanes.same(+zs: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +p: S.Point, +es: Es(), +ys: Ts()) -> {S.Tasks.lanes(At(zs, id, o, fs, l, p, es, ys)) == S.Tasks.lanes(At(zs, id, o, fs, l, p, Nil{}, ys)) : Nats()}:
  +m = Ls.On(S.Tasks.lanes(zs), Con{l, S.Tasks.lanes(ys)})
  Equal.trans(Nats(), S.Tasks.lanes(At(zs, id, o, fs, l, p, es, ys)), m, S.Tasks.lanes(At(zs, id, o, fs, l, p, Nil{}, ys)), P.lanes.at(zs, Ft.Work(id, o, fs, l, p, es), ys), Equal.sym(Nats(), S.Tasks.lanes(At(zs, id, o, fs, l, p, Nil{}, ys)), m, P.lanes.at(zs, Ft.Work(id, o, fs, l, p, Nil{}), ys)))

def once(+t: S.Task, +xs: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +p: S.Point, +es: Es(), +ys: Ts(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, h: S.All.once(S.All{At(Con{t, xs}, id, o, fs, l, p, es, ys), ss, ck})) -> S.All.once(S.All{At(Con{t, xs}, id, o, fs, l, p, Nil{}, ys), ss, ck}):
  match h:
    case Tuple{+a, Tuple{+b, Tuple{+c, Tuple{+d, +e}}}}:
      +zs = {Con{t, xs} : Ts()}
      +w = {Ft.Work(id, o, fs, l, p, es) : S.Task}
      +u = {Ft.Work(id, o, fs, l, p, Nil{}) : S.Task}
      (P.lead.swap(zs, w, u, ys, {==}, Unit{}, a), (P.help.rest(zs, w, u, ys, {==}, Unit{}, b), ((%lanes.same(zs, id, o, fs, l, p, es, ys) : S.Yes(S.Nats.once(_)); c),
        ((%owns.same(zs, id, o, fs, l, p, es, ys) : S.Yes(S.Nats.once(List.append(&2, Nat, _, S.Said.ids(ss)))); d), P.wants.once(zs, w, u, ys, few.ids(p, S.Entries.ids(es)), e)))))

# LEMMA
def less(+t: S.Task, +xs: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +p: S.Point, +es: Es(), +ys: Ts(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +m: U32, dm: N.Done.mode(Con{t, Nil{}}, m), on: S.All.once(S.All{At(Con{t, xs}, id, o, fs, l, p, es, ys), ss, ck})) ->
  Fs.Less(At(Con{t, xs}, id, o, fs, l, p, es, ys), At(Con{t, xs}, id, o, fs, l, p, Nil{}, ys), ss, ck, l, m):
  +zs = {Con{t, xs} : Ts()}
  ((buts(zs, id, o, fs, l, p, es, ys), few(zs, id, o, fs, l, p, es, ys)), (numbers(zs, id, o, fs, l, p, es, ys, ss, ck), (lefts(zs, id, o, fs, l, p, es, ys), (dm, once(t, xs, id, o, fs, l, p, es, ys, ss, ck, on)))))

# Nobody else wants the records of the entries
# --------------------------------------------

def Nones(es: Es(), +bs: Nats()) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{S.Entry.closed{_, _}, rest}:
      Nones(rest, bs)
    case Con{S.Entry{id, _, _, _}, rest}:
      Gc.And({S.Nats.has(bs, id) == False{} : Bool}, Nones(rest, bs))

def one.left(a: Nat, p: Nat, e: Nat, y: Nat, h: Gc.Le(Nat.add(a, Nat.add(Nat.add(p, 1n+e), y)), 1n)) -> {Nat.add(a, Nat.add(Nat.add(p, 0n), y)) == 0n : Nat}:
  match a p e y h:
    case 0n 0n 0n 0n _:
      {==}
    case 0n 0n 0n 1n+y h:
      K.ff({1n+y == 0n : Nat}, h)
    case 0n 0n 1n+e +y h:
      K.ff({y == 0n : Nat}, h)
    case 0n 1n+0n e +y h:
      K.ff({1n+y == 0n : Nat}, h)
    case 0n 2n++p e +y h:
      K.ff({2n+Nat.add(Nat.add(p, 0n), y) == 0n : Nat}, h)
    case 1n+0n 0n e +y h:
      K.ff({1n+y == 0n : Nat}, h)
    case 1n+0n 1n++p e +y h:
      K.ff({2n+Nat.add(Nat.add(p, 0n), y) == 0n : Nat}, h)
    case 2n++a +p e +y h:
      K.ff({2n+Nat.add(a, Nat.add(Nat.add(p, 0n), y)) == 0n : Nat}, h)

# the count of the bare tasks, and with the entries ms
def count(+a: Nats(), +p: Nats(), +ms: Nats(), +y: Nats(), +x: Nat) -> {Al.Count(Ls.On(a, Ls.On(Ls.On(p, ms), y)), x) == Nat.add(Al.Count(a, x), Nat.add(Nat.add(Al.Count(p, x), Al.Count(ms, x)), Al.Count(y, x))) : Nat}:
  %Ls.count.app(p, ms, x) : {Al.Count(Ls.On(a, Ls.On(Ls.On(p, ms), y)), x) == Nat.add(Al.Count(a, x), Nat.add(_, Al.Count(y, x))) : Nat}
  Ls.count.three(a, Ls.On(p, ms), y, x)

def none.of(e: Nat, +a: Nats(), +p: Nats(), +ms: Nats(), +y: Nats(), +x: Nat, +q: {Al.Count(ms, x) == e : Nat}, +h: S.Yes(S.Nats.has(ms, x)), +k: Ls.Once(Ls.On(a, Ls.On(Ls.On(p, ms), y)))) -> {S.Nats.has(Ls.On(a, Ls.On(Ls.On(p, Nil{}), y)), x) == False{} : Bool}:
  match e:
    case 0n:
      K.ft({S.Nats.has(Ls.On(a, Ls.On(Ls.On(p, Nil{}), y)), x) == False{} : Bool}, Equal.trans(Bool, True{}, S.Nats.has(ms, x), False{}, Equal.sym(Bool, S.Nats.has(ms, x), True{}, h), Ls.none.has(ms, x, q)))
    case 1n++e:
      +ca = Al.Count(a, x)
      +cp = Al.Count(p, x)
      +cy = Al.Count(y, x)
      Ls.none.has(Ls.On(a, Ls.On(Ls.On(p, Nil{}), y)), x, Equal.trans(Nat, Al.Count(Ls.On(a, Ls.On(Ls.On(p, Nil{}), y)), x), Nat.add(ca, Nat.add(Nat.add(cp, 0n), cy)), 0n, count(a, p, Nil{}, y, x),
        one.left(ca, cp, e, cy, (%q : Gc.Le(Nat.add(ca, Nat.add(Nat.add(cp, _), cy)), 1n); (%count(a, p, ms, y, x) : Gc.Le(_, 1n); Ls.once.count(Ls.On(a, Ls.On(Ls.On(p, ms), y)), x, k))))))

def has.more(c: Bool, +rest: Nats(), +x: Nat, h: S.Yes(S.Nats.has(rest, x))) -> S.Yes(Bool.or(c, S.Nats.has(rest, x))):
  match c:
    case True{}:
      {==}
    case False{}:
      h

def nones.of(es: Es(), +ms: Nats(), +a: Nats(), +p: Nats(), +y: Nats(), f: Fw.Fewer(S.Entries.ids(es), ms), +k: Ls.Once(Ls.On(a, Ls.On(Ls.On(p, ms), y)))) -> Nones(es, Ls.On(a, Ls.On(Ls.On(p, Nil{}), y))):
  match es f:
    case Nil{} _:
      Unit{}
    case Con{S.Entry.closed{_, _}, +rest} f:
      nones.of(rest, ms, a, p, y, f, k)
    case Con{S.Entry{+i, _, _, _}, +rest} Tuple{+b, f}:
      (none.of(Al.Count(ms, i), a, p, ms, y, i, {==}, b, k), nones.of(rest, ms, a, p, y, f, k))

# LEMMA
def nones(+zs: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +p: S.Point, +es: Es(), +ys: Ts(), +k: Ls.Once(S.Tasks.wants(At(zs, id, o, fs, l, p, es, ys)))) -> Nones(es, S.Tasks.wants(At(zs, id, o, fs, l, p, Nil{}, ys))):
  %Equal.sym(Nats(), S.Tasks.wants(At(zs, id, o, fs, l, p, Nil{}, ys)), Ls.On(S.Tasks.wants(zs), Ls.On(Ls.On(S.Point.ids(p), Nil{}), S.Tasks.wants(ys))), P.wants.at(zs, Ft.Work(id, o, fs, l, p, Nil{}), ys)) : Nones(es, _)
  nones.of(es, S.Entries.ids(es), S.Tasks.wants(zs), S.Point.ids(p), S.Tasks.wants(ys), Fw.self(S.Entries.ids(es)), (%P.wants.at(zs, Ft.Work(id, o, fs, l, p, es), ys) : Ls.Once(_); k))
