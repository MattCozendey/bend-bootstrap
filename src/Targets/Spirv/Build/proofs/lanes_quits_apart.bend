import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_all.bend as Al
import ./lanes_all_lists.bend as L
import ./lanes_all_proof.bend as P
import ./lanes_rest.bend as Re
import ./lanes_rest_whole.bend as Wh
import ./lanes_fewer.bend as Fw
import ./lanes_fewer_task.bend as Ft
import ./lanes_fewer_state.bend as Fs

# A lane leaves its entries
# =========================
#
# A lane that gives its work back says in the records that it offered that it does not need them. So it leaves these entries first (Nil in place of es), and the others want none of them: LEMMA apart.

def Nats() -> Data:
  List<&2, Nat>

def Tasks() -> Data:
  List<&2, S.Task>

def Es() -> Data:
  List<&2, S.Entry>

def At(+zs: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +p: S.Point, +es: Es(), +ys: Tasks()) -> Tasks():
  Al.Tasks.at(zs, Ft.Work(id, o, fs, l, p, es), ys)

# none of js is in ids
def Apart(js: Nats(), +ids: Nats()) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{+j, rest}:
      Gc.And({S.Nats.has(ids, j) == False{} : Bool}, Apart(rest, ids))

def no.sub(b: Bool, +xs: Nats(), +ys: Nats(), +id: Nat, +e: {S.Nats.has(xs, id) == b : Bool}, +f: Fw.Fewer(xs, ys), +n: {S.Nats.has(ys, id) == False{} : Bool}) -> {S.Nats.has(xs, id) == False{} : Bool}:
  match b:
    case False{}:
      e
    case True{}:
      K.ft({S.Nats.has(xs, id) == False{} : Bool}, Equal.trans(Bool, True{}, S.Nats.has(ys, id), False{}, Equal.sym(Bool, S.Nats.has(ys, id), True{}, Fw.has(xs, ys, id, f, e)), n))

def apart.list(js: Nats(), +as: Nats(), +bs: Nats(), +h: L.Once(L.On(as, L.On(js, bs)))) -> Apart(js, L.On(as, bs)):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      +more = {L.On(rest, bs) : Nats()}
      (no.sub(S.Nats.has(L.On(as, bs), j), L.On(as, bs), L.On(as, more), j, {==}, Fw.both(as, as, bs, more, Fw.self(as), Fw.behind(rest, bs, bs, Fw.self(bs))), L.none.has(L.On(as, more), j, L.rest.none(as, j, more, h))), apart.list(rest, as, bs, L.less.once(as, j, more, h)))

def wants.zero(+zs: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +p: S.Point, +ys: Tasks()) -> {S.Tasks.wants(At(zs, id, o, fs, l, p, Nil{}, ys)) == L.On(L.On(S.Tasks.wants(zs), S.Point.ids(p)), S.Tasks.wants(ys)) : Nats()}:
  %Equal.sym(Nats(), L.On(L.On(S.Tasks.wants(zs), S.Point.ids(p)), S.Tasks.wants(ys)), L.On(S.Tasks.wants(zs), L.On(S.Point.ids(p), S.Tasks.wants(ys))), L.on.on(S.Tasks.wants(zs), S.Point.ids(p), S.Tasks.wants(ys))) : {S.Tasks.wants(At(zs, id, o, fs, l, p, Nil{}, ys)) == _ : Nats()}
  P.wants.app(zs, Con{Ft.Work(id, o, fs, l, p, Nil{}), ys})

def wants.more(+zs: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +p: S.Point, +es: Es(), +ys: Tasks()) -> {S.Tasks.wants(At(zs, id, o, fs, l, p, es, ys)) == L.On(L.On(S.Tasks.wants(zs), S.Point.ids(p)), L.On(S.Entries.ids(es), S.Tasks.wants(ys))) : Nats()}:
  +k = {L.On(S.Entries.ids(es), S.Tasks.wants(ys)) : Nats()}
  %Equal.sym(Nats(), L.On(L.On(S.Tasks.wants(zs), S.Point.ids(p)), k), L.On(S.Tasks.wants(zs), L.On(S.Point.ids(p), k)), L.on.on(S.Tasks.wants(zs), S.Point.ids(p), k)) : {S.Tasks.wants(At(zs, id, o, fs, l, p, es, ys)) == _ : Nats()}
  P.wants.app(zs, Con{Ft.Work(id, o, fs, l, p, es), ys})

# LEMMA
def apart(+zs: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +p: S.Point, +es: Es(), +ys: Tasks(), +h: L.Once(S.Tasks.wants(At(zs, id, o, fs, l, p, es, ys)))) -> Apart(S.Entries.ids(es), S.Tasks.wants(At(zs, id, o, fs, l, p, Nil{}, ys))):
  %Equal.sym(Nats(), S.Tasks.wants(At(zs, id, o, fs, l, p, Nil{}, ys)), L.On(L.On(S.Tasks.wants(zs), S.Point.ids(p)), S.Tasks.wants(ys)), wants.zero(zs, id, o, fs, l, p, ys)) : Apart(S.Entries.ids(es), _)
  apart.list(S.Entries.ids(es), L.On(S.Tasks.wants(zs), S.Point.ids(p)), S.Tasks.wants(ys), (%wants.more(zs, id, o, fs, l, p, es, ys) : L.Once(_); h))

# The tasks without the entries
# -----------------------------

def owns(+zs: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +p: S.Point, +es: Es(), +ys: Tasks()) -> {S.Tasks.owns(At(zs, id, o, fs, l, p, es, ys)) == S.Tasks.owns(At(zs, id, o, fs, l, p, Nil{}, ys)) : Nats()}:
  P.owns.swap(zs, Ft.Work(id, o, fs, l, p, es), Ft.Work(id, o, fs, l, p, Nil{}), ys, {==})

def lanes(zs: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +p: S.Point, +es: Es(), +ys: Tasks()) -> {S.Tasks.lanes(At(zs, id, o, fs, l, p, es, ys)) == S.Tasks.lanes(At(zs, id, o, fs, l, p, Nil{}, ys)) : Nats()}:
  match zs:
    case Nil{}:
      {==}
    case Con{S.Task{_, +hd, _, _}, +rest}:
      Equal.cong(Nats(), Nats(), x => List.append(&2, Nat, S.Hand.lane(hd), x), S.Tasks.lanes(At(rest, id, o, fs, l, p, es, ys)), S.Tasks.lanes(At(rest, id, o, fs, l, p, Nil{}, ys)), lanes(rest, id, o, fs, l, p, es, ys))

def help(xs: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +p: S.Point, +es: Es(), +ys: Tasks(), h: S.Tasks.help(At(xs, id, o, fs, l, p, es, ys))) -> S.Tasks.help(At(xs, id, o, fs, l, p, Nil{}, ys)):
  match xs h:
    case Nil{} h:
      h
    case Con{S.Task{Some{_}, S.Hand.runs{_}, _, _}, +rest} h:
      help(rest, id, o, fs, l, p, es, ys, h)
    case Con{S.Task{Some{_}, S.Hand.leaves{_}, _, _}, +rest} h:
      help(rest, id, o, fs, l, p, es, ys, h)
    case Con{S.Task{Some{_}, S.Hand.left{}, _, _}, +rest} h:
      help(rest, id, o, fs, l, p, es, ys, h)
    case Con{S.Task{Some{_}, S.Hand.parks{}, _, _}, +rest} h:
      h
    case Con{S.Task{None{}, _, _, _}, +rest} h:
      h

def lead(t: S.Task, +xs: Tasks(), +ys: Tasks(), h: S.Tasks.lead(Con{t, xs})) -> S.Tasks.lead(Con{t, ys}):
  match t h:
    case S.Task{None{}, S.Hand.runs{_}, _, _} h:
      h
    case S.Task{None{}, S.Hand.parks{}, _, _} h:
      h
    case S.Task{None{}, S.Hand.leaves{_}, _, _} h:
      h
    case S.Task{None{}, S.Hand.left{}, _, _} h:
      h
    case S.Task{Some{_}, _, _, _} h:
      h

def few(+zs: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +p: S.Point, +es: Es(), +ys: Tasks()) -> Fw.Fewer(S.Tasks.wants(At(zs, id, o, fs, l, p, Nil{}, ys)), S.Tasks.wants(At(zs, id, o, fs, l, p, es, ys))):
  +as = {L.On(S.Tasks.wants(zs), S.Point.ids(p)) : Nats()}
  +bs = {S.Tasks.wants(ys) : Nats()}
  %Equal.sym(Nats(), S.Tasks.wants(At(zs, id, o, fs, l, p, Nil{}, ys)), L.On(as, bs), wants.zero(zs, id, o, fs, l, p, ys)) : Fw.Fewer(_, S.Tasks.wants(At(zs, id, o, fs, l, p, es, ys)))
  %Equal.sym(Nats(), S.Tasks.wants(At(zs, id, o, fs, l, p, es, ys)), L.On(as, L.On(S.Entries.ids(es), bs)), wants.more(zs, id, o, fs, l, p, es, ys)) : Fw.Fewer(L.On(as, bs), _)
  Fw.both(as, as, bs, L.On(S.Entries.ids(es), bs), Fw.self(as), Fw.behind(S.Entries.ids(es), bs, bs, Fw.self(bs)))

def once.list(js: Nats(), +as: Nats(), +bs: Nats(), +h: L.Once(L.On(as, L.On(js, bs)))) -> L.Once(L.On(as, bs)):
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      once.list(rest, as, bs, L.less.once(as, j, L.On(rest, bs), h))

def wants(+zs: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +p: S.Point, +es: Es(), +ys: Tasks(), +h: L.Once(S.Tasks.wants(At(zs, id, o, fs, l, p, es, ys)))) -> L.Once(S.Tasks.wants(At(zs, id, o, fs, l, p, Nil{}, ys))):
  %Equal.sym(Nats(), S.Tasks.wants(At(zs, id, o, fs, l, p, Nil{}, ys)), L.On(L.On(S.Tasks.wants(zs), S.Point.ids(p)), S.Tasks.wants(ys)), wants.zero(zs, id, o, fs, l, p, ys)) : L.Once(_)
  once.list(S.Entries.ids(es), L.On(S.Tasks.wants(zs), S.Point.ids(p)), S.Tasks.wants(ys), (%wants.more(zs, id, o, fs, l, p, es, ys) : L.Once(_); h))

# LEMMA
def once(+t: S.Task, +xs: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +p: S.Point, +es: Es(), +ys: Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, h: S.All.once(S.All{At(Con{t, xs}, id, o, fs, l, p, es, ys), ss, ck})) -> S.All.once(S.All{At(Con{t, xs}, id, o, fs, l, p, Nil{}, ys), ss, ck}):
  match h:
    case Tuple{+a, Tuple{+b, Tuple{+d, Tuple{+f, +w}}}}:
      +zs = {Con{t, xs} : Tasks()}
      (lead(t, At(xs, id, o, fs, l, p, es, ys), At(xs, id, o, fs, l, p, Nil{}, ys), a), (help(xs, id, o, fs, l, p, es, ys, b), ((%lanes(zs, id, o, fs, l, p, es, ys) : S.Yes(S.Nats.once(_)); d),
        ((%owns(zs, id, o, fs, l, p, es, ys) : S.Yes(S.Nats.once(List.append(&2, Nat, _, S.Said.ids(ss)))); f), wants(zs, id, o, fs, l, p, es, ys, w)))))

def open(+zs: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +p: S.Point, +es: Es(), +ys: Tasks()) -> Fw.Fewer(N.Tasks.open(At(zs, id, o, fs, l, p, Nil{}, ys)), N.Tasks.open(At(zs, id, o, fs, l, p, es, ys))):
  match zs:
    case Nil{}:
      Fw.behind(S.Entries.open(es), N.Tasks.open(ys), N.Tasks.open(ys), Fw.self(N.Tasks.open(ys)))
    case Con{S.Task{_, _, _, +ds}, +rest}:
      Fw.both(S.Entries.open(ds), S.Entries.open(ds), N.Tasks.open(At(rest, id, o, fs, l, p, Nil{}, ys)), N.Tasks.open(At(rest, id, o, fs, l, p, es, ys)), Fw.self(S.Entries.open(ds)), open(rest, id, o, fs, l, p, es, ys))

def numbers(+zs: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +p: S.Point, +es: Es(), +ys: Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>) -> Fw.Fewer(N.Numbers(S.All{At(zs, id, o, fs, l, p, Nil{}, ys), ss, ck}), N.Numbers(S.All{At(zs, id, o, fs, l, p, es, ys), ss, ck})):
  +ts = {At(zs, id, o, fs, l, p, es, ys) : Tasks()}
  +us = {At(zs, id, o, fs, l, p, Nil{}, ys) : Tasks()}
  +vs = S.Said.ids(ss)
  Fw.both(S.Tasks.owns(us), S.Tasks.owns(ts), List.append(&2, Nat, S.Tasks.wants(us), vs), List.append(&2, Nat, S.Tasks.wants(ts), vs), (%owns(zs, id, o, fs, l, p, es, ys) : Fw.Fewer(_, S.Tasks.owns(ts)); Fw.self(S.Tasks.owns(ts))), Fw.both(S.Tasks.wants(us), S.Tasks.wants(ts), vs, vs, few(zs, id, o, fs, l, p, es, ys), Fw.self(vs)))

# LEMMA
def less(+t: S.Task, +xs: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +p: S.Point, +es: Es(), +ys: Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +m: U32, dm: N.Done.mode(At(Con{t, xs}, id, o, fs, l, p, es, ys), m), on: S.All.once(S.All{At(Con{t, xs}, id, o, fs, l, p, es, ys), ss, ck})) ->
  Fs.Less(At(Con{t, xs}, id, o, fs, l, p, es, ys), At(Con{t, xs}, id, o, fs, l, p, Nil{}, ys), ss, ck, l, m):
  +zs = {Con{t, xs} : Tasks()}
  +ts = {At(zs, id, o, fs, l, p, es, ys) : Tasks()}
  +us = {At(zs, id, o, fs, l, p, Nil{}, ys) : Tasks()}
  +jn = {Ft.Join(zs, ys) : Tasks()}
  +vs = S.Said.ids(ss)
  +ow = {(%owns(zs, id, o, fs, l, p, es, ys) : Fw.Fewer(_, S.Tasks.owns(ts)); Fw.self(S.Tasks.owns(ts))) : Fw.Fewer(S.Tasks.owns(us), S.Tasks.owns(ts))}
  ((Equal.trans(Tasks(), Re.Tasks.but(ts, l), Re.Tasks.but(jn, l), Re.Tasks.but(us, l), Ft.buts(zs, id, o, fs, l, p, es, ys), Equal.sym(Tasks(), Re.Tasks.but(us, l), Re.Tasks.but(jn, l), Ft.buts(zs, id, o, fs, l, p, Nil{}, ys))), (ow, (few(zs, id, o, fs, l, p, es, ys), open(zs, id, o, fs, l, p, es, ys)))),
    (Fw.both(S.Tasks.owns(us), S.Tasks.owns(ts), List.append(&2, Nat, S.Tasks.wants(us), vs), List.append(&2, Nat, S.Tasks.wants(ts), vs), ow, Fw.both(S.Tasks.wants(us), S.Tasks.wants(ts), vs, vs, few(zs, id, o, fs, l, p, es, ys), Fw.self(vs))),
      (Equal.trans(Nats(), N.Tasks.lefts(ts), N.Tasks.lefts(jn), N.Tasks.lefts(us), Ft.lefts(zs, id, o, fs, l, p, es, ys), Equal.sym(Nats(), N.Tasks.lefts(us), N.Tasks.lefts(jn), Ft.lefts(zs, id, o, fs, l, p, Nil{}, ys))), (dm, once(t, xs, id, o, fs, l, p, es, ys, ss, ck, on)))))

# LEMMA
def apart.all(+zs: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +p: S.Point, +es: Es(), +ys: Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, h: S.All.once(S.All{At(zs, id, o, fs, l, p, es, ys), ss, ck})) -> Apart(S.Entries.ids(es), S.Tasks.wants(At(zs, id, o, fs, l, p, Nil{}, ys))):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, +w}}}}:
      apart(zs, id, o, fs, l, p, es, ys, w)

# LEMMA. The tasks of the other lanes are the same
def buts(+zs: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +p: S.Point, +es: Es(), +ys: Tasks()) -> Wh.Buts(At(zs, id, o, fs, l, p, es, ys), At(zs, id, o, fs, l, p, Nil{}, ys), l):
  Equal.trans(Tasks(), Re.Tasks.but(At(zs, id, o, fs, l, p, es, ys), l), Re.Tasks.but(Ft.Join(zs, ys), l), Re.Tasks.but(At(zs, id, o, fs, l, p, Nil{}, ys), l), Ft.buts(zs, id, o, fs, l, p, es, ys), Equal.sym(Tasks(), Re.Tasks.but(At(zs, id, o, fs, l, p, Nil{}, ys), l), Re.Tasks.but(Ft.Join(zs, ys), l), Ft.buts(zs, id, o, fs, l, p, Nil{}, ys)))
