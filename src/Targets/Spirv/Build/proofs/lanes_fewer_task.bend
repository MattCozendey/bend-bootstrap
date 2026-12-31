import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Machine/group.bend as G
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_all.bend as Al
import ./lanes_all_lists.bend as L
import ./lanes_all_proof.bend as P
import ./lanes_given_up.bend as Gu
import ./lanes_rest.bend as Re
import ./lanes_fewer.bend as Fw

# The task of a lane goes away
# ============================
#
# The premises of ./lanes_fewer.bend, for the task of a lane that gives its work back: fewer numbers, the same flags, and the same tasks of all other lanes (but, as the holes of ./lanes_rest.bend).

def Nats() -> Data:
  List<&2, Nat>

def Tasks() -> Data:
  List<&2, S.Task>

def Join(+xs: Tasks(), +ys: Tasks()) -> Tasks():
  List.append(&2, S.Task, xs, ys)

# the work of the lane l
def Work(+id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +p: S.Point, +es: List<&2, S.Entry>) -> S.Task:
  Gu.Work(id, o, fs, S.Hand.runs{l}, p, es)

# Numbers
# -------

def owns(+zs: Tasks(), +w: S.Task, +ys: Tasks()) -> Fw.Fewer(S.Tasks.owns(Join(zs, ys)), S.Tasks.owns(Al.Tasks.at(zs, w, ys))):
  %Equal.sym(Nats(), S.Tasks.owns(Join(zs, ys)), L.On(S.Tasks.owns(zs), S.Tasks.owns(ys)), P.owns.app(zs, ys)) : Fw.Fewer(_, S.Tasks.owns(Al.Tasks.at(zs, w, ys)))
  %Equal.sym(Nats(), S.Tasks.owns(Al.Tasks.at(zs, w, ys)), L.On(S.Tasks.owns(zs), L.On(P.Own.ids(Al.Task.own(w)), S.Tasks.owns(ys))), P.owns.at(zs, w, ys)) : Fw.Fewer(L.On(S.Tasks.owns(zs), S.Tasks.owns(ys)), _)
  Fw.middle(S.Tasks.owns(zs), P.Own.ids(Al.Task.own(w)), S.Tasks.owns(ys))

def wants(+zs: Tasks(), +w: S.Task, +ys: Tasks()) -> Fw.Fewer(S.Tasks.wants(Join(zs, ys)), S.Tasks.wants(Al.Tasks.at(zs, w, ys))):
  %Equal.sym(Nats(), S.Tasks.wants(Join(zs, ys)), L.On(S.Tasks.wants(zs), S.Tasks.wants(ys)), P.wants.app(zs, ys)) : Fw.Fewer(_, S.Tasks.wants(Al.Tasks.at(zs, w, ys)))
  %Equal.sym(Nats(), S.Tasks.wants(Al.Tasks.at(zs, w, ys)), L.On(S.Tasks.wants(zs), L.On(Al.Task.wants(w), S.Tasks.wants(ys))), P.wants.at(zs, w, ys)) : Fw.Fewer(L.On(S.Tasks.wants(zs), S.Tasks.wants(ys)), _)
  Fw.middle(S.Tasks.wants(zs), Al.Task.wants(w), S.Tasks.wants(ys))

def open(zs: Tasks(), +w: S.Task, +ys: Tasks()) -> Fw.Fewer(N.Tasks.open(Join(zs, ys)), N.Tasks.open(Al.Tasks.at(zs, w, ys))):
  match zs w:
    case Nil{} S.Task{_, _, _, +es}:
      Fw.behind(S.Entries.open(es), N.Tasks.open(ys), N.Tasks.open(ys), Fw.self(N.Tasks.open(ys)))
    case Con{S.Task{_, _, _, +es}, +rest} +w:
      Fw.both(S.Entries.open(es), S.Entries.open(es), N.Tasks.open(Join(rest, ys)), N.Tasks.open(Al.Tasks.at(rest, w, ys)), Fw.self(S.Entries.open(es)), open(rest, w, ys))

# LEMMA
def few(+zs: Tasks(), +w: S.Task, +ys: Tasks()) -> Fw.Few(Al.Tasks.at(zs, w, ys), Join(zs, ys)):
  (owns(zs, w, ys), (wants(zs, w, ys), open(zs, w, ys)))

# LEMMA: the numbers of all records that count
def numbers(+zs: Tasks(), +w: S.Task, +ys: Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>) -> Fw.Fewer(N.Numbers(S.All{Join(zs, ys), ss, ck}), N.Numbers(S.All{Al.Tasks.at(zs, w, ys), ss, ck})):
  +a = Al.Tasks.at(zs, w, ys)
  +b = Join(zs, ys)
  +vs = S.Said.ids(ss)
  Fw.both(S.Tasks.owns(b), S.Tasks.owns(a), List.append(&2, Nat, S.Tasks.wants(b), vs), List.append(&2, Nat, S.Tasks.wants(a), vs), owns(zs, w, ys), Fw.both(S.Tasks.wants(b), S.Tasks.wants(a), vs, vs, wants(zs, w, ys), Fw.self(vs)))

# The flags
# ---------

# LEMMA: the lane had not said that it leaves
def lefts(zs: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +p: S.Point, +es: List<&2, S.Entry>, +ys: Tasks()) -> {N.Tasks.lefts(Al.Tasks.at(zs, Work(id, o, fs, l, p, es), ys)) == N.Tasks.lefts(Join(zs, ys)) : Nats()}:
  match zs:
    case Nil{}:
      {==}
    case Con{S.Task{+own, S.Hand.runs{+k}, +q, +ds}, +rest}:
      lefts(rest, id, o, fs, l, p, es, ys)
    case Con{S.Task{+own, S.Hand.parks{}, +q, +ds}, +rest}:
      lefts(rest, id, o, fs, l, p, es, ys)
    case Con{S.Task{+own, S.Hand.leaves{+k}, S.Point.call{+c}, +ds}, +rest}:
      lefts(rest, id, o, fs, l, p, es, ys)
    case Con{S.Task{+own, S.Hand.left{}, S.Point.call{+c}, +ds}, +rest}:
      lefts(rest, id, o, fs, l, p, es, ys)
    case Con{S.Task{+own, S.Hand.leaves{+k}, S.Point.waits{+i, +q, +r, +gs}, +ds}, +rest}:
      Equal.cong(Nats(), Nats(), x => Con{i, x}, N.Tasks.lefts(Al.Tasks.at(rest, Work(id, o, fs, l, p, es), ys)), N.Tasks.lefts(Join(rest, ys)), lefts(rest, id, o, fs, l, p, es, ys))
    case Con{S.Task{+own, S.Hand.left{}, S.Point.waits{+i, +q, +r, +gs}, +ds}, +rest}:
      Equal.cong(Nats(), Nats(), x => Con{i, x}, N.Tasks.lefts(Al.Tasks.at(rest, Work(id, o, fs, l, p, es), ys)), N.Tasks.lefts(Join(rest, ys)), lefts(rest, id, o, fs, l, p, es, ys))

# The other tasks
# ---------------

def gone(+l: Nat, +r: Tasks(), +w: S.Task) -> {Bool.pick(Tasks(), Bool.not(Bool.or(Nat.is_eq(l, l), False{})), Con{w, r}, r) == r : Tasks()}:
  %Equal.sym(Bool, Nat.is_eq(l, l), True{}, K.eq.refl(l)) : {Bool.pick(Tasks(), Bool.not(Bool.or(_, False{})), Con{w, r}, r) == r : Tasks()}
  {==}

# LEMMA
def buts(zs: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +p: S.Point, +es: List<&2, S.Entry>, +ys: Tasks()) -> {Re.Tasks.but(Al.Tasks.at(zs, Work(id, o, fs, l, p, es), ys), l) == Re.Tasks.but(Join(zs, ys), l) : Tasks()}:
  match zs:
    case Nil{}:
      gone(l, Re.Tasks.but(ys, l), Work(id, o, fs, l, p, es))
    case Con{S.Task{+own, +h, +q, +ds}, +rest}:
      Equal.cong(Tasks(), Tasks(), r => Bool.pick(Tasks(), Re.Hand.not(Re.Hand.lanes(h), l), Con{S.Task{own, h, q, ds}, r}, r), Re.Tasks.but(Al.Tasks.at(rest, Work(id, o, fs, l, p, es), ys), l), Re.Tasks.but(Join(rest, ys), l), buts(rest, id, o, fs, l, p, es, ys))
