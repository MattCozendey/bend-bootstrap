# The tasks that the lane has in its hand, behind a jump
# =======================================================
#
# The lane l has one task, Runs of ./lanes_next_call.bend, and the first lane may have parked the program too. LEMMA own: when both hold, then all tasks that l has in its hand hold (Tasks.own of ./lanes_fewer_state.bend, and
# of ./lanes_rest_all.bend by al).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as Lo
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ./lanes_state.bend as S
import ./lanes_all.bend as Al
import ./lanes_all_lists.bend as Ls
import ./lanes_all_proof.bend as P
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Ra
import ./lanes_next_call.bend as Nc
import ./lanes_fewer_state.bend as Fs
import ./lanes_quits_state.bend as Qu

def Tasks() -> Data:
  List<&2, S.Task>

def Nats() -> Data:
  List<&2, Nat>

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# Without the task of the lane
# ----------------------------

def out.help(zs: Tasks(), +u: S.Task, +ys: Tasks(), h: S.Tasks.help(Al.Tasks.at(zs, u, ys))) -> S.Tasks.help(List.append(&2, S.Task, zs, ys)):
  match zs u h:
    case Nil{} S.Task{Some{_}, S.Hand.runs{_}, _, _} h:
      h
    case Nil{} S.Task{Some{_}, S.Hand.leaves{_}, _, _} h:
      h
    case Nil{} S.Task{Some{_}, S.Hand.left{}, _, _} h:
      h
    case Nil{} S.Task{Some{_}, S.Hand.parks{}, _, _} h:
      Empty.absurd(S.Tasks.help(List.append(&2, S.Task, Nil{}, ys)), h)
    case Nil{} S.Task{None{}, _, _, _} h:
      Empty.absurd(S.Tasks.help(List.append(&2, S.Task, Nil{}, ys)), h)
    case Con{S.Task{Some{_}, S.Hand.runs{_}, _, _}, +rest} +u h:
      out.help(rest, u, ys, h)
    case Con{S.Task{Some{_}, S.Hand.leaves{_}, _, _}, +rest} +u h:
      out.help(rest, u, ys, h)
    case Con{S.Task{Some{_}, S.Hand.left{}, _, _}, +rest} +u h:
      out.help(rest, u, ys, h)
    case Con{S.Task{Some{+w}, S.Hand.parks{}, +p, +es}, +rest} +u h:
      Empty.absurd(S.Tasks.help(List.append(&2, S.Task, Con{S.Task{Some{w}, S.Hand.parks{}, p, es}, rest}, ys)), h)
    case Con{S.Task{None{}, +k, +p, +es}, +rest} +u h:
      Empty.absurd(S.Tasks.help(List.append(&2, S.Task, Con{S.Task{None{}, k, p, es}, rest}, ys)), h)

def out.lead(+t0: S.Task, +zs: Tasks(), +u: S.Task, +ys: Tasks(), h: S.Tasks.lead(Con{t0, Al.Tasks.at(zs, u, ys)})) -> S.Tasks.lead(Con{t0, List.append(&2, S.Task, zs, ys)}):
  match t0 h:
    case S.Task{None{}, S.Hand.runs{_}, _, _} h:
      h
    case S.Task{None{}, S.Hand.parks{}, _, _} h:
      h
    case S.Task{None{}, S.Hand.leaves{+k}, +p, +es} h:
      Empty.absurd(S.Tasks.lead(Con{S.Task{None{}, S.Hand.leaves{k}, p, es}, List.append(&2, S.Task, zs, ys)}), h)
    case S.Task{None{}, S.Hand.left{}, +p, +es} h:
      Empty.absurd(S.Tasks.lead(Con{S.Task{None{}, S.Hand.left{}, p, es}, List.append(&2, S.Task, zs, ys)}), h)
    case S.Task{Some{+w}, +k, +p, +es} h:
      Empty.absurd(S.Tasks.lead(Con{S.Task{Some{w}, k, p, es}, List.append(&2, S.Task, zs, ys)}), h)

# no other task is of the lane
def no.lane(+zs: Tasks(), +ys: Tasks(), +own: Maybe<&2, S.Own>, +l: Nat, +c: Ss.Call, +es: List<&2, S.Entry>, +k: Ls.Once(S.Tasks.lanes(Al.Tasks.at(zs, Nc.Runs(l, own, c, es), ys)))) -> No(S.Nats.has(S.Tasks.lanes(List.append(&2, S.Task, zs, ys)), l)):
  +w = {Nc.Runs(l, own, c, es) : S.Task}
  +k1 = {(%P.lanes.at(zs, w, ys) : Ls.Once(_); k) : Ls.Once(Ls.On(S.Tasks.lanes(zs), Con{l, S.Tasks.lanes(ys)}))}
  %Equal.sym(Nats(), S.Tasks.lanes(List.append(&2, S.Task, zs, ys)), Ls.On(S.Tasks.lanes(zs), S.Tasks.lanes(ys)), P.lanes.app(zs, ys)) : No(S.Nats.has(_, l))
  Ls.none.has(Ls.On(S.Tasks.lanes(zs), S.Tasks.lanes(ys)), l, Ls.rest.none(S.Tasks.lanes(zs), l, S.Tasks.lanes(ys), k1))

# With it
# -------

def insert(zs: Tasks(), +u: S.Task, +ys: Tasks(), +i: Fs.Far(), +l: Nat, +t: N.Turn, +said: Nats(), +cs: S.Cells, +bs: Mm.Buffers, r: Fs.Tasks.own(Con{u, Nil{}}, i, l, t, said, cs, bs), h: Fs.Tasks.own(List.append(&2, S.Task, zs, ys), i, l, t, said, cs, bs)) -> Fs.Tasks.own(Al.Tasks.at(zs, u, ys), i, l, t, said, cs, bs):
  match zs u r h:
    case Nil{} S.Task{_, _, _, _} Tuple{x, _} h:
      (x, h)
    case Con{S.Task{_, _, _, _}, +rest} +u r Tuple{a, b}:
      (a, insert(rest, u, ys, i, l, t, said, cs, bs, r, b))

# the place of the program, when the first lane had parked it and works for another task
def Parks(l: Nat, u: S.Task, +i: Fs.Far(), +t: N.Turn, +said: Nats(), +cs: S.Cells, +bs: Mm.Buffers) -> Data:
  match l u:
    case 0n S.Task{+own, S.Hand.parks{}, +p, +es}:
      N.Task.now.far(i, t, 1n, said, cs, bs, S.Task{own, S.Hand.parks{}, p, es})
    case _ _:
      Unit

def Parked(+l: Nat, xs: Tasks(), +i: Fs.Far(), +t: N.Turn, +said: Nats(), +cs: S.Cells, +bs: Mm.Buffers) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{u, _}:
      Parks(l, u, i, t, said, cs, bs)

def own.tasks(t0: S.Task, l: Nat, +more: Tasks(), +i: Fs.Far(), +t: N.Turn, +said: Nats(), +cs: S.Cells, +bs: Mm.Buffers, le: S.Tasks.lead(Con{t0, more}), he: S.Tasks.help(more), +n: No(S.Nats.has(S.Tasks.lanes(Con{t0, more}), l)), pk: Parks(l, t0, i, t, said, cs, bs)) -> Fs.Tasks.own(Con{t0, more}, i, l, t, said, cs, bs):
  match t0 l le he n pk:
    case S.Task{None{}, S.Hand.parks{}, +p, +es} 0n le he +n pk:
      Qu.own.tasks(S.Task{None{}, S.Hand.parks{}, p, es}, 0n, more, i, t, said, cs, bs, le, he, n, pk)
    case S.Task{None{}, S.Hand.runs{+k}, +p, +es} 0n _ he +n _:
      +x = Qu.or.two(Nat.is_eq(0n, k), S.Nats.has(S.Tasks.lanes(more), 0n), n)
      (Inl{Qu.not.it(Nat.is_eq(0n, k), K.p2.fst(No(Nat.is_eq(0n, k)), No(S.Nats.has(S.Tasks.lanes(more), 0n)), x))}, Qu.none.own(more, i, 0n, t, said, cs, bs, he, K.p2.snd(No(Nat.is_eq(0n, k)), No(S.Nats.has(S.Tasks.lanes(more), 0n)), x)))
    case S.Task{None{}, S.Hand.leaves{+k}, +p, +es} 0n le _ _ _:
      Empty.absurd(Fs.Tasks.own(Con{S.Task{None{}, S.Hand.leaves{k}, p, es}, more}, i, 0n, t, said, cs, bs), le)
    case S.Task{None{}, S.Hand.left{}, +p, +es} 0n le _ _ _:
      Empty.absurd(Fs.Tasks.own(Con{S.Task{None{}, S.Hand.left{}, p, es}, more}, i, 0n, t, said, cs, bs), le)
    case S.Task{Some{+w}, +h, +p, +es} 0n le _ _ _:
      Empty.absurd(Fs.Tasks.own(Con{S.Task{Some{w}, h, p, es}, more}, i, 0n, t, said, cs, bs), le)
    case +t1 1n+(+j) le he +n _:
      Qu.own.tasks(t1, 1n+j, more, i, t, said, cs, bs, le, he, n, Unit{})

def own.of(xs: Tasks(), +l: Nat, +ys: Tasks(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +i: Fs.Far(), +t: N.Turn, +said: Nats(), +cs: S.Cells, +bs: Mm.Buffers, le: S.Tasks.lead(Al.Tasks.at(xs, Nc.Runs(l, own, c, es), ys)), he: S.Tasks.help(S.Tasks.rest(Al.Tasks.at(xs, Nc.Runs(l, own, c, es), ys))),
  +n: No(S.Nats.has(S.Tasks.lanes(List.append(&2, S.Task, xs, ys)), l)), pk: Parked(l, xs, i, t, said, cs, bs), +r: N.Task.now.far(i, t, 1n+l, said, cs, bs, Nc.Runs(l, own, c, es))) -> Fs.Tasks.own(Al.Tasks.at(xs, Nc.Runs(l, own, c, es), ys), i, l, t, said, cs, bs):
  match xs le he n pk:
    case Nil{} _ he +n _:
      (Inr{r}, Qu.none.own(ys, i, l, t, said, cs, bs, he, n))
    case Con{+t0, +zs} le he +n pk:
      insert(Con{t0, zs}, Nc.Runs(l, own, c, es), ys, i, l, t, said, cs, bs, (Inr{r}, Unit{}), own.tasks(t0, l, List.append(&2, S.Task, zs, ys), i, t, said, cs, bs, out.lead(t0, zs, Nc.Runs(l, own, c, es), ys, le), out.help(zs, Nc.Runs(l, own, c, es), ys, he), n, pk))

def tops(a: S.All, h: S.All.once(a)) -> Gc.And(S.Tasks.lead(N.All.tasks(a)), S.Tasks.help(S.Tasks.rest(N.All.tasks(a)))):
  match a h:
    case S.All{_, _, _} Tuple{x, Tuple{y, _}}:
      (x, y)

# LEMMA
def own(+xs: Tasks(), +l: Nat, +ys: Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +i: Fs.Far(), +t: N.Turn, +cs: S.Cells, +bs: Mm.Buffers, +on: S.All.once(Nc.With(xs, Nc.Runs(l, own, c, es), ys, ss, ck)),
  pk: Parked(l, xs, i, t, S.Said.ids(ss), cs, bs), +r: N.Task.now.far(i, t, 1n+l, S.Said.ids(ss), cs, bs, Nc.Runs(l, own, c, es))) -> Fs.Tasks.own(Al.Tasks.at(xs, Nc.Runs(l, own, c, es), ys), i, l, t, S.Said.ids(ss), cs, bs):
  +a = {Nc.With(xs, Nc.Runs(l, own, c, es), ys, ss, ck) : S.All}
  +lh = {tops(a, on) : Gc.And(S.Tasks.lead(N.All.tasks(a)), S.Tasks.help(S.Tasks.rest(N.All.tasks(a))))}
  own.of(xs, l, ys, own, c, es, i, t, S.Said.ids(ss), cs, bs, Lo.fst(S.Tasks.lead(N.All.tasks(a)), S.Tasks.help(S.Tasks.rest(N.All.tasks(a))), lh), Lo.snd(S.Tasks.lead(N.All.tasks(a)), S.Tasks.help(S.Tasks.rest(N.All.tasks(a))), lh), no.lane(xs, ys, own, l, c, es, Qu.once.lanes(a, on)), pk, r)

# the same for Tasks.own of ./lanes_rest_all.bend
def al(ts: Tasks(), +i: Fs.Far(), +l: Nat, +t: N.Turn, +said: Nats(), +cs: S.Cells, +bs: Mm.Buffers, h: Fs.Tasks.own(ts, i, l, t, said, cs, bs)) -> Ra.Tasks.own(i, ts, l, t, said, cs, bs):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{S.Task{_, _, _, _}, +rest} Tuple{a, b}:
      (a, al(rest, i, l, t, said, cs, bs, b))
