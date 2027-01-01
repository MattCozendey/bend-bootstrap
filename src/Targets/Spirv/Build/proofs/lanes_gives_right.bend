# Whose record it is that a lane writes when it gives its work up
# ===============================================================
#
# LEMMA mine: the task that the lane l leaves waits for id, and no other task does. LEMMA gone: nobody waits for id. Then the change of the record is one of ./lanes_flag_join.bend (Right). LEMMA given: a lane that reads the boards and leaves its work
# gives no offer of it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./lanes_fewer.bend as Fw
import ./lanes_flag.bend as Fl
import ./lanes_flag_join.bend as Fj
import ./lanes_give.bend as Gv
import ./lanes_gives_pass.bend as Gp
import ../../../../Compiler/Native/calls.bend as Nc
import ../../Machine/proofs/board_text.bend as Bt
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_now.bend as N
import ./lanes_quits_recs.bend as Qr
import ./lanes_rest.bend as Re
import ./lanes_rest_off_but.bend as Ob
import ./lanes_state.bend as S
import ./lanes_table.bend as Tb
import ./lanes_taken.bend as Tk
import ./lanes_turned.bend as T

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def On(+xs: T.Ns(), +ys: T.Ns()) -> T.Ns():
  List.append(&2, Nat, xs, ys)

def Waits(+own: Maybe<&2, S.Own>, +l: Nat, +id: Nat, +o: S.Offer, +r: Nc.Beside, +fs: S.Frames(), +es: List<&2, S.Entry>) -> S.Task:
  T.Leaves(own, l, S.Point.waits{id, o, r, fs}, es)

# Lists in which each number is once
# ----------------------------------

def once.right(xs: T.Ns(), +ys: T.Ns(), o: S.Yes(S.Nats.once(On(xs, ys)))) -> S.Yes(S.Nats.once(ys)):
  match xs:
    case Nil{}:
      o
    case Con{+x, +r}:
      once.right(r, ys, T.and.right(Bool.not(S.Nats.has(On(r, ys), x)), S.Nats.once(On(r, ys)), o))

def apart(xs: T.Ns(), +ys: T.Ns(), +id: Nat, +o: S.Yes(S.Nats.once(On(xs, ys))), +h: S.Yes(S.Nats.has(ys, id))) -> No(S.Nats.has(xs, id)):
  match xs o:
    case Nil{} _:
      {==}
    case Con{+x, +r} +o:
      %Equal.sym(Bool, Nat.is_eq(id, x), False{}, T.other(x, id, On(r, ys), Tb.has.right(r, ys, id, h), T.and.left(Bool.not(S.Nats.has(On(r, ys), x)), S.Nats.once(On(r, ys)), o))) : No(Bool.or(_, S.Nats.has(r, id)))
      apart(r, ys, id, T.and.right(Bool.not(S.Nats.has(On(r, ys), x)), S.Nats.once(On(r, ys)), o), h)

# What the task waits for
# -----------------------

def wanted.if(+id: Nat, +xs: T.Ns()) -> S.Yes(S.Nats.has(Con{id, xs}, id)):
  %Equal.sym(Bool, Nat.is_eq(id, id), True{}, K.eq.refl(id)) : S.Yes(Bool.or(_, S.Nats.has(xs, id)))
  {==}

def wanted(ts: T.Ts(), +own: Maybe<&2, S.Own>, +l: Nat, +id: Nat, +o: S.Offer, +r: Nc.Beside, +fs: S.Frames(), +es: List<&2, S.Entry>, h: N.Task.in(ts, Waits(own, l, id, o, r, fs, es))) -> S.Yes(S.Nats.has(S.Tasks.wants(ts), id)):
  match ts h:
    case Nil{} h:
      Empty.absurd(S.Yes(S.Nats.has(S.Tasks.wants(Nil{}), id)), h)
    case Con{+u, +rest} Inl{+e}:
      %Equal.sym(S.Task, u, Waits(own, l, id, o, r, fs, es), e) : S.Yes(S.Nats.has(S.Tasks.wants(Con{_, rest}), id))
      wanted.if(id, On(S.Entries.ids(es), S.Tasks.wants(rest)))
    case Con{S.Task{_, _, +p, +ds}, +rest} Inr{h}:
      Tb.has.right(S.Point.ids(p), On(S.Entries.ids(ds), S.Tasks.wants(rest)), id, Tb.has.right(S.Entries.ids(ds), S.Tasks.wants(rest), id, wanted(rest, own, l, id, o, r, fs, es, h)))

def left.point(p: S.Point, +own: Maybe<&2, S.Own>, +x: S.Hand, +ds: List<&2, S.Entry>, +rest: T.Ts(), +id: Nat, +h: S.Yes(S.Nats.has(N.Tasks.lefts(rest), id))) -> S.Yes(S.Nats.has(N.Tasks.lefts(Con{S.Task{own, x, p, ds}, rest}), id)):
  match p x:
    case _ S.Hand.runs{_}:
      h
    case _ S.Hand.parks{}:
      h
    case S.Point.call{_} S.Hand.left{}:
      h
    case S.Point.call{_} S.Hand.leaves{_}:
      h
    case S.Point.waits{+i, _, _, _} S.Hand.left{}:
      T.or.right(Nat.is_eq(id, i), S.Nats.has(N.Tasks.lefts(rest), id), h)
    case S.Point.waits{+i, _, _, _} S.Hand.leaves{_}:
      T.or.right(Nat.is_eq(id, i), S.Nats.has(N.Tasks.lefts(rest), id), h)

def left(ts: T.Ts(), +own: Maybe<&2, S.Own>, +l: Nat, +id: Nat, +o: S.Offer, +r: Nc.Beside, +fs: S.Frames(), +es: List<&2, S.Entry>, h: N.Task.in(ts, Waits(own, l, id, o, r, fs, es))) -> S.Yes(S.Nats.has(N.Tasks.lefts(ts), id)):
  match ts h:
    case Nil{} h:
      Empty.absurd(S.Yes(S.Nats.has(N.Tasks.lefts(Nil{}), id)), h)
    case Con{+u, +rest} Inl{+e}:
      %Equal.sym(S.Task, u, Waits(own, l, id, o, r, fs, es), e) : S.Yes(S.Nats.has(N.Tasks.lefts(Con{_, rest}), id))
      wanted.if(id, N.Tasks.lefts(rest))
    case Con{S.Task{+ow, +x, +p, +ds}, +rest} Inr{h}:
      left.point(p, ow, x, ds, rest, id, left(rest, own, l, id, o, r, fs, es, h))

# No other task waits for it
# --------------------------

def less(+ts: T.Ts(), +l: Nat, +id: Nat, h: No(S.Nats.has(S.Tasks.wants(ts), id))) -> No(S.Nats.has(S.Tasks.wants(Re.Tasks.but(ts, l)), id)):
  K.not.t(S.Nats.has(S.Tasks.wants(Re.Tasks.but(ts, l)), id), Fw.none(S.Tasks.wants(Re.Tasks.but(ts, l)), S.Tasks.wants(ts), id, K.p2.snd(Fw.Fewer(S.Tasks.owns(Re.Tasks.but(ts, l)), S.Tasks.owns(ts)), Fw.Fewer(S.Tasks.wants(Re.Tasks.but(ts, l)), S.Tasks.wants(ts)), Qr.but(ts, l)), T.not.no(S.Nats.has(S.Tasks.wants(ts), id), h)))

def kept.if(b: Bool, +own: Maybe<&2, S.Own>, +x: S.Hand, +p: S.Point, +ds: List<&2, S.Entry>, +less: T.Ts(), +id: Nat, h: No(S.Nats.has(S.Point.ids(p), id)), g: No(S.Nats.has(S.Entries.ids(ds), id)), +i: No(S.Nats.has(S.Tasks.wants(less), id))) -> No(S.Nats.has(S.Tasks.wants(Bool.pick(Re.Tasks(), b, Con{S.Task{own, x, p, ds}, less}, less)), id)):
  match b:
    case True{}:
      Ob.nat.both(S.Point.ids(p), On(S.Entries.ids(ds), S.Tasks.wants(less)), id, h, Ob.nat.both(S.Entries.ids(ds), S.Tasks.wants(less), id, g, i))
    case False{}:
      i

def head(+own: Maybe<&2, S.Own>, +l: Nat, +id: Nat, +o: S.Offer, +r: Nc.Beside, +fs: S.Frames(), +es: List<&2, S.Entry>, +rest: T.Ts(), h: No(S.Nats.has(S.Tasks.wants(Re.Tasks.but(rest, l)), id))) -> No(S.Nats.has(S.Tasks.wants(Re.Tasks.but(Con{Waits(own, l, id, o, r, fs, es), rest}, l)), id)):
  %Equal.sym(Bool, Nat.is_eq(l, l), True{}, K.eq.refl(l)) : No(S.Nats.has(S.Tasks.wants(Bool.pick(Re.Tasks(), Bool.not(Bool.or(_, False{})), Con{Waits(own, l, id, o, r, fs, es), Re.Tasks.but(rest, l)}, Re.Tasks.but(rest, l))), id))
  h

def alone(ts: T.Ts(), +own: Maybe<&2, S.Own>, +l: Nat, +id: Nat, +o: S.Offer, +r: Nc.Beside, +fs: S.Frames(), +es: List<&2, S.Entry>, +on: S.Yes(S.Nats.once(S.Tasks.wants(ts))), h: N.Task.in(ts, Waits(own, l, id, o, r, fs, es))) -> No(S.Nats.has(S.Tasks.wants(Re.Tasks.but(ts, l)), id)):
  match ts on h:
    case Nil{} _ h:
      Empty.absurd(No(S.Nats.has(S.Tasks.wants(Re.Tasks.but(Nil{}, l)), id)), h)
    case Con{+u, +rest} +on Inl{+e}:
      +ys = {On(S.Entries.ids(es), S.Tasks.wants(rest)) : T.Ns()}
      +oo = {(%e : S.Yes(S.Nats.once(S.Tasks.wants(Con{_, rest}))); on) : S.Yes(S.Nats.once(Con{id, ys}))}
      %Equal.sym(S.Task, u, Waits(own, l, id, o, r, fs, es), e) : No(S.Nats.has(S.Tasks.wants(Re.Tasks.but(Con{_, rest}, l)), id))
      head(own, l, id, o, r, fs, es, rest, less(rest, l, id, Ob.nat.right(S.Entries.ids(es), S.Tasks.wants(rest), id, K.not.t(S.Nats.has(ys, id), T.and.left(Bool.not(S.Nats.has(ys, id)), S.Nats.once(ys), oo)))))
    case Con{S.Task{+ow, +x, +p, +ds}, +rest} +on Inr{+h}:
      +w = {wanted(rest, own, l, id, o, r, fs, es, h) : S.Yes(S.Nats.has(S.Tasks.wants(rest), id))}
      +ys = {On(S.Entries.ids(ds), S.Tasks.wants(rest)) : T.Ns()}
      +o2 = {once.right(S.Point.ids(p), ys, on) : S.Yes(S.Nats.once(ys))}
      kept.if(Re.Hand.not(Re.Hand.lanes(x), l), ow, x, p, ds, Re.Tasks.but(rest, l), id, apart(S.Point.ids(p), ys, id, on, Tb.has.right(S.Entries.ids(ds), S.Tasks.wants(rest), id, w)), apart(S.Entries.ids(ds), S.Tasks.wants(rest), id, o2, w),
        alone(rest, own, l, id, o, r, fs, es, once.right(S.Entries.ids(ds), S.Tasks.wants(rest), o2), h))

# The change of the record
# ------------------------

# LEMMA
def given(+ts: T.Ts(), +j: Nat, +n: Nat, +own: Maybe<&2, S.Own>, +l: Nat, +p: S.Point, +es: List<&2, S.Entry>, h: N.Task.in(ts, T.Leaves(own, l, p, es))) -> N.Task.in(Gv.Tasks.give(j, n, ts), T.Leaves(own, l, p, es)):
  Gv.in.of(ts, j, n, T.Leaves(own, l, p, es), h)

def six(b: Bool) -> Fl.Six(Gp.Later(b)):
  match b:
    case True{}:
      Inl{{==}}
    case False{}:
      Inr{{==}}

def wants.of(a: S.All, h: S.All.once(a)) -> S.Yes(S.Nats.once(S.Tasks.wants(N.All.tasks(a)))):
  match a h:
    case S.All{_, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, x}}}}:
      x

# LEMMA
def mine(+b: Bool, +a: S.All, +own: Maybe<&2, S.Own>, +l: Nat, +id: Nat, +o: S.Offer, +r: Nc.Beside, +fs: S.Frames(), +es: List<&2, S.Entry>, on: S.All.once(a), +h: N.Task.in(N.All.tasks(a), Waits(own, l, id, o, r, fs, es))) -> Fj.Right(id, Gp.Later(b), l, a):
  (six(b), (alone(N.All.tasks(a), own, l, id, o, r, fs, es, wants.of(a, on), h), Inl{left(N.All.tasks(a), own, l, id, o, r, fs, es, h)}))

# LEMMA
def gone(+b: Bool, +a: S.All, +l: Nat, +id: Nat, +nw: No(S.Nats.has(S.Tasks.wants(N.All.tasks(a)), id)), no: No(S.Nats.has(S.Tasks.owns(N.All.tasks(a)), id))) -> Fj.Right(id, Gp.Later(b), l, a):
  (six(b), (less(N.All.tasks(a), l, id, nw), Inr{Ob.nat.both(S.Tasks.owns(N.All.tasks(a)), N.Tasks.open(N.All.tasks(a)), id, no, Tk.open.none(N.All.tasks(a), id, nw))}))
