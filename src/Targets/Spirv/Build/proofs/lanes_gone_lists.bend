# The task of a lane that leaves, as the task of a lane that runs
# ===============================================================
#
# A lane that leaves waits for the offer i1. When its own work fails, its entries fail too, the offer i1 with them. So for what is left it is as if the lane ran the call cx with one entry more. Real is the list of tasks with the task that waits, Fake the one with the task that runs: the numbers, the lanes and
# the other tasks are the same. Only the flags tell them apart, as the offer i1 of Real has its flag (LEMMA flags).

import Base
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ./lanes_all.bend as Ta
import ./lanes_all_lists.bend as Tl
import ./lanes_all_proof.bend as Tp
import ./lanes_fewer_task.bend as Ft
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_rest_whole.bend as Wh
import ./lanes_state.bend as S


def Ts() -> Data:
  List<&2, S.Task>

def Es() -> Data:
  List<&2, S.Entry>

def Ns() -> Data:
  List<&2, Nat>

def Last(+i1: Nat, +o1: S.Offer, +f1: S.Frames()) -> S.Entry:
  S.Entry{i1, o1, S.Phase.given{}, f1}

def Waits(+id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +es: Es()) -> S.Task:
  S.Task{Some{S.Own{id, o, fs}}, S.Hand.leaves{l}, S.Point.waits{i1, o1, r1, f1}, es}

def Runs(+id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +i1: Nat, +o1: S.Offer, +f1: S.Frames(), +cx: Ss.Call, +es: Es()) -> S.Task:
  Ft.Work(id, o, fs, l, S.Point.call{cx}, Con{Last(i1, o1, f1), es})

def Real(+zs: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: Es(), +ys: Ts()) -> Ts():
  Ta.Tasks.at(zs, Waits(id, o, fs, l, i1, o1, r1, f1, es), ys)

def Fake(+zs: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: Es(), +ys: Ts()) -> Ts():
  Ta.Tasks.at(zs, Runs(id, o, fs, l, i1, o1, f1, cx, es), ys)

# The numbers
# -----------

def owns(+zs: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: Es(), +ys: Ts()) -> {S.Tasks.owns(Real(zs, id, o, fs, l, i1, o1, r1, f1, cx, es, ys)) == S.Tasks.owns(Fake(zs, id, o, fs, l, i1, o1, r1, f1, cx, es, ys)) : Ns()}:
  Equal.trans(Ns(), S.Tasks.owns(Real(zs, id, o, fs, l, i1, o1, r1, f1, cx, es, ys)), Tl.On(S.Tasks.owns(zs), Con{id, S.Tasks.owns(ys)}), S.Tasks.owns(Fake(zs, id, o, fs, l, i1, o1, r1, f1, cx, es, ys)), Tp.owns.at(zs, Waits(id, o, fs, l, i1, o1, r1, f1, es), ys), Equal.sym(Ns(), S.Tasks.owns(Fake(zs, id, o, fs, l, i1, o1, r1, f1, cx, es, ys)), Tl.On(S.Tasks.owns(zs), Con{id, S.Tasks.owns(ys)}), Tp.owns.at(zs, Runs(id, o, fs, l, i1, o1, f1, cx, es), ys)))

def lanes(+zs: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: Es(), +ys: Ts()) -> {S.Tasks.lanes(Real(zs, id, o, fs, l, i1, o1, r1, f1, cx, es, ys)) == S.Tasks.lanes(Fake(zs, id, o, fs, l, i1, o1, r1, f1, cx, es, ys)) : Ns()}:
  Equal.trans(Ns(), S.Tasks.lanes(Real(zs, id, o, fs, l, i1, o1, r1, f1, cx, es, ys)), Tl.On(S.Tasks.lanes(zs), Con{l, S.Tasks.lanes(ys)}), S.Tasks.lanes(Fake(zs, id, o, fs, l, i1, o1, r1, f1, cx, es, ys)), Tp.lanes.at(zs, Waits(id, o, fs, l, i1, o1, r1, f1, es), ys), Equal.sym(Ns(), S.Tasks.lanes(Fake(zs, id, o, fs, l, i1, o1, r1, f1, cx, es, ys)), Tl.On(S.Tasks.lanes(zs), Con{l, S.Tasks.lanes(ys)}), Tp.lanes.at(zs, Runs(id, o, fs, l, i1, o1, f1, cx, es), ys)))

def wants.con(x: S.Task, +r: Ts(), +q: Ts(), e: {S.Tasks.wants(r) == S.Tasks.wants(q) : Ns()}) -> {S.Tasks.wants(Con{x, r}) == S.Tasks.wants(Con{x, q}) : Ns()}:
  match x:
    case S.Task{_, _, +p, +es}:
      Equal.cong(Ns(), Ns(), k => List.append(&2, Nat, S.Point.ids(p), List.append(&2, Nat, S.Entries.ids(es), k)), S.Tasks.wants(r), S.Tasks.wants(q), e)

def wants(zs: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: Es(), +ys: Ts()) -> {S.Tasks.wants(Real(zs, id, o, fs, l, i1, o1, r1, f1, cx, es, ys)) == S.Tasks.wants(Fake(zs, id, o, fs, l, i1, o1, r1, f1, cx, es, ys)) : Ns()}:
  match zs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      wants.con(x, Real(r, id, o, fs, l, i1, o1, r1, f1, cx, es, ys), Fake(r, id, o, fs, l, i1, o1, r1, f1, cx, es, ys), wants(r, id, o, fs, l, i1, o1, r1, f1, cx, es, ys))

def open.con(x: S.Task, +r: Ts(), +q: Ts(), e: {N.Tasks.open(r) == N.Tasks.open(q) : Ns()}) -> {N.Tasks.open(Con{x, r}) == N.Tasks.open(Con{x, q}) : Ns()}:
  match x:
    case S.Task{_, _, _, +es}:
      Equal.cong(Ns(), Ns(), k => List.append(&2, Nat, S.Entries.open(es), k), N.Tasks.open(r), N.Tasks.open(q), e)

def open(zs: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: Es(), +ys: Ts()) -> {N.Tasks.open(Real(zs, id, o, fs, l, i1, o1, r1, f1, cx, es, ys)) == N.Tasks.open(Fake(zs, id, o, fs, l, i1, o1, r1, f1, cx, es, ys)) : Ns()}:
  match zs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      open.con(x, Real(r, id, o, fs, l, i1, o1, r1, f1, cx, es, ys), Fake(r, id, o, fs, l, i1, o1, r1, f1, cx, es, ys), open(r, id, o, fs, l, i1, o1, r1, f1, cx, es, ys))

def but(zs: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: Es(), +ys: Ts()) -> Wh.Buts(Real(zs, id, o, fs, l, i1, o1, r1, f1, cx, es, ys), Fake(zs, id, o, fs, l, i1, o1, r1, f1, cx, es, ys), l):
  match zs:
    case Nil{}:
      Equal.trans(Ts(), Re.Tasks.but(Real(Nil{}, id, o, fs, l, i1, o1, r1, f1, cx, es, ys), l), Re.Tasks.but(ys, l), Re.Tasks.but(Fake(Nil{}, id, o, fs, l, i1, o1, r1, f1, cx, es, ys), l), Ft.gone(l, Re.Tasks.but(ys, l), Waits(id, o, fs, l, i1, o1, r1, f1, es)),
        Equal.sym(Ts(), Re.Tasks.but(Fake(Nil{}, id, o, fs, l, i1, o1, r1, f1, cx, es, ys), l), Re.Tasks.but(ys, l), Ft.gone(l, Re.Tasks.but(ys, l), Runs(id, o, fs, l, i1, o1, f1, cx, es))))
    case Con{S.Task{+ow, +h, +p, +ds}, +r}:
      Equal.cong(Ts(), Ts(), x => Bool.pick(Ts(), Re.Hand.not(Re.Hand.lanes(h), l), Con{S.Task{ow, h, p, ds}, x}, x), Re.Tasks.but(Real(r, id, o, fs, l, i1, o1, r1, f1, cx, es, ys), l), Re.Tasks.but(Fake(r, id, o, fs, l, i1, o1, r1, f1, cx, es, ys), l), but(r, id, o, fs, l, i1, o1, r1, f1, cx, es, ys))

# The flags
# ---------

def has.con(+i: Nat, +x: Nat, +a: Ns(), +b: Ns(), e: {S.Nats.has(a, x) == S.Nats.has(b, x) : Bool}) -> {S.Nats.has(Con{i, a}, x) == S.Nats.has(Con{i, b}, x) : Bool}:
  Equal.cong(Bool, Bool, q => Bool.or(Nat.is_eq(x, i), q), S.Nats.has(a, x), S.Nats.has(b, x), e)

def lefts.con(t: S.Task, +x: Nat, +r: Ts(), +q: Ts(), e: {S.Nats.has(N.Tasks.lefts(r), x) == S.Nats.has(N.Tasks.lefts(q), x) : Bool}) -> {S.Nats.has(N.Tasks.lefts(Con{t, r}), x) == S.Nats.has(N.Tasks.lefts(Con{t, q}), x) : Bool}:
  match t:
    case S.Task{_, S.Hand.left{}, S.Point.waits{+i, _, _, _}, _}:
      has.con(i, x, N.Tasks.lefts(r), N.Tasks.lefts(q), e)
    case S.Task{_, S.Hand.leaves{_}, S.Point.waits{+i, _, _, _}, _}:
      has.con(i, x, N.Tasks.lefts(r), N.Tasks.lefts(q), e)
    case S.Task{_, S.Hand.left{}, S.Point.call{_}, _}:
      e
    case S.Task{_, S.Hand.leaves{_}, S.Point.call{_}, _}:
      e
    case S.Task{_, S.Hand.runs{_}, _, _}:
      e
    case S.Task{_, S.Hand.parks{}, _, _}:
      e

def lefts(zs: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: Es(), +ys: Ts(), +x: Nat, +n: {Nat.is_eq(x, i1) == False{} : Bool}) -> {S.Nats.has(N.Tasks.lefts(Real(zs, id, o, fs, l, i1, o1, r1, f1, cx, es, ys)), x) == S.Nats.has(N.Tasks.lefts(Fake(zs, id, o, fs, l, i1, o1, r1, f1, cx, es, ys)), x) : Bool}:
  match zs:
    case Nil{}:
      %Equal.sym(Bool, Nat.is_eq(x, i1), False{}, n) : {Bool.or(_, S.Nats.has(N.Tasks.lefts(ys), x)) == S.Nats.has(N.Tasks.lefts(ys), x) : Bool}
      {==}
    case Con{+t, +r}:
      lefts.con(t, x, Real(r, id, o, fs, l, i1, o1, r1, f1, cx, es, ys), Fake(r, id, o, fs, l, i1, o1, r1, f1, cx, es, ys), lefts(r, id, o, fs, l, i1, o1, r1, f1, cx, es, ys, x, n))

# x is in the list, and i1 is not
def other(q: Bool, +x: Nat, +i1: Nat, +rest: Ns(), +e: {Nat.is_eq(x, i1) == q : Bool}, +h: {S.Nats.has(Con{x, rest}, i1) == False{} : Bool}) -> {Nat.is_eq(x, i1) == False{} : Bool}:
  match q:
    case False{}:
      e
    case True{}:
      K.ft({Nat.is_eq(x, i1) == False{} : Bool}, Equal.trans(Bool, True{}, S.Nats.has(Con{x, rest}, i1), False{}, Equal.sym(Bool, S.Nats.has(Con{x, rest}, i1), True{}, (%Equal.sym(Nat, x, i1, K.eq.nat(x, i1, e)) : {Bool.or(Nat.is_eq(i1, _), S.Nats.has(rest, i1)) == True{} : Bool};
        %Equal.sym(Bool, Nat.is_eq(i1, i1), True{}, K.eq.refl(i1)) : {Bool.or(_, S.Nats.has(rest, i1)) == True{} : Bool}; {==})), h))

def more(q: Bool, +r: Bool, h: {Bool.or(q, r) == False{} : Bool}) -> {r == False{} : Bool}:
  match q h:
    case False{} h:
      h
    case True{} h:
      K.ft({r == False{} : Bool}, h)

def flag(+x: Nat, +a: Ns(), +b: Ns(), +bs: Mm.Buffers, +e: {S.Nats.has(a, x) == S.Nats.has(b, x) : Bool}, h: Gc.Alt(S.Yes(S.Nats.has(a, x)), Gc.And(S.Note.is(bs, x, 6, 0), S.Note.is(bs, x, 7, 0)))) -> Gc.Alt(S.Yes(S.Nats.has(b, x)), Gc.And(S.Note.is(bs, x, 6, 0), S.Note.is(bs, x, 7, 0))):
  (%e : Gc.Alt(S.Yes(_), Gc.And(S.Note.is(bs, x, 6, 0), S.Note.is(bs, x, 7, 0))); h)

# LEMMA. xs: numbers without i1
def flags(xs: Ns(), +zs: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: Es(), +ys: Ts(), +bs: Mm.Buffers, +n: {S.Nats.has(xs, i1) == False{} : Bool}, h: N.Flags.now(xs, N.Tasks.lefts(Real(zs, id, o, fs, l, i1, o1, r1, f1, cx, es, ys)), bs)) -> N.Flags.now(xs, N.Tasks.lefts(Fake(zs, id, o, fs, l, i1, o1, r1, f1, cx, es, ys)), bs):
  match xs n h:
    case Nil{} _ _:
      Unit{}
    case Con{+x, +rest} +n Tuple{a, b}:
      (flag(x, N.Tasks.lefts(Real(zs, id, o, fs, l, i1, o1, r1, f1, cx, es, ys)), N.Tasks.lefts(Fake(zs, id, o, fs, l, i1, o1, r1, f1, cx, es, ys)), bs, lefts(zs, id, o, fs, l, i1, o1, r1, f1, cx, es, ys, x, other(Nat.is_eq(x, i1), x, i1, rest, {==}, n)), a), flags(rest, zs, id, o, fs, l, i1, o1, r1, f1, cx, es, ys, bs, more(Nat.is_eq(i1, x), S.Nats.has(rest, i1), n), b))

# Once
# ----

def help(zs: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: Es(), +ys: Ts(), h: S.Tasks.help(Real(zs, id, o, fs, l, i1, o1, r1, f1, cx, es, ys))) -> S.Tasks.help(Fake(zs, id, o, fs, l, i1, o1, r1, f1, cx, es, ys)):
  match zs h:
    case Nil{} h:
      h
    case Con{S.Task{None{}, _, _, _}, _} h:
      h
    case Con{S.Task{Some{_}, S.Hand.parks{}, _, _}, _} h:
      h
    case Con{S.Task{Some{_}, S.Hand.runs{_}, _, _}, +r} h:
      help(r, id, o, fs, l, i1, o1, r1, f1, cx, es, ys, h)
    case Con{S.Task{Some{_}, S.Hand.leaves{_}, _, _}, +r} h:
      help(r, id, o, fs, l, i1, o1, r1, f1, cx, es, ys, h)
    case Con{S.Task{Some{_}, S.Hand.left{}, _, _}, +r} h:
      help(r, id, o, fs, l, i1, o1, r1, f1, cx, es, ys, h)

def once(+t: S.Task, +xs: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: Es(), +ys: Ts(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, h: S.All.once(S.All{Real(Con{t, xs}, id, o, fs, l, i1, o1, r1, f1, cx, es, ys), ss, ck})) -> S.All.once(S.All{Fake(Con{t, xs}, id, o, fs, l, i1, o1, r1, f1, cx, es, ys), ss, ck}):
  match h:
    case Tuple{+a, Tuple{+b, Tuple{+d, Tuple{+f, +g}}}}:
      (Tp.lead.task(t, Real(xs, id, o, fs, l, i1, o1, r1, f1, cx, es, ys), Fake(xs, id, o, fs, l, i1, o1, r1, f1, cx, es, ys), a), (help(xs, id, o, fs, l, i1, o1, r1, f1, cx, es, ys, b), ((%lanes(Con{t, xs}, id, o, fs, l, i1, o1, r1, f1, cx, es, ys) : S.Yes(S.Nats.once(_)); d),
        ((%owns(Con{t, xs}, id, o, fs, l, i1, o1, r1, f1, cx, es, ys) : S.Yes(S.Nats.once(List.append(&2, Nat, _, S.Said.ids(ss)))); f), (%wants(Con{t, xs}, id, o, fs, l, i1, o1, r1, f1, cx, es, ys) : S.Yes(S.Nats.once(_)); g)))))

# The place of the task
# ---------------------

def At(+ts: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +es: Es()) -> Data:
  Hp.Ex(Ts(), xs => Hp.Ex(Ts(), ys => {ts == Ta.Tasks.at(xs, Waits(id, o, fs, l, i1, o1, r1, f1, es), ys) : Ts()}))

def at.con(+x: S.Task, +ts: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +es: Es(), h: At(ts, id, o, fs, l, i1, o1, r1, f1, es)) -> At(Con{x, ts}, id, o, fs, l, i1, o1, r1, f1, es):
  match h:
    case Tuple{+xs, Tuple{+ys, +e}}:
      (Con{x, xs}, (ys, Equal.cong(Ts(), Ts(), k => Con{x, k}, ts, Ta.Tasks.at(xs, Waits(id, o, fs, l, i1, o1, r1, f1, es), ys), e)))

def at(ts: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +es: Es(), h: N.Task.in(ts, Waits(id, o, fs, l, i1, o1, r1, f1, es))) -> At(ts, id, o, fs, l, i1, o1, r1, f1, es):
  match ts h:
    case Nil{} h:
      Empty.absurd(At(Nil{}, id, o, fs, l, i1, o1, r1, f1, es), h)
    case Con{+x, +rest} Inl{e}:
      (Nil{}, (rest, Equal.cong(S.Task, Ts(), k => Con{k, rest}, x, Waits(id, o, fs, l, i1, o1, r1, f1, es), e)))
    case Con{+x, +rest} Inr{h}:
      at.con(x, rest, id, o, fs, l, i1, o1, r1, f1, es, at(rest, id, o, fs, l, i1, o1, r1, f1, es, h))

# the first task is the one of the program
def Behind(+ts: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +es: Es()) -> Data:
  Hp.Ex(S.Task, t => Hp.Ex(Ts(), xs => Hp.Ex(Ts(), ys => {ts == Con{t, Ta.Tasks.at(xs, Waits(id, o, fs, l, i1, o1, r1, f1, es), ys)} : Ts()})))

def behind.of(+ts: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +es: Es(), xs: Ts(), +ys: Ts(), +e: {ts == Ta.Tasks.at(xs, Waits(id, o, fs, l, i1, o1, r1, f1, es), ys) : Ts()}, le: S.Tasks.lead(ts)) -> Behind(ts, id, o, fs, l, i1, o1, r1, f1, es):
  match xs e:
    case Nil{} +e:
      Empty.absurd(Behind(ts, id, o, fs, l, i1, o1, r1, f1, es), (%e : S.Tasks.lead(_); le))
    case Con{+t, +r} +e:
      (t, (r, (ys, e)))

def behind.at(+ts: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +es: Es(), h: At(ts, id, o, fs, l, i1, o1, r1, f1, es), le: S.Tasks.lead(ts)) -> Behind(ts, id, o, fs, l, i1, o1, r1, f1, es):
  match h:
    case Tuple{+xs, Tuple{+ys, +e}}:
      behind.of(ts, id, o, fs, l, i1, o1, r1, f1, es, xs, ys, e, le)

# LEMMA
def behind(+ts: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +es: Es(), h: N.Task.in(ts, Waits(id, o, fs, l, i1, o1, r1, f1, es)), le: S.Tasks.lead(ts)) -> Behind(ts, id, o, fs, l, i1, o1, r1, f1, es):
  behind.at(ts, id, o, fs, l, i1, o1, r1, f1, es, at(ts, id, o, fs, l, i1, o1, r1, f1, es, h), le)
