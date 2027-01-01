import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_all.bend as Tl
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rest_whole.bend as Wh
import ./lanes_went_next.bend as Wn
import ./lanes_next_call.bend as Nx

# The ghost before and after a turn that ends in the same task
# ============================================================
#
# Only the call of the task of the lane differs. Its entries stay, so the mode is the one with many lanes when there is one.

def Ns() -> Data:
  List<&2, Nat>

def Ts() -> Data:
  List<&2, S.Task>

def At(+xs: Ts(), +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +ys: Ts()) -> Ts():
  Tl.Tasks.at(xs, Nx.Runs(l, own, c, es), ys)

def With(+xs: Ts(), +ys: Ts(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>) -> S.All:
  Nx.With(xs, Nx.Runs(l, own, c, es), ys, ss, ck)

# What the others see
# -------------------

def but.top(b: Bool, +t: S.Task, +t2: S.Task, +r: Ts(), +e: {b == False{} : Bool}) -> {Bool.pick(Ts(), b, Con{t, r}, r) == Bool.pick(Ts(), b, Con{t2, r}, r) : Ts()}:
  match b:
    case True{}:
      K.ft({Con{t, r} == Con{t2, r} : Ts()}, e)
    case False{}:
      {==}

def not.own(+l: Nat) -> {Re.Hand.not([l], l) == False{} : Bool}:
  %Equal.sym(Bool, Nat.is_eq(l, l), True{}, K.eq.refl(l)) : {Bool.not(Bool.or(_, False{})) == False{} : Bool}
  {==}

def but(xs: Ts(), +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>, +ys: Ts()) -> {Re.Tasks.but(At(xs, l, own, c, es, ys), l) == Re.Tasks.but(At(xs, l, own, e, es, ys), l) : Ts()}:
  match xs:
    case Nil{}:
      but.top(Re.Hand.not([l], l), Nx.Runs(l, own, c, es), Nx.Runs(l, own, e, es), Re.Tasks.but(ys, l), not.own(l))
    case Con{S.Task{+o, +h, +p, +fs}, +rest}:
      %but(rest, l, own, c, e, es, ys) : {Re.Tasks.but(Con{S.Task{o, h, p, fs}, At(rest, l, own, c, es, ys)}, l) == Bool.pick(Ts(), Re.Hand.not(Re.Hand.lanes(h), l), Con{S.Task{o, h, p, fs}, _}, _) : Ts()}
      {==}

def open(xs: Ts(), +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>, +ys: Ts()) -> {N.Tasks.open(At(xs, l, own, c, es, ys)) == N.Tasks.open(At(xs, l, own, e, es, ys)) : Ns()}:
  match xs:
    case Nil{}:
      {==}
    case Con{S.Task{_, _, _, +fs}, +rest}:
      Equal.cong(Ns(), Ns(), z => List.append(&2, Nat, S.Entries.open(fs), z), N.Tasks.open(At(rest, l, own, c, es, ys)), N.Tasks.open(At(rest, l, own, e, es, ys)), open(rest, l, own, c, e, es, ys))

# the lefts of a list by those of its first task
def lefts.top(+t: S.Task, +a: Ts(), +b: Ts(), h: {N.Tasks.lefts(a) == N.Tasks.lefts(b) : Ns()}) -> {N.Tasks.lefts(Con{t, a}) == N.Tasks.lefts(Con{t, b}) : Ns()}:
  match t:
    case S.Task{_, S.Hand.left{}, S.Point.waits{+id, _, _, _}, _}:
      Equal.cong(Ns(), Ns(), z => Con{id, z}, N.Tasks.lefts(a), N.Tasks.lefts(b), h)
    case S.Task{_, S.Hand.left{}, S.Point.call{_}, _}:
      h
    case S.Task{_, S.Hand.leaves{_}, S.Point.waits{+id, _, _, _}, _}:
      Equal.cong(Ns(), Ns(), z => Con{id, z}, N.Tasks.lefts(a), N.Tasks.lefts(b), h)
    case S.Task{_, S.Hand.leaves{_}, S.Point.call{_}, _}:
      h
    case S.Task{_, S.Hand.runs{_}, _, _}:
      h
    case S.Task{_, S.Hand.parks{}, _, _}:
      h

def lefts(xs: Ts(), +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>, +ys: Ts()) -> {N.Tasks.lefts(At(xs, l, own, c, es, ys)) == N.Tasks.lefts(At(xs, l, own, e, es, ys)) : Ns()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      lefts.top(t, At(rest, l, own, c, es, ys), At(rest, l, own, e, es, ys), lefts(rest, l, own, c, e, es, ys))

def offers(xs: Ts(), +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>, +ys: Ts(), +j: Nat) -> {S.Tasks.offers(At(xs, l, own, c, es, ys), j) == S.Tasks.offers(At(xs, l, own, e, es, ys), j) : Ns()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      Equal.cong(Ns(), Ns(), z => List.append(&2, Nat, S.Task.offers(t, j), z), S.Tasks.offers(At(rest, l, own, c, es, ys), j), S.Tasks.offers(At(rest, l, own, e, es, ys), j), offers(rest, l, own, c, e, es, ys, j))

# LEMMA
def alike(+xs: Ts(), +ys: Ts(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>) -> Al.Alike(With(xs, ys, ss, ck, l, own, c, es), With(xs, ys, ss, ck, l, own, e, es), l):
  (((but(xs, l, own, c, e, es, ys), Wn.owns(xs, l, own, c, e, es, ys)), ((Wn.wants(xs, l, own, c, e, es, ys), open(xs, l, own, c, e, es, ys)), (lefts(xs, l, own, c, e, es, ys), ({==}, {==})))), (+j => offers(xs, l, own, c, e, es, ys, j)))

# Still one task each
# -------------------

def lead(xs: Ts(), +l: Nat, own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>, +ys: Ts(), h: S.Tasks.lead(At(xs, l, own, c, es, ys))) -> S.Tasks.lead(At(xs, l, own, e, es, ys)):
  match xs own h:
    case Nil{} None{} h:
      h
    case Nil{} Some{_} h:
      h
    case Con{S.Task{None{}, S.Hand.runs{_}, _, _}, _} _ h:
      h
    case Con{S.Task{None{}, S.Hand.parks{}, _, _}, _} _ h:
      h
    case Con{S.Task{None{}, S.Hand.leaves{_}, _, _}, _} _ h:
      h
    case Con{S.Task{None{}, S.Hand.left{}, _, _}, _} _ h:
      h
    case Con{S.Task{Some{_}, _, _, _}, _} _ h:
      h

def help(xs: Ts(), +l: Nat, own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>, +ys: Ts(), h: S.Tasks.help(At(xs, l, own, c, es, ys))) -> S.Tasks.help(At(xs, l, own, e, es, ys)):
  match xs own h:
    case Nil{} None{} h:
      h
    case Nil{} Some{_} h:
      h
    case Con{S.Task{None{}, _, _, _}, _} _ h:
      h
    case Con{S.Task{Some{_}, S.Hand.parks{}, _, _}, _} _ h:
      h
    case Con{S.Task{Some{_}, S.Hand.runs{_}, _, _}, +rest} own2 h:
      help(rest, l, own2, c, e, es, ys, h)
    case Con{S.Task{Some{_}, S.Hand.leaves{_}, _, _}, +rest} own2 h:
      help(rest, l, own2, c, e, es, ys, h)
    case Con{S.Task{Some{_}, S.Hand.left{}, _, _}, +rest} own2 h:
      help(rest, l, own2, c, e, es, ys, h)

def rest(xs: Ts(), +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>, +ys: Ts(), h: S.Tasks.help(S.Tasks.rest(At(xs, l, own, c, es, ys)))) -> S.Tasks.help(S.Tasks.rest(At(xs, l, own, e, es, ys))):
  match xs h:
    case Nil{} h:
      h
    case Con{_, +more} h:
      help(more, l, own, c, e, es, ys, h)

# LEMMA
def once(+xs: Ts(), +ys: Ts(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>, h: S.All.once(With(xs, ys, ss, ck, l, own, c, es))) -> S.All.once(With(xs, ys, ss, ck, l, own, e, es)):
  (a, (b, (d, (f, g)))) = h
  (lead(xs, l, own, c, e, es, ys, a), (rest(xs, l, own, c, e, es, ys, b), ((%Wn.lanes.same(xs, l, own, e, c, es, ys) : S.Yes(S.Nats.once(_)); d),
    ((%Wn.owns(xs, l, own, c, e, es, ys) : S.Yes(S.Nats.once(List.append(&2, Nat, _, S.Said.ids(ss)))); f), (%Wn.wants(xs, l, own, c, e, es, ys) : S.Yes(S.Nats.once(_)); g)))))

# The mode
# --------

def Snoc(+es: List<&2, S.Entry>, +z: S.Entry) -> List<&2, S.Entry>:
  List.append(&2, S.Entry, es, [z])

def not.one(xs: Ts(), +l: Nat, own: Maybe<&2, S.Own>, +c: Ss.Call, es: List<&2, S.Entry>, +z: S.Entry, +ys: Ts(), h: S.Tasks.are_one(At(xs, l, own, c, Snoc(es, z), ys))) -> Empty:
  match xs own es h:
    case Nil{} None{} Nil{} h:
      h
    case Nil{} None{} Con{_, _} h:
      h
    case Nil{} Some{_} _ h:
      h
    case Con{S.Task{None{}, _, _, Nil{}}, Nil{}} _ _ h:
      h
    case Con{S.Task{None{}, _, _, Nil{}}, Con{_, _}} _ _ h:
      h
    case Con{S.Task{None{}, _, _, Con{_, _}}, _} _ _ h:
      h
    case Con{S.Task{Some{_}, _, _, _}, _} _ _ h:
      h

# LEMMA: the lane has an entry, so there are many lanes
def many(+xs: Ts(), +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +z: S.Entry, +ys: Ts(), +bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, +o: Nat, +m: U32, h: N.Mode.now(bs, two, r, e, At(xs, l, own, c, Snoc(es, z), ys), o, m)) -> {m == G.Mode.many() : U32}:
  match h:
    case Inl{q}:
      q
    case Inr{Tuple{Tuple{a, _}, _}}:
      Empty.absurd({m == G.Mode.many() : U32}, not.one(xs, l, own, c, es, z, ys, a))

# the call e is not the end of the program
def Live(e: Ss.Call) -> Data:
  match e:
    case Ss.Call.done{_}:
      Empty
    case _:
      Unit

def done.top(e: Ss.Call, +l: Nat, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +m: U32, h: Live(e)) -> N.Done.task(Nx.Runs(l, own, e, es), m):
  match e h:
    case Ss.Call.done{+v} h:
      Empty.absurd(N.Done.task(Nx.Runs(l, own, Ss.Call.done{v}, es), m), h)
    case Ss.Call.block{_, _, _, _} _:
      Unit{}
    case Ss.Call.eval{_, _} _:
      Unit{}
    case Ss.Call.apply{_, _, _, _} _:
      Unit{}
    case Ss.Call.call{_, _, _, _, _} _:
      Unit{}

# LEMMA: so the program has not ended
def done(xs: Ts(), +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>, +ys: Ts(), +m: U32, en: Live(e), h: N.Done.mode(At(xs, l, own, c, es, ys), m)) -> N.Done.mode(At(xs, l, own, e, es, ys), m):
  match xs h:
    case Nil{} _:
      done.top(e, l, own, es, m, en)
    case Con{_, _} h:
      h
