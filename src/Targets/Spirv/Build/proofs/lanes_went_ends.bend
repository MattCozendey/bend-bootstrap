# Went at the end of a dispatch
# =============================
#
# Lane.law (lanes_lane.bend) says of each lane what it did, from Seen of the state before it to Seen of the state after it. Then the dispatch ends, and the next one starts with a state of its own (Close.law). FACTS: that state is no step up.
#   on      no way back: Seen is the state itself
#   back    the first lane went back: Seen is the program alone at the call of the checkpoint, which is the next state
#   halt    the first lane began a stop: the next state has only the program, without its offers. That is a step of a lane without progress

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_went.bend as W

def on(+two: Nat, +a: S.All, +bs: Mm.Buffers, h: {W.At.is(two, bs, G.At.ground(), 0) == False{} : Bool}) -> {W.Seen(two, a, bs) == a : S.All}:
  %Equal.sym(Bool, W.At.is(two, bs, G.At.ground(), 0), False{}, h) : {Bool.pick(S.All, _, S.All.back(a), a) == a : S.All}
  {==}

def plain.if(b: Bool, +ts: W.Tasks(), +ss: List<&2, S.Said>) -> {Bool.pick(S.All, b, S.All.back(S.All{ts, ss, None{}}), S.All{ts, ss, None{}}) == S.All{ts, ss, None{}} : S.All}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# without a checkpoint too
def plain(+two: Nat, +ts: W.Tasks(), +ss: List<&2, S.Said>, +bs: Mm.Buffers) -> {W.Seen(two, S.All{ts, ss, None{}}, bs) == S.All{ts, ss, None{}} : S.All}:
  plain.if(W.At.is(two, bs, G.At.ground(), 0), ts, ss)

def back(+two: Nat, +a: S.All, +bs: Mm.Buffers, h: {W.At.is(two, bs, G.At.ground(), 0) == True{} : Bool}) -> {W.Seen(two, a, bs) == S.All.back(a) : S.All}:
  %Equal.sym(Bool, W.At.is(two, bs, G.At.ground(), 0), True{}, h) : {Bool.pick(S.All, _, S.All.back(a), a) == S.All.back(a) : S.All}
  {==}

# A stop
# ------

def Main(+c: Ss.Call, +es: List<&2, S.Entry>) -> S.Task:
  S.Task{None{}, S.Hand.runs{0n}, S.Point.call{c}, es}

# the state of the program at c with other work, and the one that a stop begins with
def Busy(+c: Ss.Call, +es: List<&2, S.Entry>, +rest: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>) -> S.All:
  S.All{Con{Main(c, es), rest}, ss, ck}

def eq.zero(l: Nat, h: {Nat.is_eq(0n, l) == False{} : Bool}) -> {Nat.is_eq(l, 0n) == False{} : Bool}:
  match l:
    case 0n:
      K.ft({Nat.is_eq(0n, 0n) == False{} : Bool}, h)
    case 1n+_:
      {==}

def or.no(a: Bool, +b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> Gc.And({a == False{} : Bool}, {b == False{} : Bool}):
  match a:
    case True{}:
      K.ft(Gc.And({True{} == False{} : Bool}, {b == False{} : Bool}), h)
    case False{}:
      ({==}, h)

# no other task is of the first lane, so what its hand does is not said there
def hand.no(+l: Nat, +ts: W.Tasks(), +idle: Nat, +n: Nat, h: Gc.And({Nat.is_eq(0n, l) == False{} : Bool}, {S.Nats.has(S.Tasks.lanes(ts), 0n) == False{} : Bool}), ih: {S.Nats.has(S.Tasks.lanes(ts), 0n) == False{} : Bool} -> {W.Hands(ts, idle) == W.Hands(Nil{}, idle) : Nat}) ->
  {Bool.pick(Nat, Nat.is_eq(l, 0n), n, W.Hands(ts, idle)) == W.Hands(Nil{}, idle) : Nat}:
  (a, b) = h
  %Equal.sym(Bool, Nat.is_eq(l, 0n), False{}, eq.zero(l, a)) : {Bool.pick(Nat, _, n, W.Hands(ts, idle)) == W.Hands(Nil{}, idle) : Nat}
  ih(b)

def hands(ts: W.Tasks(), +idle: Nat, h: {S.Nats.has(S.Tasks.lanes(ts), 0n) == False{} : Bool}) -> {W.Hands(ts, idle) == W.Hands(Nil{}, idle) : Nat}:
  match ts:
    case Nil{}:
      {==}
    case Con{S.Task{_, S.Hand.runs{+l}, +p, _}, +rest}:
      hand.no(l, rest, idle, W.Hand.number(S.Hand.runs{l}, W.Point.is_new(p)), or.no(Nat.is_eq(0n, l), S.Nats.has(S.Tasks.lanes(rest), 0n), h), g => hands(rest, idle, g))
    case Con{S.Task{_, S.Hand.leaves{+l}, +p, _}, +rest}:
      hand.no(l, rest, idle, W.Hand.number(S.Hand.leaves{l}, W.Point.is_new(p)), or.no(Nat.is_eq(0n, l), S.Nats.has(S.Tasks.lanes(rest), 0n), h), g => hands(rest, idle, g))
    case Con{S.Task{_, S.Hand.left{}, _, _}, +rest}:
      hands(rest, idle, h)
    case Con{S.Task{_, S.Hand.parks{}, _, _}, +rest}:
      hands(rest, idle, h)

def not.has(b: Bool, +c: Bool, h: {(Bool.not(b) && c) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def before(+two: Nat, +c: Ss.Call, +es: List<&2, S.Entry>, +rest: W.Tasks(), +ss: List<&2, S.Said>, ck: Maybe<&2, Ss.Call>, +bs: Mm.Buffers) -> {W.Before(two, Busy(c, es, rest, ss, ck), bs) == W.Before(two, Busy(c, Nil{}, Nil{}, Nil{}, ck), bs) : W.Nats()}:
  match ck:
    case None{}:
      {==}
    case Some{_}:
      {==}

def after(+two: Nat, +c: Ss.Call, +es: List<&2, S.Entry>, +rest: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +r: Nat, +bs: Mm.Buffers, h: {S.Nats.has(S.Tasks.lanes(rest), 0n) == False{} : Bool}) ->
  {W.After(two, Busy(c, es, rest, ss, ck), r, bs) == W.After(two, Busy(c, Nil{}, Nil{}, Nil{}, ck), r, bs) : W.Nats()}:
  Equal.cong(Nat, W.Nats(), z => [z, W.Point.passes(S.Point.call{c}), r], W.Hands(rest, W.At(two, bs, G.At.idle())), W.Hands(Nil{}, W.At(two, bs, G.At.idle())), hands(rest, W.At(two, bs, G.At.idle()), h))

def lanes(+c: Ss.Call, +es: List<&2, S.Entry>, +rest: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, o: S.All.once(Busy(c, es, rest, ss, ck))) -> {S.Nats.has(S.Tasks.lanes(rest), 0n) == False{} : Bool}:
  (_, (_, (l, _))) = o
  not.has(S.Nats.has(S.Tasks.lanes(rest), 0n), S.Nats.once(S.Tasks.lanes(rest)), l)

# FACT. l: any lane but the first one makes such a step
def halt(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e: U32, +w: Nat, +l: Nat, +c: Ss.Call, +es: List<&2, S.Entry>, +rest: W.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +r: Nat, +bs: Mm.Buffers, o: S.All.once(Busy(c, es, rest, ss, ck))) ->
  W.Went(N.Turn{g, x, s, r0, e, w}, 1n+l, Busy(c, es, rest, ss, ck), r, bs, N.All.halt(Busy(c, es, rest, ss, ck)), r, bs):
  +two = N.Prog.two(g)
  +a = Busy(c, es, rest, ss, ck)
  +b = Busy(c, Nil{}, Nil{}, Nil{}, ck)
  W.one(False{}, N.Turn{g, x, s, r0, e, w}, a, r, bs, b, r, bs, ((Inl{{==}}, ({==}, ({==}, Inr{({==}, Inl{(K.le.refl(W.Call.passes(c)), Unit{})})}))), ((({==}, (Unit{}, ({==}, ({==}, {==})))), Unit{}), ({==}, (before(two, c, es, rest, ss, ck, bs), ({==}, after(two, c, es, rest, ss, ck, r, bs, lanes(c, es, rest, ss, ck, o))))))))
