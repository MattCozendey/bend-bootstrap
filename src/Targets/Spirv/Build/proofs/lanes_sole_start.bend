# No lane owes a word at the start
# ================================
#
# For Sole of ./lanes_sole.bend: when no lane owes a word, the list of the owed records is empty. LEMMA sole.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sg
import ../../Machine/proofs/slice.bend as Sc
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_sole.bend as So
import ./lanes_sole_words.bend as Os

def Nats() -> Data:
  List<&2, Nat>

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# the lanes before n owe no word
def Calm(n: Nat, +bs: Mm.Buffers, +two: Nat, +e: U32) -> Data:
  match n:
    case 0n:
      Unit
    case 1n++l:
      Gc.And(No(So.Owes(bs, two, e, l)), Calm(l, bs, two, e))

def more(+bs: Mm.Buffers, +two: Nat, +e: U32, +l: Nat, n: No(So.Owes(bs, two, e, l)), h: {So.Owed(l, bs, two, e) == Nil{} : Nats()}) -> {So.Owed(1n+l, bs, two, e) == Nil{} : Nats()}:
  %Equal.sym(Bool, So.Owes(bs, two, e, l), False{}, n) : {Bool.pick(Nats(), _, Con{So.Record(bs, two, l), So.Owed(l, bs, two, e)}, So.Owed(l, bs, two, e)) == Nil{} : Nats()}
  h

def none(n: Nat, +bs: Mm.Buffers, +two: Nat, +e: U32, h: Calm(n, bs, two, e)) -> {So.Owed(n, bs, two, e) == Nil{} : Nats()}:
  match n h:
    case 0n _:
      {==}
    case 1n++l Tuple{a, r}:
      more(bs, two, e, l, a, none(l, bs, two, e, r))

# LEMMA
def sole(+bs: Mm.Buffers, +two: Nat, +e: U32, h: Calm(64n, bs, two, e)) -> So.Sole(bs, two, e):
  %Equal.sym(Nats(), So.Owed(64n, bs, two, e), Nil{}, none(64n, bs, two, e, h)) : S.Yes(S.Nats.once(_))
  {==}

# a link that the lane l sees is there
def slot(+bs: Mm.Buffers, +l: Nat, +two: Nat, +v: Mm.Buffers, +i: Nat, +x: U32, +hi: Gc.Le(1n+i, 128n), +w: S.View.of(bs, l, two, v), h: S.Link.is(v, two, Gr.U(i), x)) -> Bt.Slot.is(bs, two, l, i, x):
  +n = Sg.Slice.size(two)
  +o = Nat.mul(l, n)
  +k = Nat.add(Sg.Slice.links(two), i)
  +lt = {(%K.add.comm(Sg.Slice.links(two), 128n) : Gc.Le(1n+k, _); %K.add.succ(Sg.Slice.links(two), i) : Gc.Le(_, Nat.add(Sg.Slice.links(two), 128n)); K.le.mono(Sg.Slice.links(two), 1n+i, 128n, hi)) : Gc.Le(1n+k, n)}
  +same = Sc.words.at(n, v, bs, Gr.U(o), k, K.le.lt(k, n, lt), K.p2.fst(Sc.Words.same(n, v, bs, Gr.U(o)), K.P2({W.Size(v, 0) == Some{Gr.U(n)} : Maybe<&2, U32>}, Sc.Shared.same(v, bs)), w))
  %Gr.add.nat(o, k) : {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>}
  %same : {_ == Some{x} : Maybe<&2, U32>}
  %Gr.add.nat(Sg.Slice.links(two), i) : {Me.Read(v, 0, _) == Some{x} : Maybe<&2, U32>}
  h

def self(+e: U32, +h: S.Yes(U32.is_lt(e, e))) -> Empty:
  K.ft(Empty, (%h : {_ == False{} : Bool}; Q.lt.not(e, e, h)))

def unlike(b: Bool, +x: U32, +e: U32, +q: {U32.is_eq(x, e) == b : Bool}, h: S.Yes(U32.is_lt(x, e))) -> No(b):
  match b:
    case False{}:
      {==}
    case True{}:
      Empty.absurd(No(True{}), self(e, (%Q.eq.of(x, e, q) : S.Yes(U32.is_lt(_, e)); h)))

# LEMMA: a lane that sees no owed word
def free(+bs: Mm.Buffers, +l: Nat, +two: Nat, +v: Mm.Buffers, +e: U32, +w: S.View.of(bs, l, two, v), h: S.Link.is(v, two, G.At.echo(), 0)) -> No(So.Owes(bs, two, e, l)):
  Os.free(bs, two, e, l, slot(bs, l, two, v, 104n, 0, {==}, w, h))

# LEMMA: a lane with an older epoch
def older(+bs: Mm.Buffers, +l: Nat, +two: Nat, +v: Mm.Buffers, +e: U32, +x: U32, +w: S.View.of(bs, l, two, v), h: S.Link.is(v, two, G.At.epoch(), x), lt: S.Yes(U32.is_lt(x, e))) -> No(So.Owes(bs, two, e, l)):
  Os.older(bs, two, e, l, x, slot(bs, l, two, v, 47n, x, {==}, w, h), unlike(U32.is_eq(x, e), x, e, {==}, lt))

# LEMMA: the first lane sees the words as they are
def first(+bs: Mm.Buffers, +two: Nat, +e: U32, h: S.Link.is(bs, two, G.At.echo(), 0)) -> No(So.Owes(bs, two, e, 0n)):
  Os.free(bs, two, e, 0n, (%Gr.add.nat(Sg.Slice.links(two), 104n) : {Me.Read(bs, 0, _) == Some{0} : Maybe<&2, U32>}; h))
