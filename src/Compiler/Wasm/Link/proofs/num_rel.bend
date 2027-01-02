# Link: the numbers that a step gives
# ===================================
#
# A step gives a function a new number only when it is not where it was. Rel(l, n, o) says
# it for one function: l is the new number that the step gave it, n its number now, and o
# its number before. It holds for two lists of slots (pair), and for two parts together
# (both), when the function is there at most once.

import Base
import ../../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../../../Shared/proofs/kit.bend as K
import ../impl.bend as Lk
import ./num_func.bend as F
import ./num_edit.bend as E
import ./num_cells.bend as C
import ./num_mem.bend as Me
import ./num_state.bend as St
import ../../../../Shared/shared.bend as Sd

def Slots() -> Data:
  List<&2, Lk.Slot>

def Where() -> Data:
  Maybe<&2, U32>

def Rel(l: Where(), n: Where(), o: Where()) -> Data:
  match l n:
    case Some{+i} +m:
      {m == l : Where()}
    case None{} None{}:
      Unit
    case None{} Some{+i}:
      {o == n : Where()}

# whatever the number was before
def rel.any(l: Where(), n: Where(), -o: Where(), h: Rel(l, n, None{})) -> Rel(l, n, o):
  match l n:
    case Some{_} _:
      h
    case None{} None{}:
      Unit{}
    case None{} Some{+i}:
      K.none.some(U32, {o == n : Where()}, i, h)

def rel.same(n: Where()) -> Rel(None{}, n, n):
  match n:
    case None{}:
      Unit{}
    case Some{_}:
      {==}

# not both
def Once(a: Where(), b: Where()) -> Data:
  match a b:
    case Some{_} Some{_}:
      K.No(True{})
    case _ _:
      Unit

# FACT: two parts, of which only one has the function
def both(la: Where(), lb: Where(), na: Where(), nb: Where(), oa: Where(), +ob: Where(), a: Rel(la, na, oa), b: Rel(lb, nb, ob), n: Once(na, nb), o: Once(oa, ob)) -> Rel(E.First(U32, lb, la), E.First(U32, na, nb), E.First(U32, oa, ob)):
  match la lb na nb oa:
    case _ Some{_} None{} _ _:
      b
    case _ Some{+i} Some{+j} None{} _:
      K.none.some(U32, {na == lb : Where()}, i, b)
    case _ Some{_} Some{_} Some{_} _:
      K.ft({na == lb : Where()}, n)
    case Some{+i} None{} None{} _ _:
      K.none.some(U32, {nb == la : Where()}, i, a)
    case Some{_} None{} Some{_} _ _:
      a
    case None{} None{} Some{_} _ Some{_}:
      a
    case None{} None{} Some{+i} _ None{}:
      K.none.some(U32, {ob == na : Where()}, i, a)
    case None{} None{} None{} None{} _:
      Unit{}
    case None{} None{} None{} Some{_} None{}:
      b
    case None{} None{} None{} Some{_} Some{+j}:
      K.ft({oa == nb : Where()}, (%b : Once(oa, _); o))

# Slots
# -----

def At(ss: Slots(), +i: U32, +z: Lk.Func) -> Where():
  St.Slots.where(ss, i, z)

# how many slots have it: at most one
def Few(ss: Slots(), +z: Lk.Func) -> Data:
  K.Yes(Nat.is_le(C.Slots.times(ss, z), 1n))

def hit.zero(b: Bool, -n: Nat, h: {Sd.Nat.inc_if(b, n) == 0n : Nat}) -> K.No(b):
  match b:
    case True{}:
      K.zero.succ(K.No(b), n, Equal.sym(Nat, 1n+n, 0n, h))
    case False{}:
      {==}

def hit.rest(b: Bool, -n: Nat, h: {Sd.Nat.inc_if(b, n) == 0n : Nat}) -> {n == 0n : Nat}:
  match b:
    case True{}:
      K.zero.succ({n == 0n : Nat}, n, Equal.sym(Nat, 1n+n, 0n, h))
    case False{}:
      h

# a function that is in no slot has no number
def at.none(ss: Slots(), +i: U32, +z: Lk.Func, +h: {C.Slots.times(ss, z) == 0n : Nat}) -> {At(ss, i, z) == None{} : Where()}:
  match ss:
    case Nil{}:
      {==}
    case Con{+s, +rest}:
      %Equal.sym(Bool, St.Slot.is(s, z), False{}, hit.zero(St.Slot.is(s, z), C.Slots.times(rest, z), h)) : {St.Where.if(_, i, St.Slots.where(rest, U32.inc(i), z)) == None{} : Where()}
      at.none(rest, U32.inc(i), z, hit.rest(St.Slot.is(s, z), C.Slots.times(rest, z), h))

def few.first(b: Bool, +n: Nat, h: K.Yes(Nat.is_le(Sd.Nat.inc_if(b, n), 1n)), e: K.Yes(b)) -> {n == 0n : Nat}:
  match b:
    case True{}:
      K.le.zero(n, h)
    case False{}:
      K.ff({n == 0n : Nat}, e)

def few.rest(b: Bool, +n: Nat, h: K.Yes(Nat.is_le(Sd.Nat.inc_if(b, n), 1n))) -> K.Yes(Nat.is_le(n, 1n)):
  match b:
    case True{}:
      K.le.succ(n, 0n, h)
    case False{}:
      h

# The new numbers of the slots
# ----------------------------

# the slots ts of the numbers from i on, which were ss: the numbers that they give
def Puts(ss: Slots(), ts: Slots(), +i: U32) -> List<&2, Lk.Put>:
  Lk.Slots.puts(ss, ts, i, Nil{})

# b: whether t is where it was
def last.put(b: Bool, t: Lk.Slot, +i: U32, +r: List<&2, Lk.Put>, +z: Lk.Func) -> {Me.Last(Lk.Slot.put(b, t, i, r), z) == E.First(U32, Me.Last(r, z), Me.At(Bool.and(Bool.not(b), St.Slot.is(t, z)), i)) : Where()}:
  match b t:
    case True{} _:
      Equal.sym(Where(), E.First(U32, Me.Last(r, z), None{}), Me.Last(r, z), E.or.none(U32, Me.Last(r, z)))
    case False{} Lk.Slot.free{}:
      Equal.sym(Where(), E.First(U32, Me.Last(r, z), None{}), Me.Last(r, z), E.or.none(U32, Me.Last(r, z)))
    case False{} Lk.Slot.fn{_}:
      {==}

def puts.none.if(b: Bool, +t: Lk.Slot, +i: U32, +r: List<&2, Lk.Put>, +z: Lk.Func, h: K.No(St.Slot.is(t, z)), g: {Me.Last(r, z) == None{} : Where()}) -> {Me.Last(Lk.Slot.put(b, t, i, r), z) == None{} : Where()}:
  +c = b
  -t1 = Me.At(Bool.and(Bool.not(c), St.Slot.is(t, z)), i)
  %Equal.sym(Where(), Me.Last(Lk.Slot.put(c, t, i, r), z), E.First(U32, Me.Last(r, z), t1), last.put(c, t, i, r, z)) : {_ == None{} : Where()}
  %Equal.sym(Where(), Me.Last(r, z), None{}, g) : {E.First(U32, _, t1) == None{} : Where()}
  %Equal.sym(Bool, St.Slot.is(t, z), False{}, h) : {Me.At(Bool.and(Bool.not(c), _), i) == None{} : Where()}
  %Equal.sym(Bool, Bool.and(Bool.not(c), False{}), False{}, K.and.f(Bool.not(c))) : {Me.At(_, i) == None{} : Where()}
  {==}

# slots without the function give it no number
def puts.none(ss: Slots(), ts: Slots(), +i: U32, +z: Lk.Func, +h: {C.Slots.times(ts, z) == 0n : Nat}) -> {Me.Last(Puts(ss, ts, i), z) == None{} : Where()}:
  match ss ts:
    case _ Nil{}:
      {==}
    case Nil{} Con{+t, +more}:
      puts.none.if(False{}, t, i, Puts(ss, more, U32.inc(i)), z, hit.zero(St.Slot.is(t, z), C.Slots.times(more, z), h), puts.none(ss, more, U32.inc(i), z, hit.rest(St.Slot.is(t, z), C.Slots.times(more, z), h)))
    case Con{+s, +rest} Con{+t, +more}:
      puts.none.if(Lk.Slot.is_same(s, t), t, i, Puts(rest, more, U32.inc(i)), z, hit.zero(St.Slot.is(t, z), C.Slots.times(more, z), h), puts.none(rest, more, U32.inc(i), z, hit.rest(St.Slot.is(t, z), C.Slots.times(more, z), h)))

# One list of slots
# -----------------

# slots that are the same have the same function
def same.is(s: Lk.Slot, t: Lk.Slot, +z: Lk.Func, h: K.Yes(Lk.Slot.is_same(s, t))) -> {St.Slot.is(s, z) == St.Slot.is(t, z) : Bool}:
  match s t:
    case Lk.Slot.free{} Lk.Slot.free{}:
      {==}
    case Lk.Slot.fn{+f} Lk.Slot.fn{+g}:
      %F.same(f, g, z, F.eq.cmp(f, g, K.and.l(Lk.Func.same(f, g), U32.is_eq(Lk.Func.type(f), Lk.Func.type(g)), h))) : {Cmp.is_eq(Lk.Func.cmp(z, f)) == Cmp.is_eq(_) : Bool}
      {==}
    case Lk.Slot.free{} Lk.Slot.fn{_}:
      K.ff({St.Slot.is(s, z) == St.Slot.is(t, z) : Bool}, h)
    case Lk.Slot.fn{_} Lk.Slot.free{}:
      K.ff({St.Slot.is(s, z) == St.Slot.is(t, z) : Bool}, h)

# b: whether t is where s was; hs, ht: whether s and t are the function
def slot.rel(b: Bool, hs: Bool, ht: Bool, +i: U32, +l: Where(), +n: Where(), +o: Where(), e: K.Yes(b) -> {hs == ht : Bool}, zn: K.Yes(ht) -> {l == None{} : Where()}, zo: K.Yes(hs) -> {o == None{} : Where()}, ih: Rel(l, n, o)) ->
  Rel(E.First(U32, l, Me.At(Bool.and(Bool.not(b), ht), i)), St.Where.if(ht, i, n), St.Where.if(hs, i, o)):
  match b hs ht:
    case False{} _ True{}:
      %Equal.sym(Where(), l, None{}, zn({==})) : Rel(E.First(U32, _, Some{i}), Some{i}, St.Where.if(hs, i, o))
      {==}
    case True{} True{} True{}:
      %Equal.sym(Where(), l, None{}, zn({==})) : Rel(E.First(U32, _, None{}), Some{i}, Some{i})
      {==}
    case True{} False{} True{}:
      K.ft(Rel(E.First(U32, l, None{}), Some{i}, o), Equal.sym(Bool, hs, b, e({==})))
    case True{} True{} False{}:
      K.ft(Rel(E.First(U32, l, None{}), n, Some{i}), e({==}))
    case _ False{} False{}:
      %Equal.sym(Where(), E.First(U32, l, None{}), l, E.or.none(U32, l)) : Rel(_, n, o)
      ih
    case False{} True{} False{}:
      %Equal.sym(Where(), E.First(U32, l, None{}), l, E.or.none(U32, l)) : Rel(_, n, Some{i})
      rel.any(l, n, Some{i}, (%zo({==}) : Rel(l, n, _); ih))

def slot.step(+b: Bool, +s: Lk.Slot, +t: Lk.Slot, +i: U32, +r: List<&2, Lk.Put>, +z: Lk.Func, +n: Where(), +o: Where(), e: K.Yes(b) -> {St.Slot.is(s, z) == St.Slot.is(t, z) : Bool}, zn: K.Yes(St.Slot.is(t, z)) -> {Me.Last(r, z) == None{} : Where()}, zo: K.Yes(St.Slot.is(s, z)) -> {o == None{} : Where()}, ih: Rel(Me.Last(r, z), n, o)) ->
  Rel(Me.Last(Lk.Slot.put(b, t, i, r), z), St.Where.if(St.Slot.is(t, z), i, n), St.Where.if(St.Slot.is(s, z), i, o)):
  %Equal.sym(Where(), Me.Last(Lk.Slot.put(b, t, i, r), z), E.First(U32, Me.Last(r, z), Me.At(Bool.and(Bool.not(b), St.Slot.is(t, z)), i)), last.put(b, t, i, r, z)) : Rel(_, St.Where.if(St.Slot.is(t, z), i, n), St.Where.if(St.Slot.is(s, z), i, o))
  slot.rel(b, St.Slot.is(s, z), St.Slot.is(t, z), i, Me.Last(r, z), n, o, e, zn, zo, ih)

# FACT: the numbers that some slots give
def pair(ss: Slots(), ts: Slots(), +i: U32, +z: Lk.Func, +ho: Few(ss, z), +hn: Few(ts, z)) -> Rel(Me.Last(Puts(ss, ts, i), z), At(ts, i, z), At(ss, i, z)):
  match ss ts:
    case _ Nil{}:
      Unit{}
    case Nil{} Con{+t, +more}:
      slot.step(False{}, Lk.Slot.free{}, t, i, Puts(ss, more, U32.inc(i)), z, At(more, U32.inc(i), z), None{}, e => K.ff({False{} == St.Slot.is(t, z) : Bool}, e),
        g => puts.none(ss, more, U32.inc(i), z, few.first(St.Slot.is(t, z), C.Slots.times(more, z), hn, g)), g => {==},
        pair(ss, more, U32.inc(i), z, {==}, few.rest(St.Slot.is(t, z), C.Slots.times(more, z), hn)))
    case Con{+s, +rest} Con{+t, +more}:
      slot.step(Lk.Slot.is_same(s, t), s, t, i, Puts(rest, more, U32.inc(i)), z, At(more, U32.inc(i), z), At(rest, U32.inc(i), z), e => same.is(s, t, z, e),
        g => puts.none(rest, more, U32.inc(i), z, few.first(St.Slot.is(t, z), C.Slots.times(more, z), hn, g)),
        g => at.none(rest, U32.inc(i), z, few.first(St.Slot.is(s, z), C.Slots.times(rest, z), ho, g)),
        pair(rest, more, U32.inc(i), z, few.rest(St.Slot.is(s, z), C.Slots.times(rest, z), ho), few.rest(St.Slot.is(t, z), C.Slots.times(more, z), hn)))
