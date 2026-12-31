# roles: the calls that wait, beside those that are done
# ======================================================
#
# The laws of queue_laws.bend are on a helper where no call is done yet. Those that are done only keep their tickets, so the laws hold
# with them too. And no more calls wait than there are tickets with a slot.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Np
import ../../../../Shared/proofs/u32.bend as Ub
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Pr
import ../cut.bend as Cu
import ./slots_table.bend as T
import ./slots_number.bend as Nu
import ./talk_held.bend as H
import ./queue_spec.bend as Q

def Us() -> Data:
  List<&2, U32>

def Miss(+ts: Us(), +t: U32) -> Data:
  {H.Names.miss(ts, t) == True{} : Bool}

def Differ(+ts: Us()) -> Data:
  {H.Names.differ(ts) == True{} : Bool}

# Tickets
# -------

def not.sym(+a: U32, +b: U32, h: {Bool.not(U32.is_eq(a, b)) == True{} : Bool}) -> {Bool.not(U32.is_eq(b, a)) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(b, a), False{}, Np.eq.sym(a, b, False{}, K.not.t(U32.is_eq(a, b), h))) : {Bool.not(_) == True{} : Bool}
  {==}

# the ticket x after those of ds
def miss.drop(ds: List<&2, H.Call>, +x: U32, +ts: Us(), +t: U32, h: Miss(H.Calls.names(ds, Con{x, ts}), t)) -> Miss(H.Calls.names(ds, ts), t):
  match ds h:
    case Nil{} h1: K.and.r(Bool.not(U32.is_eq(x, t)), H.Names.miss(ts, t), h1)
    case Con{H.Call{+u, _}, +rest} +h1:
      +n = {Bool.not(U32.is_eq(u, t)) : Bool}
      K.and.i(n, H.Names.miss(H.Calls.names(rest, ts), t), K.and.l(n, H.Names.miss(H.Calls.names(rest, Con{x, ts}), t), h1), miss.drop(rest, x, ts, t, K.and.r(n, H.Names.miss(H.Calls.names(rest, Con{x, ts}), t), h1)))

def differ.drop(ds: List<&2, H.Call>, +x: U32, +ts: Us(), h: Differ(H.Calls.names(ds, Con{x, ts}))) -> Differ(H.Calls.names(ds, ts)):
  match ds h:
    case Nil{} h1: K.and.r(H.Names.miss(ts, x), H.Names.differ(ts), h1)
    case Con{H.Call{+u, _}, +rest} +h1:
      +l = {H.Calls.names(rest, Con{x, ts}) : Us()}
      K.and.i(H.Names.miss(H.Calls.names(rest, ts), u), H.Names.differ(H.Calls.names(rest, ts)), miss.drop(rest, x, ts, u, K.and.l(H.Names.miss(l, u), H.Names.differ(l), h1)), differ.drop(rest, x, ts, K.and.r(H.Names.miss(l, u), H.Names.differ(l), h1)))

def miss.at(ds: List<&2, H.Call>, +x: U32, +ts: Us(), +t: U32, h: Miss(H.Calls.names(ds, Con{x, ts}), t)) -> {Bool.not(U32.is_eq(x, t)) == True{} : Bool}:
  match ds h:
    case Nil{} h1: K.and.l(Bool.not(U32.is_eq(x, t)), H.Names.miss(ts, t), h1)
    case Con{H.Call{+u, _}, +rest} h1: miss.at(rest, x, ts, t, K.and.r(Bool.not(U32.is_eq(u, t)), H.Names.miss(H.Calls.names(rest, Con{x, ts}), t), h1))

def miss.front(ds: List<&2, H.Call>, +x: U32, +ts: Us(), h: Differ(H.Calls.names(ds, Con{x, ts}))) -> Miss(H.Calls.names(ds, ts), x):
  match ds h:
    case Nil{} h1: K.and.l(H.Names.miss(ts, x), H.Names.differ(ts), h1)
    case Con{H.Call{+u, _}, +rest} +h1:
      +l = {H.Calls.names(rest, Con{x, ts}) : Us()}
      K.and.i(Bool.not(U32.is_eq(u, x)), H.Names.miss(H.Calls.names(rest, ts), x), not.sym(x, u, miss.at(rest, x, ts, u, K.and.l(H.Names.miss(l, u), H.Names.differ(l), h1))), miss.front(rest, x, ts, K.and.r(H.Names.miss(l, u), H.Names.differ(l), h1)))

# the tickets of the call that starts, of those that are done and of those that still wait
def Turned(+ds: List<&2, H.Call>, u: Maybe<&2, Q.Turn>) -> Data:
  match u:
    case None{}: Differ(H.Calls.names(ds, Nil{}))
    case Some{Q.Turn{+t, +o, +qs}}: Differ(H.Calls.names([H.Call{t, o}], H.Calls.names(ds, H.Nexts.names(qs))))

# FACT: they differ after Fun.next
def turned(qs: H.Nexts(), +ds: List<&2, H.Call>, h: Differ(H.Calls.names(ds, H.Nexts.names(qs)))) -> Turned(ds, Q.Nexts.turn(qs)):
  match qs h:
    case Nil{} h1: h1
    case Con{H.Next{+t, Some{+o}}, +rest} +h1:
      +l = {H.Nexts.names(rest) : Us()}
      K.and.i(H.Names.miss(H.Calls.names(ds, l), t), H.Names.differ(H.Calls.names(ds, l)), miss.front(ds, t, l, h1), differ.drop(ds, t, l, h1))
    case Con{H.Next{+t, None{}}, +rest} h1: turned(rest, ds, differ.drop(ds, t, H.Nexts.names(rest), h1))

def differ.rest(ds: List<&2, H.Call>, +ts: Us(), h: Differ(H.Calls.names(ds, ts))) -> Differ(ts):
  match ds h:
    case Nil{} h1: h1
    case Con{H.Call{+u, _}, +rest} h1: differ.rest(rest, ts, K.and.r(H.Names.miss(H.Calls.names(rest, ts), u), H.Names.differ(H.Calls.names(rest, ts)), h1))

# What the helper has
# -------------------

# both sides know the calls ds
def Dones(t: Pr.Talk, +ds: List<&2, H.Call>) -> Data:
  match t:
    case Pr.Talk{_, _, _, _, _, work, _, _}: H.Calls.seen(ds, work)

# FACT: without the calls that are done
def done.out(t: Pr.Talk, +cs: List<&2, Cu.Cut>, +ds: List<&2, H.Call>, +qs: H.Nexts(), +ss: H.Seens(), +m: T.Mem(), h: H.Worker.has(t, cs, Nil{}, ds, qs, ss, m)) ->
  Gc.And(H.Worker.has(t, cs, Nil{}, Nil{}, qs, ss, m), Gc.And(Dones(t, ds), Differ(H.Calls.names(ds, H.Nexts.names(qs))))):
  match t h:
    case Pr.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} Tuple{hg, Tuple{Tuple{ho, +hd}, Tuple{hw, Tuple{Tuple{hr, hs}, more}}}}:
      ((hg, ((ho, differ.rest(ds, H.Nexts.names(qs), hd)), (hw, ((hr, Unit{}), more)))), (hs, hd))

# FACT: and with them again
def done.in(t: Pr.Talk, +cs: List<&2, Cu.Cut>, +run: List<&2, H.Call>, +ds: List<&2, H.Call>, +qs: H.Nexts(), +ss: H.Seens(), +m: T.Mem(), +hs: Dones(t, ds), +hd: Differ(H.Calls.names(run, H.Calls.names(ds, H.Nexts.names(qs)))), h: H.Worker.has(t, cs, run, Nil{}, qs, ss, m)) ->
  H.Worker.has(t, cs, run, ds, qs, ss, m):
  match t hs h:
    case Pr.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} +hs1 Tuple{hg, Tuple{Tuple{ho, _}, Tuple{hw, Tuple{Tuple{hr, _}, more}}}}: (hg, ((ho, hd), (hw, ((hr, hs1), more))))

# How many wait
# -------------

# the numbers of the tickets are below n
def Below(ts: Us(), +n: Nat) -> Data:
  match ts:
    case Nil{}: Unit
    case Con{t, rest}: Gc.And(Gc.Le(1n+U32.to_nat(t), n), Below(rest, n))

# the tickets without the one with the number p
def Less(ts: Us(), +p: Nat) -> Us():
  match ts:
    case Nil{}: Nil{}
    case Con{+t, +rest}: Bool.pick(Us(), Nat.is_eq(U32.to_nat(t), p), rest, Con{t, Less(rest, p)})

def Len(+ts: Us()) -> Nat:
  List.length(&2, U32, ts)

def less.len.if(b: Bool, +t: U32, +rest: Us(), +p: Nat, +h: Gc.Le(Len(rest), 1n+Len(Less(rest, p)))) -> Gc.Le(1n+Len(rest), 1n+Len(Bool.pick(Us(), b, rest, Con{t, Less(rest, p)}))):
  match b:
    case True{}: K.le.refl(Len(rest))
    case False{}: h

def less.len(ts: Us(), +p: Nat) -> Gc.Le(Len(ts), 1n+Len(Less(ts, p))):
  match ts:
    case Nil{}: {==}
    case Con{+t, +rest}: less.len.if(Nat.is_eq(U32.to_nat(t), p), t, rest, p, less.len(rest, p))

def less.miss.if(b: Bool, +t: U32, +rest: Us(), +p: Nat, +x: U32, +h: Miss(Con{t, rest}, x), +g: Miss(Less(rest, p), x)) -> Miss(Bool.pick(Us(), b, rest, Con{t, Less(rest, p)}), x):
  match b:
    case True{}: K.and.r(Bool.not(U32.is_eq(t, x)), H.Names.miss(rest, x), h)
    case False{}: K.and.i(Bool.not(U32.is_eq(t, x)), H.Names.miss(Less(rest, p), x), K.and.l(Bool.not(U32.is_eq(t, x)), H.Names.miss(rest, x), h), g)

def less.miss(ts: Us(), +p: Nat, +x: U32, +h: Miss(ts, x)) -> Miss(Less(ts, p), x):
  match ts h:
    case Nil{} _: {==}
    case Con{+t, +rest} +h1: less.miss.if(Nat.is_eq(U32.to_nat(t), p), t, rest, p, x, h1, less.miss(rest, p, x, K.and.r(Bool.not(U32.is_eq(t, x)), H.Names.miss(rest, x), h1)))

def less.differ.if(b: Bool, +t: U32, +rest: Us(), +p: Nat, +hd: Differ(rest), +g: Miss(Less(rest, p), t), +d: Differ(Less(rest, p))) -> Differ(Bool.pick(Us(), b, rest, Con{t, Less(rest, p)})):
  match b:
    case True{}: hd
    case False{}: K.and.i(H.Names.miss(Less(rest, p), t), H.Names.differ(Less(rest, p)), g, d)

def less.differ(ts: Us(), +p: Nat, h: Differ(ts)) -> Differ(Less(ts, p)):
  match ts h:
    case Nil{} _: {==}
    case Con{+t, +rest} +h1:
      +hm = {K.and.l(H.Names.miss(rest, t), H.Names.differ(rest), h1) : Miss(rest, t)}
      +hd = {K.and.r(H.Names.miss(rest, t), H.Names.differ(rest), h1) : Differ(rest)}
      less.differ.if(Nat.is_eq(U32.to_nat(t), p), t, rest, p, hd, less.miss(rest, p, t, hm), less.differ(rest, p, hd))

# two tickets with one number are one
def same.num(+t: U32, +u: U32, +h: {U32.to_nat(t) == U32.to_nat(u) : Nat}) -> {t == u : U32}:
  Equal.trans(U32, t, U32.from_nat(U32.to_nat(u)), u, (%h : {t == U32.from_nat(_) : U32}; Equal.sym(U32, U32.from_nat(U32.to_nat(t)), t, Ub.back(t))), Ub.back(u))

def num.ne(b: Bool, +t: U32, +u: U32, +e: {Nat.is_eq(U32.to_nat(u), U32.to_nat(t)) == b : Bool}, +h: {U32.is_eq(u, t) == False{} : Bool}) -> {b == False{} : Bool}:
  match b e:
    case False{} _: {==}
    case True{} +e1:
      Equal.trans(Bool, True{}, U32.is_eq(u, u), False{}, Equal.sym(Bool, U32.is_eq(u, u), True{}, Np.eq.same(u)), (%same.num(t, u, Equal.sym(Nat, U32.to_nat(u), U32.to_nat(t), K.eq.nat(U32.to_nat(u), U32.to_nat(t), e1))) : {U32.is_eq(u, _) == False{} : Bool}; h))

# FACT: a number below 1 + p that is not p is below p
def step.down(+x: Nat, +p: Nat, +h: Gc.Le(1n+x, 1n+p), +ne: {Nat.is_eq(x, p) == False{} : Bool}) -> Gc.Le(1n+x, p):
  K.lt.le(x, p, K.lt.before(x, p, K.le.lt(x, 1n+p, h), ne))

# all others are below p when one has the number p
def rest.below(ts: Us(), +t: U32, h: Below(ts, 1n+U32.to_nat(t)), +m: Miss(ts, t)) -> Below(ts, U32.to_nat(t)):
  match ts h m:
    case Nil{} _ _: Unit{}
    case Con{+u, +rest} Tuple{+a, more} +m1:
      (step.down(U32.to_nat(u), U32.to_nat(t), a, num.ne(Nat.is_eq(U32.to_nat(u), U32.to_nat(t)), t, u, {==}, K.not.t(U32.is_eq(u, t), K.and.l(Bool.not(U32.is_eq(u, t)), H.Names.miss(rest, t), m1)))),
        rest.below(rest, t, more, K.and.r(Bool.not(U32.is_eq(u, t)), H.Names.miss(rest, t), m1)))

def less.below.if(b: Bool, +t: U32, +rest: Us(), +p: Nat, +e: {Nat.is_eq(U32.to_nat(t), p) == b : Bool}, +a: Gc.Le(1n+U32.to_nat(t), 1n+p), +more: Below(rest, 1n+p), +m: Miss(rest, t), g: Below(Less(rest, p), p)) -> Below(Bool.pick(Us(), b, rest, Con{t, Less(rest, p)}), p):
  match b e:
    case True{} +e1:
      +ep = {K.eq.nat(U32.to_nat(t), p, e1) : {U32.to_nat(t) == p : Nat}}
      %ep : Below(rest, _)
      rest.below(rest, t, (%Equal.sym(Nat, U32.to_nat(t), p, ep) : Below(rest, 1n+_); more), m)
    case False{} +e1: (step.down(U32.to_nat(t), p, a, e1), g)

def less.below(ts: Us(), +p: Nat, h: Below(ts, 1n+p), +d: Differ(ts)) -> Below(Less(ts, p), p):
  match ts h d:
    case Nil{} _ _: Unit{}
    case Con{+t, +rest} Tuple{+a, +more} +d1:
      less.below.if(Nat.is_eq(U32.to_nat(t), p), t, rest, p, {==}, a, more, K.and.l(H.Names.miss(rest, t), H.Names.differ(rest), d1), less.below(rest, p, more, K.and.r(H.Names.miss(rest, t), H.Names.differ(rest), d1)))

def few(n: Nat, +ts: Us(), +h: Below(ts, n), +d: Differ(ts)) -> Gc.Le(Len(ts), n):
  match n ts h:
    case 0n Nil{} _: {==}
    case 0n Con{+t, +rest} Tuple{a, _}: K.ff(Gc.Le(1n+Len(rest), 0n), a)
    case 1n+(+p) +ts1 +h1: K.le.trans(Len(ts1), 1n+Len(Less(ts1, p)), 1n+p, less.len(ts1, p), few(p, Less(ts1, p), less.below(ts1, p, h1, d), less.differ(ts1, p, d)))

def seen.below(qs: H.Nexts(), +cs: List<&2, Cu.Cut>, +work: Pr.Table(Pa.Offer), +ss: H.Seens(), h: H.Nexts.seen(qs, cs, work, ss)) -> Below(H.Nexts.names(qs), Nu.Room()):
  match qs h:
    case Nil{} _: Unit{}
    case Con{H.Next{+t, +o}, +rest} Tuple{Tuple{a, _}, Tuple{_, more}}: (a, seen.below(rest, cs, work, ss, more))

def names.len(qs: H.Nexts()) -> {Len(H.Nexts.names(qs)) == List.length(&2, H.Next, qs) : Nat}:
  match qs:
    case Nil{}: {==}
    case Con{H.Next{_, _}, +rest}: Equal.cong(Nat, Nat, n => 1n+n, Len(H.Nexts.names(rest)), List.length(&2, H.Next, rest), names.len(rest))

def differ.run(run: List<&2, H.Call>, +ds: List<&2, H.Call>, +ts: Us(), h: Differ(H.Calls.names(run, H.Calls.names(ds, ts)))) -> Differ(ts):
  differ.rest(ds, ts, differ.rest(run, H.Calls.names(ds, ts), h))

# FACT: at most as many calls wait as there are tickets with a slot
def queue.few(t: Pr.Talk, +cs: List<&2, Cu.Cut>, +run: List<&2, H.Call>, +ds: List<&2, H.Call>, +qs: H.Nexts(), +ss: H.Seens(), +m: T.Mem(), h: H.Worker.has(t, cs, run, ds, qs, ss, m)) -> Gc.Le(List.length(&2, H.Next, qs), Nu.Room()):
  match t h:
    case Pr.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} Tuple{_, Tuple{Tuple{_, +hd}, Tuple{_, Tuple{_, Tuple{hs, _}}}}}:
      %names.len(qs) : Gc.Le(_, Nu.Room())
      few(Nu.Room(), H.Nexts.names(qs), seen.below(qs, cs, work, ss, hs), differ.run(run, ds, H.Nexts.names(qs), hd))
