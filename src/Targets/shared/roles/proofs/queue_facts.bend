# roles: the queue of a helper, when a call comes or goes
# =======================================================
#
# What Nexts.seen and Nexts.only of talk_held.bend say after a call is put at the end, or is given another item. The memory
# comes in queue_links.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as Ub
import ../../../../Shared/proofs/numop.bend as Np
import ../../../../Compiler/Names/proof.bend as Nm
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Pr
import ../../../Pair/proofs/link/tables.bend as Tb
import ../cut.bend as Cu
import ./slots_number.bend as Nu
import ./talk_held.bend as H
import ./talk_slots.bend as Ts

def Works() -> Data:
  Pr.Table(Pa.Offer)

def Item() -> Data:
  Maybe<&2, Pa.Offer>

# The calls
# ---------

# the call k gets the item o, or none
def Work(o: Item(), +work: Works(), +k: U32) -> Works():
  match o:
    case Some{x}: Pr.Table.put(~Pa.Offer, work, k, x)
    case None{}: Pr.Table.del(~Pa.Offer, work, k)

def work.at(o: Item(), +work: Works(), +k: U32, +t: U32) -> {Pr.Table.get(~Pa.Offer, Work(o, work, k), t) == Tb.pick(Pa.Offer, U32.is_eq(k, t), o, Pr.Table.get(~Pa.Offer, work, t)) : Item()}:
  match o:
    case Some{+x}: Tb.table.put(~Pa.Offer, work, k, x, t)
    case None{}: Tb.table.del(~Pa.Offer, work, k, t)

def work.other(+o: Item(), +work: Works(), +k: U32, +t: U32, +ne: {U32.is_eq(k, t) == False{} : Bool}) -> {Pr.Table.get(~Pa.Offer, Work(o, work, k), t) == Pr.Table.get(~Pa.Offer, work, t) : Item()}:
  %ne : {Pr.Table.get(~Pa.Offer, Work(o, work, k), t) == Tb.pick(Pa.Offer, _, o, Pr.Table.get(~Pa.Offer, work, t)) : Item()}
  work.at(o, work, k, t)

def work.own(+o: Item(), +work: Works(), +k: U32) -> {Pr.Table.get(~Pa.Offer, Work(o, work, k), k) == o : Item()}:
  %Nm.u32.refl(k) : {Pr.Table.get(~Pa.Offer, Work(o, work, k), k) == Tb.pick(Pa.Offer, _, o, Pr.Table.get(~Pa.Offer, work, k)) : Item()}
  work.at(o, work, k, k)

# The slots
# ---------

def tick.if(b: Bool, +t: U32, +k: U32, +lt: Gc.Le(1n+U32.to_nat(t), Nu.Room()), +e: {Nat.is_eq(Nu.Ticket(t), Nu.Ticket(k)) == b : Bool}, +ne: {U32.is_eq(k, t) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}: Equal.trans(Bool, True{}, U32.is_eq(k, t), False{}, Equal.sym(Bool, U32.is_eq(k, t), True{}, Ts.cell.own(t, k, lt, e)), ne)
    case False{}: {==}

# FACT: two tickets, of which one has a slot, never have the same one
def tick.ne(+t: U32, +k: U32, +lt: Gc.Le(1n+U32.to_nat(t), Nu.Room()), +ne: {U32.is_eq(k, t) == False{} : Bool}) -> {Nat.is_eq(Nu.Ticket(k), Nu.Ticket(t)) == False{} : Bool}:
  %Np.neq.sym(Nu.Ticket(t), Nu.Ticket(k)) : {_ == False{} : Bool}
  tick.if(Nat.is_eq(Nu.Ticket(t), Nu.Ticket(k)), t, k, lt, {==}, ne)

def put.other(+ss: H.Seens(), +k: U32, +s: Ts.X(), +t: U32, +lt: Gc.Le(1n+U32.to_nat(t), Nu.Room()), +ne: {U32.is_eq(k, t) == False{} : Bool}) -> {H.Seens.at(Ts.Put(ss, Nu.Ticket(k), s), Nu.Ticket(t)) == H.Seens.at(ss, Nu.Ticket(t)) : Ts.X()}:
  %tick.ne(t, k, lt, ne) : {H.Seens.at(Ts.Put(ss, Nu.Ticket(k), s), Nu.Ticket(t)) == Ts.Pick(_, s, H.Seens.at(ss, Nu.Ticket(t))) : Ts.X()}
  Ts.at.set(ss, Nu.Ticket(k), s, Nu.Ticket(t))

def free.other(+b: Bool, +ss: H.Seens(), +k: U32, +t: U32, +e: {Nat.is_lt(Nu.Ticket(k), Ts.Len(ss)) == b : Bool}, +lt: Gc.Le(1n+U32.to_nat(t), Nu.Room()), +ne: {U32.is_eq(k, t) == False{} : Bool}) ->
  {H.Seens.at(Ts.Free(b, ss, Nu.Ticket(k)), Nu.Ticket(t)) == H.Seens.at(ss, Nu.Ticket(t)) : Ts.X()}:
  %tick.ne(t, k, lt, ne) : {H.Seens.at(Ts.Free(b, ss, Nu.Ticket(k)), Nu.Ticket(t)) == Ts.Pick(_, None{}, H.Seens.at(ss, Nu.Ticket(t))) : Ts.X()}
  Ts.at.free(b, ss, Nu.Ticket(k), Nu.Ticket(t), e)

# Queues whose slots stay
# -----------------------

def Miss(+qs: H.Nexts(), +k: U32) -> Data:
  {H.Names.miss(H.Nexts.names(qs), k) == True{} : Bool}

def Differ(+qs: H.Nexts()) -> Data:
  {H.Names.differ(H.Nexts.names(qs)) == True{} : Bool}

def miss.ne(+t: U32, +rest: H.Nexts(), +o: Item(), +k: U32, +h: Miss(Con{H.Next{t, o}, rest}, k)) -> {U32.is_eq(k, t) == False{} : Bool}:
  Np.eq.sym(t, k, False{}, K.not.t(U32.is_eq(t, k), K.and.l(Bool.not(U32.is_eq(t, k)), H.Names.miss(H.Nexts.names(rest), k), h)))

def miss.rest(+t: U32, +rest: H.Nexts(), +o: Item(), +k: U32, +h: Miss(Con{H.Next{t, o}, rest}, k)) -> Miss(rest, k):
  K.and.r(Bool.not(U32.is_eq(t, k)), H.Names.miss(H.Nexts.names(rest), k), h)

# each call that waits has a slot
def Fits(qs: H.Nexts()) -> Data:
  match qs:
    case Nil{}: Unit
    case Con{H.Next{t, _}, rest}: Gc.And(Gc.Le(1n+U32.to_nat(t), Nu.Room()), Fits(rest))

def fits.of(qs: H.Nexts(), +cs: List<&2, Cu.Cut>, +work: Works(), +ss: H.Seens(), h: H.Nexts.seen(qs, cs, work, ss)) -> Fits(qs):
  match qs h:
    case Nil{} _: Unit{}
    case Con{H.Next{+t, +o}, +rest} Tuple{Tuple{lt, _}, Tuple{_, more}}: (lt, fits.of(rest, cs, work, ss, more))

# the slots of qs are the same in tt
def Same(qs: H.Nexts(), +ss: H.Seens(), +tt: H.Seens()) -> Data:
  match qs:
    case Nil{}: Unit
    case Con{H.Next{+t, _}, rest}: Gc.And({H.Seens.at(tt, Nu.Ticket(t)) == H.Seens.at(ss, Nu.Ticket(t)) : Ts.X()}, Same(rest, ss, tt))

def same.put(qs: H.Nexts(), +ss: H.Seens(), +k: U32, +s: Ts.X(), f: Fits(qs), +m: Miss(qs, k)) -> Same(qs, ss, Ts.Put(ss, Nu.Ticket(k), s)):
  match qs f m:
    case Nil{} _ _: Unit{}
    case Con{H.Next{+t, +o}, +rest} Tuple{+lt, more} +m1: (put.other(ss, k, s, t, lt, miss.ne(t, rest, o, k, m1)), same.put(rest, ss, k, s, more, miss.rest(t, rest, o, k, m1)))

def same.free(qs: H.Nexts(), +b: Bool, +ss: H.Seens(), +k: U32, +e: {Nat.is_lt(Nu.Ticket(k), Ts.Len(ss)) == b : Bool}, f: Fits(qs), +m: Miss(qs, k)) -> Same(qs, ss, Ts.Free(b, ss, Nu.Ticket(k))):
  match qs f m:
    case Nil{} _ _: Unit{}
    case Con{H.Next{+t, +o}, +rest} Tuple{+lt, more} +m1: (free.other(b, ss, k, t, e, lt, miss.ne(t, rest, o, k, m1)), same.free(rest, b, ss, k, e, more, miss.rest(t, rest, o, k, m1)))

# FACT: a change of a call that does not wait leaves the queue
def seen.move(qs: H.Nexts(), +cs: List<&2, Cu.Cut>, +x: Item(), +work: Works(), +k: U32, +ss: H.Seens(), +tt: H.Seens(), +m: Miss(qs, k), s: Same(qs, ss, tt), h: H.Nexts.seen(qs, cs, work, ss)) -> H.Nexts.seen(qs, cs, Work(x, work, k), tt):
  match qs m s h:
    case Nil{} _ _ _: Unit{}
    case Con{H.Next{+t, +o}, +rest} +m1 Tuple{+e, more} Tuple{Tuple{lt, +g}, Tuple{Tuple{+v, Tuple{+a, +md}}, after}}:
      ((lt, Equal.trans(Item(), Pr.Table.get(~Pa.Offer, Work(x, work, k), t), Pr.Table.get(~Pa.Offer, work, t), o, work.other(x, work, k, t, miss.ne(t, rest, o, k, m1)), g)),
        ((v, (Equal.trans(Ts.X(), H.Seens.at(tt, Nu.Ticket(t)), H.Seens.at(ss, Nu.Ticket(t)), Some{H.Seen{H.Nexts.first(rest), v}}, e, a), md)), seen.move(rest, cs, x, work, k, ss, tt, miss.rest(t, rest, o, k, m1), more, after)))

# FACT: and the calls that run stay, too
def calls.move(rs: List<&2, H.Call>, +x: Item(), +work: Works(), +k: U32, +m: {H.Names.miss(H.Calls.names(rs, Nil{}), k) == True{} : Bool}, h: H.Calls.seen(rs, work)) -> H.Calls.seen(rs, Work(x, work, k)):
  match rs m h:
    case Nil{} _ _: Unit{}
    case Con{H.Call{+t, +o}, +rest} +m1 Tuple{+g, more}:
      +r = H.Names.miss(H.Calls.names(rest, Nil{}), k)
      (Equal.trans(Item(), Pr.Table.get(~Pa.Offer, Work(x, work, k), t), Pr.Table.get(~Pa.Offer, work, t), Some{o}, work.other(x, work, k, t, Np.eq.sym(t, k, False{}, K.not.t(U32.is_eq(t, k), K.and.l(Bool.not(U32.is_eq(t, k)), r, m1)))), g),
        calls.move(rest, x, work, k, K.and.r(Bool.not(U32.is_eq(t, k)), r, m1), more))

# A call at the end
# -----------------

def Snoc(qs: H.Nexts(), +q: H.Next) -> H.Nexts():
  match qs:
    case Nil{}: [q]
    case Con{p, rest}: Con{p, Snoc(rest, q)}

# the state n, with the value of x
def Relink(x: Ts.X(), +n: Nat) -> Ts.X():
  match x:
    case Some{H.Seen{_, v}}: Some{H.Seen{n, v}}
    case None{}: None{}

# the last call, or d
def End(qs: H.Nexts(), +d: U32) -> U32:
  match qs:
    case Nil{}: d
    case Con{H.Next{+t, _}, rest}: End(rest, t)

def end.last(qs: H.Nexts(), +d: U32) -> {H.Nexts.last(qs, 1n+U32.to_nat(d)) == 1n+U32.to_nat(End(qs, d)) : Nat}:
  match qs:
    case Nil{}: {==}
    case Con{H.Next{+t, _}, +rest}: end.last(rest, t)

# the slots of qs are the same in tt, but the state of the last one is n
def Linked(qs: H.Nexts(), +n: Nat, +ss: H.Seens(), +tt: H.Seens()) -> Data:
  match qs:
    case Nil{}: Unit
    case Con{H.Next{+t, _}, Nil{}}: {H.Seens.at(tt, Nu.Ticket(t)) == Relink(H.Seens.at(ss, Nu.Ticket(t)), n) : Ts.X()}
    case Con{H.Next{+t, _}, Con{q, rest}}: Gc.And({H.Seens.at(tt, Nu.Ticket(t)) == H.Seens.at(ss, Nu.Ticket(t)) : Ts.X()}, Linked(Con{q, rest}, n, ss, tt))

def end.ne(qs: H.Nexts(), +d: U32, +k: U32, +a: {U32.is_eq(d, k) == False{} : Bool}, +m: Miss(qs, k)) -> {U32.is_eq(End(qs, d), k) == False{} : Bool}:
  match qs m:
    case Nil{} _: a
    case Con{H.Next{+t, +o}, +rest} +m1: end.ne(rest, t, k, Np.eq.sym(k, t, False{}, miss.ne(t, rest, o, k, m1)), miss.rest(t, rest, o, k, m1))

def Link(+ss: H.Seens(), +l: U32, +n: Nat) -> H.Seens():
  Ts.Put(ss, Nu.Ticket(l), Relink(H.Seens.at(ss, Nu.Ticket(l)), n))

def linked.of(qs: H.Nexts(), +d: U32, +n: Nat, +ss: H.Seens(), f: Fits(qs), +di: Differ(qs)) -> Linked(qs, n, ss, Link(ss, End(qs, d), n)):
  match qs f di:
    case Nil{} _ _: Unit{}
    case Con{H.Next{+t, _}, Nil{}} _ _: Ts.put.at(ss, Nu.Ticket(t), Relink(H.Seens.at(ss, Nu.Ticket(t)), n))
    case Con{H.Next{+t, +o}, Con{H.Next{+u, +p}, +rest}} Tuple{+lt, more} +d1:
      +qr = {Con{H.Next{u, p}, rest} : H.Nexts()}
      +m1 = {K.and.l(H.Names.miss(H.Nexts.names(qr), t), H.Names.differ(H.Nexts.names(qr)), d1) : Miss(qr, t)}
      (put.other(ss, End(rest, u), Relink(H.Seens.at(ss, Nu.Ticket(End(rest, u))), n), t, lt, end.ne(rest, u, t, Np.eq.sym(t, u, False{}, miss.ne(u, rest, p, t, m1)), miss.rest(u, rest, p, t, m1))),
        linked.of(qr, t, n, ss, more, K.and.r(H.Names.miss(H.Nexts.names(qr), t), H.Names.differ(H.Nexts.names(qr)), d1)))

def relink.at(+x: Ts.X(), +m: Nat, +v: Fl.Val, +n: Nat, +y: Ts.X(), +e: {x == Some{H.Seen{m, v}} : Ts.X()}, +h: {y == Relink(x, n) : Ts.X()}) -> {y == Some{H.Seen{n, v}} : Ts.X()}:
  %e : {y == Relink(_, n) : Ts.X()}
  h

# FACT: the new call is the last one
def seen.snoc(qs: H.Nexts(), +cs: List<&2, Cu.Cut>, +work: Works(), +k: U32, +o: Item(), +v: Fl.Val, +ss: H.Seens(), +tt: H.Seens(), l: Linked(qs, 1n+U32.to_nat(k), ss, tt), +lt: Gc.Le(1n+U32.to_nat(k), Nu.Room()), +g: {Pr.Table.get(~Pa.Offer, work, k) == o : Item()},
  +a: {H.Seens.at(tt, Nu.Ticket(k)) == Some{H.Seen{0n, v}} : Ts.X()}, +md: H.Next.made(o, cs, v), h: H.Nexts.seen(qs, cs, work, ss)) -> H.Nexts.seen(Snoc(qs, H.Next{k, o}), cs, work, tt):
  match qs l h:
    case Nil{} _ _: ((lt, g), ((v, (a, md)), Unit{}))
    case Con{H.Next{+t, +p}, Nil{}} +e Tuple{w, Tuple{Tuple{+u, Tuple{+b, +mu}}, _}}:
      (w, ((u, (relink.at(H.Seens.at(ss, Nu.Ticket(t)), 0n, u, 1n+U32.to_nat(k), H.Seens.at(tt, Nu.Ticket(t)), b, e), mu)), ((lt, g), ((v, (a, md)), Unit{}))))
    case Con{H.Next{+t, +p}, Con{H.Next{+t2, +p2}, +rest}} Tuple{+e, more} Tuple{w, Tuple{Tuple{+u, Tuple{+b, +mu}}, after}}:
      (w, ((u, (Equal.trans(Ts.X(), H.Seens.at(tt, Nu.Ticket(t)), H.Seens.at(ss, Nu.Ticket(t)), Some{H.Seen{1n+U32.to_nat(t2), u}}, e, b), mu)), seen.snoc(Con{H.Next{t2, p2}, rest}, cs, work, k, o, v, ss, tt, more, lt, g, a, md, after)))

def miss.snoc(qs: H.Nexts(), +k: U32, +o: Item(), +t: U32, +ne: {U32.is_eq(t, k) == False{} : Bool}, +m: Miss(qs, t)) -> Miss(Snoc(qs, H.Next{k, o}), t):
  match qs m:
    case Nil{} _: (%Equal.sym(Bool, U32.is_eq(k, t), False{}, Np.eq.sym(t, k, False{}, ne)) : {Bool.not(_) && True{} == True{} : Bool}; {==})
    case Con{H.Next{+u, +p}, +rest} +m1:
      K.and.i(Bool.not(U32.is_eq(u, t)), H.Names.miss(H.Nexts.names(Snoc(rest, H.Next{k, o})), t), K.and.l(Bool.not(U32.is_eq(u, t)), H.Names.miss(H.Nexts.names(rest), t), m1), miss.snoc(rest, k, o, t, ne, miss.rest(u, rest, p, t, m1)))

def differ.snoc(qs: H.Nexts(), +k: U32, +o: Item(), +m: Miss(qs, k), +d: Differ(qs)) -> Differ(Snoc(qs, H.Next{k, o})):
  match qs m d:
    case Nil{} _ _: {==}
    case Con{H.Next{+u, +p}, +rest} +m1 +d1:
      K.and.i(H.Names.miss(H.Nexts.names(Snoc(rest, H.Next{k, o})), u), H.Names.differ(H.Nexts.names(Snoc(rest, H.Next{k, o}))),
        miss.snoc(rest, k, o, u, Np.eq.sym(k, u, False{}, miss.ne(u, rest, p, k, m1)), K.and.l(H.Names.miss(H.Nexts.names(rest), u), H.Names.differ(H.Nexts.names(rest)), d1)),
        differ.snoc(rest, k, o, miss.rest(u, rest, p, k, m1), K.and.r(H.Names.miss(H.Nexts.names(rest), u), H.Names.differ(H.Nexts.names(rest)), d1)))

def last.snoc(qs: H.Nexts(), +k: U32, +o: Item(), +n: Nat) -> {H.Nexts.last(Snoc(qs, H.Next{k, o}), n) == 1n+U32.to_nat(k) : Nat}:
  match qs:
    case Nil{}: {==}
    case Con{H.Next{+t, _}, +rest}: last.snoc(rest, k, o, 1n+U32.to_nat(t))

# Another item for a call that waits
# ----------------------------------

def Next.give(b: Bool, +t: U32, +o: Item(), +x: Item()) -> H.Next:
  H.Next{t, Bool.pick(Item(), b, x, o)}

def Give(qs: H.Nexts(), +k: U32, +x: Item()) -> H.Nexts():
  match qs:
    case Nil{}: Nil{}
    case Con{H.Next{+t, +o}, rest}: Con{Next.give(U32.is_eq(k, t), t, o, x), Give(rest, k, x)}

def give.names(qs: H.Nexts(), +k: U32, +x: Item()) -> {H.Nexts.names(Give(qs, k, x)) == H.Nexts.names(qs) : List<&2, U32>}:
  match qs:
    case Nil{}: {==}
    case Con{H.Next{+t, _}, +rest}: Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{t, l}, H.Nexts.names(Give(rest, k, x)), H.Nexts.names(rest), give.names(rest, k, x))

def give.first(qs: H.Nexts(), +k: U32, +x: Item()) -> {H.Nexts.first(Give(qs, k, x)) == H.Nexts.first(qs) : Nat}:
  match qs:
    case Nil{}: {==}
    case Con{H.Next{_, _}, _}: {==}

def give.last(qs: H.Nexts(), +k: U32, +x: Item(), +n: Nat) -> {H.Nexts.last(Give(qs, k, x), n) == H.Nexts.last(qs, n) : Nat}:
  match qs:
    case Nil{}: {==}
    case Con{H.Next{+t, _}, +rest}: give.last(rest, k, x, 1n+U32.to_nat(t))

def give.have(qs: H.Nexts(), +k: U32, +x: Item(), +i: Nat) -> {H.Nexts.have(Give(qs, k, x), i) == H.Nexts.have(qs, i) : Bool}:
  match qs:
    case Nil{}: {==}
    case Con{H.Next{+t, _}, +rest}: Equal.cong(Bool, Bool, b => Nat.is_eq(Nu.Ticket(t), i) || b, H.Nexts.have(Give(rest, k, x), i), H.Nexts.have(rest, i), give.have(rest, k, x, i))

def One(+t: U32, +o: Item(), +n: Nat, +cs: List<&2, Cu.Cut>, +work: Works(), +ss: H.Seens()) -> Data:
  Gc.And(Gc.And(Gc.Le(1n+U32.to_nat(t), Nu.Room()), {Pr.Table.get(~Pa.Offer, work, t) == o : Item()}), Hp.Ex(Fl.Val, v => Gc.And({H.Seens.at(ss, Nu.Ticket(t)) == Some{H.Seen{n, v}} : Ts.X()}, H.Next.made(o, cs, v))))

def Seen.state(s: H.Seen) -> Nat:
  match s:
    case H.Seen{t, _}: t

def one.give(b: Bool, +t: U32, +o: Item(), +n: Nat, +cs: List<&2, Cu.Cut>, +work: Works(), +ss: H.Seens(), +k: U32, +x: Item(), +st: Nat, +v0: Fl.Val, +v: Fl.Val, +e: {U32.is_eq(k, t) == b : Bool}, +a: {H.Seens.at(ss, Nu.Ticket(k)) == Some{H.Seen{st, v0}} : Ts.X()}, +md: H.Next.made(x, cs, v), h: One(t, o, n, cs, work, ss)) ->
  One(t, Bool.pick(Item(), b, x, o), n, cs, Work(x, work, k), Ts.Put(ss, Nu.Ticket(k), Some{H.Seen{st, v}})):
  match b h:
    case True{} Tuple{Tuple{lt, _}, Tuple{+w, Tuple{+c, _}}}:
      +kt = {Ub.u32.eq(k, t, e) : {k == t : U32}}
      +sn = {K.some.inj(H.Seen, H.Seen{st, v0}, H.Seen{n, w}, Equal.trans(Ts.X(), Some{H.Seen{st, v0}}, H.Seens.at(ss, Nu.Ticket(k)), Some{H.Seen{n, w}}, Equal.sym(Ts.X(), H.Seens.at(ss, Nu.Ticket(k)), Some{H.Seen{st, v0}}, a), (%Equal.sym(U32, k, t, kt) : {H.Seens.at(ss, Nu.Ticket(_)) == Some{H.Seen{n, w}} : Ts.X()}; c))) : {H.Seen{st, v0} == H.Seen{n, w} : H.Seen}}
      ((lt, (%kt : {Pr.Table.get(~Pa.Offer, Work(x, work, k), _) == x : Item()}; work.own(x, work, k))),
        (v, ((%kt : {H.Seens.at(Ts.Put(ss, Nu.Ticket(k), Some{H.Seen{st, v}}), Nu.Ticket(_)) == Some{H.Seen{n, v}} : Ts.X()};
          %Equal.cong(H.Seen, Nat, y => Seen.state(y), H.Seen{st, v0}, H.Seen{n, w}, sn) : {H.Seens.at(Ts.Put(ss, Nu.Ticket(k), Some{H.Seen{st, v}}), Nu.Ticket(k)) == Some{H.Seen{_, v}} : Ts.X()};
          Ts.put.at(ss, Nu.Ticket(k), Some{H.Seen{st, v}})), md)))
    case False{} Tuple{Tuple{+lt, +g}, Tuple{+w, Tuple{+c, mw}}}:
      ((lt, Equal.trans(Item(), Pr.Table.get(~Pa.Offer, Work(x, work, k), t), Pr.Table.get(~Pa.Offer, work, t), o, work.other(x, work, k, t, e), g)),
        (w, (Equal.trans(Ts.X(), H.Seens.at(Ts.Put(ss, Nu.Ticket(k), Some{H.Seen{st, v}}), Nu.Ticket(t)), H.Seens.at(ss, Nu.Ticket(t)), Some{H.Seen{n, w}}, put.other(ss, k, Some{H.Seen{st, v}}, t, lt, e), c), mw)))

def one.next(+t: U32, +o: Item(), +rest: H.Nexts(), +cs: List<&2, Cu.Cut>, +work: Works(), +ss: H.Seens(), h: One(t, o, H.Nexts.first(rest), cs, work, ss), more: H.Nexts.seen(rest, cs, work, ss)) -> H.Nexts.seen(Con{H.Next{t, o}, rest}, cs, work, ss):
  match h:
    case Tuple{a, b}: (a, (b, more))

# FACT: a call that waits gets another item, and its slot another value
def seen.give(qs: H.Nexts(), +cs: List<&2, Cu.Cut>, +work: Works(), +ss: H.Seens(), +k: U32, +x: Item(), +st: Nat, +v0: Fl.Val, +v: Fl.Val, +a: {H.Seens.at(ss, Nu.Ticket(k)) == Some{H.Seen{st, v0}} : Ts.X()}, +md: H.Next.made(x, cs, v), h: H.Nexts.seen(qs, cs, work, ss)) ->
  H.Nexts.seen(Give(qs, k, x), cs, Work(x, work, k), Ts.Put(ss, Nu.Ticket(k), Some{H.Seen{st, v}})):
  match qs h:
    case Nil{} _: Unit{}
    case Con{H.Next{+t, +o}, +rest} Tuple{w, Tuple{y, more}}:
      +tt = Ts.Put(ss, Nu.Ticket(k), Some{H.Seen{st, v}})
      one.next(t, Bool.pick(Item(), U32.is_eq(k, t), x, o), Give(rest, k, x), cs, Work(x, work, k), tt, (%Equal.sym(Nat, H.Nexts.first(Give(rest, k, x)), H.Nexts.first(rest), give.first(rest, k, x)) : One(t, Bool.pick(Item(), U32.is_eq(k, t), x, o), _, cs, Work(x, work, k), tt);
        one.give(U32.is_eq(k, t), t, o, H.Nexts.first(rest), cs, work, ss, k, x, st, v0, v, {==}, a, md, (w, y))), seen.give(rest, cs, work, ss, k, x, st, v0, v, a, md, more))

# No other ticket has a slot
# --------------------------

# a slot that is not free, at an even place, is one that waits
def Sole(s: Ts.X(), +e: Bool, +w: Bool) -> Data:
  match s:
    case None{}: Unit
    case Some{_}: {Bool.not(e) || w == True{} : Bool}

def only.con(s: Ts.X(), +rest: H.Seens(), +qs: H.Nexts(), +i: Nat, +e: Bool, a: Sole(s, e, H.Nexts.have(qs, i)), b: H.Nexts.only(rest, qs, 1n+i, Bool.not(e))) -> H.Nexts.only(Con{s, rest}, qs, i, e):
  match s a:
    case None{} _: b
    case Some{_} a1: (a1, b)

def only.of(s: Ts.X(), +rest: H.Seens(), +qs: H.Nexts(), +i: Nat, +e: Bool, h: H.Nexts.only(Con{s, rest}, qs, i, e)) -> Gc.And(Sole(s, e, H.Nexts.have(qs, i)), H.Nexts.only(rest, qs, 1n+i, Bool.not(e))):
  match s h:
    case None{} b: (Unit{}, b)
    case Some{_} b: b

def Par(j: Nat, e: Bool) -> Bool:
  match j:
    case 0n: e
    case 1n+p: Par(p, Bool.not(e))

def not.not(e: Bool) -> {Bool.not(Bool.not(e)) == e : Bool}:
  match e:
    case True{}: {==}
    case False{}: {==}

def par.twice(n: Nat, +e: Bool) -> {Par(Nat.add(n, n), e) == e : Bool}:
  match n:
    case 0n: {==}
    case 1n+(+p):
      %Equal.sym(Nat, Nat.add(p, 1n+p), 1n+Nat.add(p, p), K.add.succ(p, p)) : {Par(_, Bool.not(e)) == e : Bool}
      %Equal.sym(Bool, Bool.not(Bool.not(e)), e, not.not(e)) : {Par(Nat.add(p, p), _) == e : Bool}
      par.twice(p, e)

# FACT: the slot of a ticket is at an even place
def par.tick(+k: U32) -> {Par(Nu.Ticket(k), True{}) == True{} : Bool}:
  %Equal.sym(Nat, Nu.Ticket(k), Nat.add(Nu.Low(k), Nu.Low(k)), Ts.twice.is(Nu.Low(k))) : {Par(_, True{}) == True{} : Bool}
  par.twice(Nu.Low(k), True{})

def only.put(ss: H.Seens(), j: Nat, +s: Ts.X(), +qs: H.Nexts(), +i: Nat, +e: Bool, +a: Sole(s, Par(j, e), H.Nexts.have(qs, Nat.add(j, i))), h: H.Nexts.only(ss, qs, i, e)) -> H.Nexts.only(Ts.Put(ss, j, s), qs, i, e):
  match ss j a h:
    case Nil{} 0n a1 _: only.con(s, Nil{}, qs, i, e, a1, Unit{})
    case Nil{} 1n+(+p) +a1 _: only.put(Nil{}, p, s, qs, 1n+i, Bool.not(e), (%Equal.sym(Nat, Nat.add(p, 1n+i), 1n+Nat.add(p, i), K.add.succ(p, i)) : Sole(s, Par(p, Bool.not(e)), H.Nexts.have(qs, _)); a1), Unit{})
    case Con{+x, +rest} 0n a1 h1: only.con(s, rest, qs, i, e, a1, K.p2.snd(Sole(x, e, H.Nexts.have(qs, i)), H.Nexts.only(rest, qs, 1n+i, Bool.not(e)), only.of(x, rest, qs, i, e, h1)))
    case Con{+x, +rest} 1n+(+p) +a1 +h1:
      +o = only.of(x, rest, qs, i, e, h1)
      only.con(x, Ts.Put(rest, p, s), qs, i, e, K.p2.fst(Sole(x, e, H.Nexts.have(qs, i)), H.Nexts.only(rest, qs, 1n+i, Bool.not(e)), o),
        only.put(rest, p, s, qs, 1n+i, Bool.not(e), (%Equal.sym(Nat, Nat.add(p, 1n+i), 1n+Nat.add(p, i), K.add.succ(p, i)) : Sole(s, Par(p, Bool.not(e)), H.Nexts.have(qs, _)); a1), K.p2.snd(Sole(x, e, H.Nexts.have(qs, i)), H.Nexts.only(rest, qs, 1n+i, Bool.not(e)), o)))

# FACT: what the list says of a slot
def only.at(ss: H.Seens(), j: Nat, +qs: H.Nexts(), +i: Nat, +e: Bool, h: H.Nexts.only(ss, qs, i, e)) -> Sole(H.Seens.at(ss, j), Par(j, e), H.Nexts.have(qs, Nat.add(j, i))):
  match ss j h:
    case Nil{} _ _: Unit{}
    case Con{+x, +rest} 0n h1: K.p2.fst(Sole(x, e, H.Nexts.have(qs, i)), H.Nexts.only(rest, qs, 1n+i, Bool.not(e)), only.of(x, rest, qs, i, e, h1))
    case Con{+x, +rest} 1n+(+p) h1:
      %K.add.succ(p, i) : Sole(H.Seens.at(rest, p), Par(p, Bool.not(e)), H.Nexts.have(qs, _))
      only.at(rest, p, qs, 1n+i, Bool.not(e), K.p2.snd(Sole(x, e, H.Nexts.have(qs, i)), H.Nexts.only(rest, qs, 1n+i, Bool.not(e)), only.of(x, rest, qs, i, e, h1)))

# Other queues
# ------------

def snoc.or(b: Bool, +c: Bool, d: Bool, h: {c == True{} : Bool} -> {d == True{} : Bool}, a: {b || c == True{} : Bool}) -> {b || d == True{} : Bool}:
  match b a:
    case True{} _: {==}
    case False{} e: h(e)

def snoc.have(qs: H.Nexts(), +q: H.Next, +i: Nat, h: {H.Nexts.have(qs, i) == True{} : Bool}) -> {H.Nexts.have(Snoc(qs, q), i) == True{} : Bool}:
  match qs h:
    case Nil{} e: K.ff({H.Nexts.have([q], i) == True{} : Bool}, e)
    case Con{H.Next{+t, +o}, +rest} e: snoc.or(Nat.is_eq(Nu.Ticket(t), i), H.Nexts.have(rest, i), H.Nexts.have(Snoc(rest, q), i), x => snoc.have(rest, q, i, x), e)

def snoc.last(qs: H.Nexts(), +k: U32, +o: Item()) -> {H.Nexts.have(Snoc(qs, H.Next{k, o}), Nu.Ticket(k)) == True{} : Bool}:
  match qs:
    case Nil{}: (%Equal.sym(Bool, Nat.is_eq(Nu.Ticket(k), Nu.Ticket(k)), True{}, K.eq.refl(Nu.Ticket(k))) : {_ || False{} == True{} : Bool}; {==})
    case Con{H.Next{+t, _}, +rest}:
      %Equal.sym(Bool, H.Nexts.have(Snoc(rest, H.Next{k, o}), Nu.Ticket(k)), True{}, snoc.last(rest, k, o)) : {Nat.is_eq(Nu.Ticket(t), Nu.Ticket(k)) || _ == True{} : Bool}
      K.or.t(Nat.is_eq(Nu.Ticket(t), Nu.Ticket(k)))

def sole.snoc(s: Ts.X(), +qs: H.Nexts(), +q: H.Next, +i: Nat, +e: Bool, h: Sole(s, e, H.Nexts.have(qs, i))) -> Sole(s, e, H.Nexts.have(Snoc(qs, q), i)):
  match s h:
    case None{} _: Unit{}
    case Some{_} h1: snoc.or(Bool.not(e), H.Nexts.have(qs, i), H.Nexts.have(Snoc(qs, q), i), x => snoc.have(qs, q, i, x), h1)

def only.snoc(ss: H.Seens(), +qs: H.Nexts(), +q: H.Next, +i: Nat, +e: Bool, h: H.Nexts.only(ss, qs, i, e)) -> H.Nexts.only(ss, Snoc(qs, q), i, e):
  match ss h:
    case Nil{} _: Unit{}
    case Con{+x, +rest} +h1:
      +o = only.of(x, rest, qs, i, e, h1)
      only.con(x, rest, Snoc(qs, q), i, e, sole.snoc(x, qs, q, i, e, K.p2.fst(Sole(x, e, H.Nexts.have(qs, i)), H.Nexts.only(rest, qs, 1n+i, Bool.not(e)), o)),
        only.snoc(rest, qs, q, 1n+i, Bool.not(e), K.p2.snd(Sole(x, e, H.Nexts.have(qs, i)), H.Nexts.only(rest, qs, 1n+i, Bool.not(e)), o)))

def only.give(ss: H.Seens(), +qs: H.Nexts(), +k: U32, +y: Item(), +i: Nat, +e: Bool, h: H.Nexts.only(ss, qs, i, e)) -> H.Nexts.only(ss, Give(qs, k, y), i, e):
  match ss h:
    case Nil{} _: Unit{}
    case Con{+x, +rest} +h1:
      +o = only.of(x, rest, qs, i, e, h1)
      only.con(x, rest, Give(qs, k, y), i, e, (%Equal.sym(Bool, H.Nexts.have(Give(qs, k, y), i), H.Nexts.have(qs, i), give.have(qs, k, y, i)) : Sole(x, e, _); K.p2.fst(Sole(x, e, H.Nexts.have(qs, i)), H.Nexts.only(rest, qs, 1n+i, Bool.not(e)), o)),
        only.give(rest, qs, k, y, 1n+i, Bool.not(e), K.p2.snd(Sole(x, e, H.Nexts.have(qs, i)), H.Nexts.only(rest, qs, 1n+i, Bool.not(e)), o)))

# A ticket is free, or it waits
# -----------------------------

# FACT: a ticket that is not free waits
def have.of(+ss: H.Seens(), +qs: H.Nexts(), +k: U32, +x: H.Seen, +e: {H.Seens.at(ss, Nu.Ticket(k)) == Some{x} : Ts.X()}, +h: H.Nexts.only(ss, qs, 0n, True{})) -> {H.Nexts.have(qs, Nu.Ticket(k)) == True{} : Bool}:
  %K.add.zero(Nu.Ticket(k)) : {H.Nexts.have(qs, _) == True{} : Bool}
  +g = {(%e : Sole(_, Par(Nu.Ticket(k), True{}), H.Nexts.have(qs, Nat.add(Nu.Ticket(k), 0n))); only.at(ss, Nu.Ticket(k), qs, 0n, True{}, h)) : {Bool.not(Par(Nu.Ticket(k), True{})) || H.Nexts.have(qs, Nat.add(Nu.Ticket(k), 0n)) == True{} : Bool}}
  (%par.tick(k) : {Bool.not(_) || H.Nexts.have(qs, Nat.add(Nu.Ticket(k), 0n)) == True{} : Bool}; g)

def miss.con(+t: U32, +o: Item(), +rest: H.Nexts(), +k: U32, +e: {U32.is_eq(k, t) == False{} : Bool}, +m: Miss(rest, k)) -> Miss(Con{H.Next{t, o}, rest}, k):
  K.and.i(Bool.not(U32.is_eq(t, k)), H.Names.miss(H.Nexts.names(rest), k), (%Equal.sym(Bool, U32.is_eq(t, k), False{}, Np.eq.sym(k, t, False{}, e)) : {Bool.not(_) == True{} : Bool}; {==}), m)

def miss.if(b: Bool, +t: U32, +o: Item(), +n: Nat, +rest: H.Nexts(), +ss: H.Seens(), +v: Fl.Val, +k: U32, +e: {U32.is_eq(k, t) == b : Bool}, +a: {H.Seens.at(ss, Nu.Ticket(k)) == None{} : Ts.X()}, +c: {H.Seens.at(ss, Nu.Ticket(t)) == Some{H.Seen{n, v}} : Ts.X()}, +m: Miss(rest, k)) -> Miss(Con{H.Next{t, o}, rest}, k):
  match b:
    case True{}: K.none.some(H.Seen, Miss(Con{H.Next{t, o}, rest}, k), H.Seen{n, v}, Equal.trans(Ts.X(), None{}, H.Seens.at(ss, Nu.Ticket(k)), Some{H.Seen{n, v}}, Equal.sym(Ts.X(), H.Seens.at(ss, Nu.Ticket(k)), None{}, a), (%Equal.sym(U32, k, t, Ub.u32.eq(k, t, e)) : {H.Seens.at(ss, Nu.Ticket(_)) == Some{H.Seen{n, v}} : Ts.X()}; c)))
    case False{}: miss.con(t, o, rest, k, e, m)

# FACT: a ticket whose slot is free does not wait
def miss.free(qs: H.Nexts(), +cs: List<&2, Cu.Cut>, +work: Works(), +ss: H.Seens(), +k: U32, +a: {H.Seens.at(ss, Nu.Ticket(k)) == None{} : Ts.X()}, h: H.Nexts.seen(qs, cs, work, ss)) -> Miss(qs, k):
  match qs h:
    case Nil{} _: {==}
    case Con{H.Next{+t, +o}, +rest} Tuple{_, Tuple{Tuple{+v, Tuple{+c, _}}, more}}: miss.if(U32.is_eq(k, t), t, o, H.Nexts.first(rest), rest, ss, v, k, {==}, a, c, miss.free(rest, cs, work, ss, k, a, more))
