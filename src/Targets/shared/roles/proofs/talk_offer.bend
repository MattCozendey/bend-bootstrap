# roles: a new offer in the talk and in the slots
# ===============================================
#
# The slot of the next ticket gets the state of an open offer, and the talk gets the offer under the same ticket. The offers before it stay,
# as their tickets are smaller.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../main.bend as Ma
import ./slots_table.bend as T
import ./offer_levels.bend as Lv
import ./said_put.bend as Sp
import ./talk_held.bend as Th
import ./talk_slots.bend as Tl

# Tables
# ------

def unless.get(~A: Data, b: Bool, +j: U32, +x: A, +rest: Ro.Table(A), +more: Ro.Table(A), +k: U32, +u: U32, +e: {U32.is_eq(j, k) == b : Bool}, +ne: {U32.is_eq(k, u) == False{} : Bool}, +h: {Ro.Table.get(~A, more, u) == Ro.Table.get(~A, rest, u) : Maybe<&2, A>}) ->
  {Ro.Table.get(~A, Ro.Row.unless(A, b, Ro.Row{j, x}, more), u) == Ro.Table.get(~A, Con{Ro.Row{j, x}, rest}, u) : Maybe<&2, A>}:
  match b:
    case True{}:
      %Equal.sym(Bool, U32.is_eq(j, u), False{}, (%Equal.sym(U32, j, k, No.eq.of(j, k, e)) : {U32.is_eq(_, u) == False{} : Bool}; ne)) : {Ro.Table.get(~A, more, u) == Bool.pick(Maybe<&2, A>, _, Some{x}, Ro.Table.get(~A, rest, u)) : Maybe<&2, A>}
      h
    case False{}:
      %h : {Bool.pick(Maybe<&2, A>, U32.is_eq(j, u), Some{x}, Ro.Table.get(~A, more, u)) == Bool.pick(Maybe<&2, A>, U32.is_eq(j, u), Some{x}, _) : Maybe<&2, A>}
      {==}

# FACT: a row less leaves the others
def del.get(~A: Data, t: Ro.Table(A), +k: U32, +u: U32, +ne: {U32.is_eq(k, u) == False{} : Bool}) -> {Ro.Table.get(~A, Ro.Table.del(~A, t, k), u) == Ro.Table.get(~A, t, u) : Maybe<&2, A>}:
  match t:
    case Nil{}:
      {==}
    case Con{Ro.Row{+j, +x}, +rest}:
      unless.get(~A, U32.is_eq(j, k), j, x, rest, Ro.Table.del(~A, rest, k), k, u, {==}, ne, del.get(~A, rest, k, u, ne))

def put.get(~A: Data, +t: Ro.Table(A), +k: U32, +x: A, +u: U32, +ne: {U32.is_eq(k, u) == False{} : Bool}) -> {Ro.Table.get(~A, Ro.Table.put(~A, t, k, x), u) == Ro.Table.get(~A, t, u) : Maybe<&2, A>}:
  %Equal.sym(Bool, U32.is_eq(k, u), False{}, ne) : {Bool.pick(Maybe<&2, A>, _, Some{x}, Ro.Table.get(~A, Ro.Table.del(~A, t, k), u)) == Ro.Table.get(~A, t, u) : Maybe<&2, A>}
  del.get(~A, t, k, u, ne)

def put.at(~A: Data, +t: Ro.Table(A), +k: U32, +x: A) -> {Ro.Table.get(~A, Ro.Table.put(~A, t, k, x), k) == Some{x} : Maybe<&2, A>}:
  %Equal.sym(Bool, U32.is_eq(k, k), True{}, No.eq.same(k)) : {Bool.pick(Maybe<&2, A>, _, Some{x}, Ro.Table.get(~A, Ro.Table.del(~A, t, k), k)) == Some{x} : Maybe<&2, A>}
  {==}

# Tickets
# -------

def ticket.back(+t: Nat, +few: Gc.Le(t, 64n)) -> {U32.to_nat(U32.from_nat(t)) == t : Nat}:
  Lv.nat.back(t, Sp.fits.few(t, 64n, few, ({==}, {==})))

def ticket.ne(+t: Nat, +j: Nat, +few: Gc.Le(t, 64n), +lt: Gc.Le(1n+j, t)) -> {U32.is_eq(U32.from_nat(t), U32.from_nat(j)) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(U32.from_nat(t), U32.from_nat(j)), Nat.is_eq(U32.to_nat(U32.from_nat(t)), U32.to_nat(U32.from_nat(j))), Na.eq.to(U32.from_nat(t), U32.from_nat(j))) : {_ == False{} : Bool}
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(t)), t, ticket.back(t, few)) : {Nat.is_eq(_, U32.to_nat(U32.from_nat(j))) == False{} : Bool}
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(j)), j, ticket.back(j, K.le.trans(j, t, 64n, K.le.trans(j, 1n+j, t, L.le.up(1n, j), lt), few))) : {Nat.is_eq(t, _) == False{} : Bool}
  Me.ne.gt(t, j, lt)

def slot.ne(+t: Nat, +j: Nat, +lt: Gc.Le(1n+j, t)) -> {Nat.is_eq(Nat.mul(2n, t), Nat.mul(2n, j)) == False{} : Bool}:
  Me.ne.gt(Nat.mul(2n, t), Nat.mul(2n, j), L.lin([t, j], L.P{L.C{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}, [L.F{L.P{L.C{1n}, L.V{1n}}, L.V{0n}}, L.F{L.P{L.C{1n}, L.V{1n}}, L.V{0n}}], (lt, (lt, Unit{})), {==}))

def slot.other(+ss: Th.Seens(), +t: Nat, +j: Nat, +s: Tl.X(), +lt: Gc.Le(1n+j, t)) -> {Th.Seens.at(Tl.Put(ss, Nat.mul(2n, t), s), Nat.mul(2n, j)) == Th.Seens.at(ss, Nat.mul(2n, j)) : Tl.X()}:
  %slot.ne(t, j, lt) : {Th.Seens.at(Tl.Put(ss, Nat.mul(2n, t), s), Nat.mul(2n, j)) == Tl.Pick(_, s, Th.Seens.at(ss, Nat.mul(2n, j))) : Tl.X()}
  Tl.at.set(ss, Nat.mul(2n, t), s, Nat.mul(2n, j))

# The offers
# ----------

# the offers before stay
def mines.put(ms: List<&2, Th.Mine>, +open: Ro.Table(Ro.Open), +ss: Th.Seens(), +t: Nat, +x: Ro.Open, +s: Tl.X(), +few: Gc.Le(t, 64n), +le: Gc.Le(1n+List.length(&2, Th.Mine, ms), t), h: Th.Mines.seen(ms, open, ss)) ->
  Th.Mines.seen(ms, Ro.Table.put(~Ro.Open, open, U32.from_nat(t), x), Tl.Put(ss, Nat.mul(2n, t), s)):
  match ms h:
    case Nil{} _:
      Unit{}
    case Con{Th.Mine{+o, +n}, +rest} Tuple{a, Tuple{b, more}}:
      +j = {1n+List.length(&2, Th.Mine, rest) : Nat}
      (Equal.trans(Tl.X(), Th.Seens.at(Tl.Put(ss, Nat.mul(2n, t), s), Nat.mul(2n, j)), Th.Seens.at(ss, Nat.mul(2n, j)), Some{Th.Now.seen(n)}, slot.other(ss, t, j, s, le), a),
        (Equal.trans(Maybe<&2, Ro.Open>, Ro.Table.get(~Ro.Open, Ro.Table.put(~Ro.Open, open, U32.from_nat(t), x), U32.from_nat(j)), Ro.Table.get(~Ro.Open, open, U32.from_nat(j)), Th.Now.offer(n, o), put.get(~Ro.Open, open, U32.from_nat(t), x, U32.from_nat(j), ticket.ne(t, j, few, le)), b),
          mines.put(rest, open, ss, t, x, s, few, K.le.trans(j, 1n+j, t, L.le.up(1n, j), le), more)))

def below.unless(b: Bool, +j: U32, +x: Ro.Open, +rest: Ro.Table(Ro.Open), +n: Nat, a: Gc.And(Gc.Le(1n, U32.to_nat(j)), Gc.Le(U32.to_nat(j), n)), more: Th.Opens.below(rest, 1n+n)) -> Th.Opens.below(Ro.Row.unless(Ro.Open, b, Ro.Row{j, x}, rest), 1n+n):
  match b a:
    case True{} _:
      more
    case False{} Tuple{one, +le}:
      ((one, K.le.trans(U32.to_nat(j), n, 1n+n, le, L.le.up(1n, n))), more)

def below.del(open: Ro.Table(Ro.Open), +k: U32, +n: Nat, h: Th.Opens.below(open, n)) -> Th.Opens.below(Ro.Table.del(~Ro.Open, open, k), 1n+n):
  match open h:
    case Nil{} _:
      Unit{}
    case Con{Ro.Row{+j, +x}, +rest} Tuple{a, more}:
      below.unless(U32.is_eq(j, k), j, x, Ro.Table.del(~Ro.Open, rest, k), n, a, below.del(rest, k, n, more))

def below.put(+open: Ro.Table(Ro.Open), +n: Nat, +x: Ro.Open, +few: Gc.Le(1n+n, 64n), h: Th.Opens.below(open, n)) -> Th.Opens.below(Ro.Table.put(~Ro.Open, open, U32.from_nat(1n+n), x), 1n+n):
  (((%Equal.sym(Nat, U32.to_nat(U32.from_nat(1n+n)), 1n+n, ticket.back(1n+n, few)) : Gc.Le(1n, _); K.le.of_zero(n)), (%Equal.sym(Nat, U32.to_nat(U32.from_nat(1n+n)), 1n+n, ticket.back(1n+n, few)) : Gc.Le(_, 1n+n); K.le.refl(n))), below.del(open, U32.from_nat(1n+n), n, h))

# what the slot of an offer has at first
def Fresh() -> Tl.X():
  Some{Th.Seen{0n, Fl.Val.nil{}}}

# FACT: main has one offer more, with the next ticket. The memory n has the ticket after it
def has.offer(+got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +sent2: Ro.Blocks(), +lent2: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Ro.Table(Pa.Offer), +rest: List<&2, List<&2, Word(8n)>>, +asked: List<&2, List<&2, Word(8n)>>,
  +ms: List<&2, Th.Mine>, +ss: Th.Seens(), +m: T.Mem(), +n: T.Mem(), +o: Pa.Offer, +few: Gc.Le(1n+List.length(&2, Th.Mine, ms), Ma.Open.most()), +e: {Nt.Mem.get(n, Ma.Ticket.at()) == Nt.Wd.num{2n+List.length(&2, Th.Mine, ms)} : Nt.Wd}, h: Th.Main.has(Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, ms, ss, m)) ->
  Th.Main.has(Ro.Talk{got, sent2, lent2, wait, Ro.Table.put(~Ro.Open, open, U32.from_nat(1n+List.length(&2, Th.Mine, ms)), Ro.Open{None{}, o}), work, rest, asked}, Con{Th.Mine{o, Th.Now.open{}}, ms}, Tl.Put(ss, Nat.mul(2n, 1n+List.length(&2, Th.Mine, ms)), Fresh()), n):
  (g, ((w, _), (_, (+seen, below)))) = h
  +t = {1n+List.length(&2, Th.Mine, ms) : Nat}
  +x = {Ro.Open{None{}, o} : Ro.Open}
  (Tl.got.ticket(got, Nil{}, ss, t, Fresh(), g), ((w, few), (e, ((Tl.put.at(ss, Nat.mul(2n, t), Fresh()), (put.at(~Ro.Open, open, U32.from_nat(t), x), mines.put(ms, open, ss, t, x, Fresh(), few, K.le.refl(t), seen))), below.put(open, List.length(&2, Th.Mine, ms), x, few, below)))))
