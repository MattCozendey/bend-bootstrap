# roles: what a helper knows of its calls stays while cells come and go
# =====================================================================
#
# A command on cells changes the cells of the talk, the slots of the cells and the low words of a reader. So Worker.has holds after it, too.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Pr
import ../cut.bend as Cu
import ../worker.bend as Wk
import ./slots_table.bend as T
import ./slots_number.bend as Nu
import ./talk_held.bend as H
import ./talk_slots.bend as Ts
import ./commands_held.bend as Hd

def Works() -> Data:
  Pr.Table(Pa.Offer)

# The slots of the tickets
# ------------------------

def evens.one(b: Bool, +p: Nat, +ss: H.Seens(), +tt: H.Seens(), +t: Nat, +e: {Nat.is_eq(t, p) == b : Bool}, h: {H.Seens.at(tt, Nat.mul(2n, p)) == H.Seens.at(ss, Nat.mul(2n, p)) : Ts.X()}, f: {Nat.is_eq(t, p) == False{} : Bool} -> {H.Seens.at(tt, Nat.mul(2n, t)) == H.Seens.at(ss, Nat.mul(2n, t)) : Ts.X()}) ->
  {H.Seens.at(tt, Nat.mul(2n, t)) == H.Seens.at(ss, Nat.mul(2n, t)) : Ts.X()}:
  match b:
    case False{}: f(e)
    case True{}:
      %Equal.sym(Nat, t, p, K.eq.nat(t, p, e)) : {H.Seens.at(tt, Nat.mul(2n, _)) == H.Seens.at(ss, Nat.mul(2n, _)) : Ts.X()}
      h

def evens.at(n: Nat, +ss: H.Seens(), +tt: H.Seens(), +t: Nat, +lt: Gc.Le(1n+t, n), h: Hd.Evens(n, ss, tt)) -> {H.Seens.at(tt, Nat.mul(2n, t)) == H.Seens.at(ss, Nat.mul(2n, t)) : Ts.X()}:
  match n lt h:
    case 0n lt _: K.ff({H.Seens.at(tt, Nat.mul(2n, t)) == H.Seens.at(ss, Nat.mul(2n, t)) : Ts.X()}, lt)
    case 1n+(+p) +lt Tuple{h, g}: evens.one(Nat.is_eq(t, p), p, ss, tt, t, {==}, h, ne => evens.at(p, ss, tt, t, K.lt.le(t, p, K.lt.before(t, p, K.le.lt(t, 1n+p, lt), ne)), g))

def tick.at(+t: U32, +ss: H.Seens(), +tt: H.Seens(), +k: Nat, +ek: {k == Nu.Room() : Nat}, +lt: Gc.Le(1n+U32.to_nat(t), Nu.Room()), +h: Hd.Evens(k, ss, tt)) -> {H.Seens.at(tt, Nu.Ticket(t)) == H.Seens.at(ss, Nu.Ticket(t)) : Ts.X()}:
  +e = {Ts.low.is(Nat.is_lt(U32.to_nat(t), Nu.Room()), U32.to_nat(t), {==}, lt) : {Nu.Low(t) == U32.to_nat(t) : Nat}}
  %Equal.sym(Nat, Nu.Low(t), U32.to_nat(t), e) : {H.Seens.at(tt, Nat.mul(2n, _)) == H.Seens.at(ss, Nat.mul(2n, _)) : Ts.X()}
  evens.at(k, ss, tt, U32.to_nat(t), (%Equal.sym(Nat, k, Nu.Room(), ek) : Gc.Le(1n+U32.to_nat(t), _); lt), h)

def nexts.seen(qs: H.Nexts(), +cs: List<&2, Cu.Cut>, +work: Works(), +ss: H.Seens(), +tt: H.Seens(), +k: Nat, +ek: {k == Nu.Room() : Nat}, +ev: Hd.Evens(k, ss, tt), h: H.Nexts.seen(qs, cs, work, ss)) -> H.Nexts.seen(qs, cs, work, tt):
  match qs h:
    case Nil{} _: Unit{}
    case Con{H.Next{+t, +o}, +rest} Tuple{Tuple{+lt, w}, Tuple{Tuple{+v, Tuple{+e, md}}, g}}:
      ((lt, w), ((v, (Equal.trans(Ts.X(), H.Seens.at(tt, Nu.Ticket(t)), H.Seens.at(ss, Nu.Ticket(t)), Some{H.Seen{H.Nexts.first(rest), v}}, tick.at(t, ss, tt, k, ek, lt, ev), e), md)), nexts.seen(rest, cs, work, ss, tt, k, ek, ev, g)))

# The slots that no call has
# --------------------------

# whether a slot is there, it is one of a cell or one of a call
def Fits(s: Ts.X(), +qs: H.Nexts(), +i: Nat, +even: Bool) -> Data:
  match s:
    case None{}: Unit
    case Some{_}: {Bool.not(even) || H.Nexts.have(qs, i) == True{} : Bool}

def Par(j: Nat, even: Bool) -> Bool:
  match j:
    case 0n: even
    case 1n+p: Par(p, Bool.not(even))

def fits.fst(s: Ts.X(), +rest: H.Seens(), +qs: H.Nexts(), +i: Nat, +even: Bool, h: H.Nexts.only(Con{s, rest}, qs, i, even)) -> Gc.And(Fits(s, qs, i, even), H.Nexts.only(rest, qs, 1n+i, Bool.not(even))):
  match s h:
    case None{} h: (Unit{}, h)
    case Some{_} h: h

def fits.con(s: Ts.X(), +rest: H.Seens(), +qs: H.Nexts(), +i: Nat, +even: Bool, a: Fits(s, qs, i, even), b: H.Nexts.only(rest, qs, 1n+i, Bool.not(even))) -> H.Nexts.only(Con{s, rest}, qs, i, even):
  match s a:
    case None{} _: b
    case Some{_} a: (a, b)

def only.at(ss: H.Seens(), j: Nat, +qs: H.Nexts(), +i: Nat, +even: Bool, h: H.Nexts.only(ss, qs, i, even)) -> Fits(H.Seens.at(ss, j), qs, Nat.add(j, i), Par(j, even)):
  match ss j h:
    case Nil{} _ _: Unit{}
    case Con{+s, +rest} 0n h: L.fst(Fits(s, qs, i, even), H.Nexts.only(rest, qs, 1n+i, Bool.not(even)), fits.fst(s, rest, qs, i, even, h))
    case Con{+s, +rest} 1n+(+p) h:
      %K.add.succ(p, i) : Fits(H.Seens.at(rest, p), qs, _, Par(p, Bool.not(even)))
      only.at(rest, p, qs, 1n+i, Bool.not(even), L.snd(Fits(s, qs, i, even), H.Nexts.only(rest, qs, 1n+i, Bool.not(even)), fits.fst(s, rest, qs, i, even, h)))

def Drop(n: Nat, ss: H.Seens()) -> H.Seens():
  match n ss:
    case 0n ss: ss
    case 1n+_ Nil{}: Nil{}
    case 1n+p Con{_, rest}: Drop(p, rest)

def drop.at(i: Nat, ss: H.Seens(), +s: Ts.X(), +rest: H.Seens(), +e: {Drop(i, ss) == Con{s, rest} : H.Seens()}) -> Gc.And({H.Seens.at(ss, i) == s : Ts.X()}, Gc.And({Drop(1n+i, ss) == rest : H.Seens()}, Gc.Le(1n+i, Ts.Len(ss)))):
  match i ss e:
    case 0n Nil{} e: K.none.some(Ts.X(), Gc.And({H.Seens.at(Nil{}, 0n) == s : Ts.X()}, Gc.And({Drop(1n, Nil{}) == rest : H.Seens()}, Gc.Le(1n, 0n))), s, Equal.cong(H.Seens(), Maybe<&2, Ts.X()>, l => List.get(&2, Ts.X(), l, 0n), Nil{}, Con{s, rest}, e))
    case 0n Con{+s1, +rest1} +e:
      (Equal.cong(H.Seens(), Ts.X(), l => H.Seens.at(l, 0n), Con{s1, rest1}, Con{s, rest}, e), (Equal.cong(H.Seens(), H.Seens(), l => Drop(1n, l), Con{s1, rest1}, Con{s, rest}, e), K.le.of_zero(Ts.Len(rest1))))
    case 1n+(+p) Nil{} e: K.none.some(Ts.X(), Gc.And({H.Seens.at(Nil{}, 1n+p) == s : Ts.X()}, Gc.And({Drop(2n+p, Nil{}) == rest : H.Seens()}, Gc.Le(2n+p, 0n))), s, Equal.cong(H.Seens(), Maybe<&2, Ts.X()>, l => List.get(&2, Ts.X(), l, 0n), Nil{}, Con{s, rest}, e))
    case 1n+(+p) Con{_, +rest1} e: drop.at(p, rest1, s, rest, e)

# t: i is 2t when it is even, and else 1 more
def Half(even: Bool, +i: Nat, +t: Nat) -> Data:
  match even:
    case True{}: {i == Nat.mul(2n, t) : Nat}
    case False{}: {i == 1n+Nat.mul(2n, t) : Nat}

def Half.next(even: Bool, t: Nat) -> Nat:
  match even:
    case True{}: t
    case False{}: 1n+t

def twice.succ(+t: Nat) -> {Nat.mul(2n, 1n+t) == 2n+Nat.mul(2n, t) : Nat}:
  L.ring([t], L.P{L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{1n}, L.V{0n}}, L.C{0n}}}, L.P{L.C{2n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}, {==}, {==})

def half.next(even: Bool, +i: Nat, +t: Nat, h: Half(even, i, t)) -> Half(Bool.not(even), 1n+i, Half.next(even, t)):
  match even h:
    case True{} e: Equal.cong(Nat, Nat, n => 1n+n, i, Nat.mul(2n, t), e)
    case False{} e: Equal.trans(Nat, 1n+i, 2n+Nat.mul(2n, t), Nat.mul(2n, 1n+t), Equal.cong(Nat, Nat, n => 1n+n, i, 1n+Nat.mul(2n, t), e), Equal.sym(Nat, Nat.mul(2n, 1n+t), 2n+Nat.mul(2n, t), twice.succ(t)))

def par.even(t: Nat) -> {Par(Nat.mul(2n, t), True{}) == True{} : Bool}:
  match t:
    case 0n: {==}
    case 1n+(+p):
      %Equal.sym(Nat, Nat.mul(2n, 1n+p), 2n+Nat.mul(2n, p), twice.succ(p)) : {Par(_, True{}) == True{} : Bool}
      par.even(p)

def free.odd(s: Ts.X(), +qs: H.Nexts(), +i: Nat) -> Fits(s, qs, i, False{}):
  match s:
    case None{}: Unit{}
    case Some{_}: {==}

def half.if(b: Bool, +t: Nat, +k: Nat, +e: {Nat.is_lt(t, k) == b : Bool}, +h: Gc.Le(1n+Nat.mul(2n, t), Nat.mul(2n, k))) -> Gc.Le(1n+t, k):
  match b:
    case True{}: K.lt.le(t, k, e)
    case False{}:
      +le = {K.lt.not(t, k, e) : Gc.Le(k, t)}
      K.ff(Gc.Le(1n+t, k), L.lin([t, k], L.C{1n}, L.C{0n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}, L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}}, L.F{L.V{1n}, L.V{0n}}, L.F{L.V{1n}, L.V{0n}}], (h, (le, (le, Unit{}))), {==}))

def half.lt(+t: Nat, +k: Nat, +h: Gc.Le(1n+Nat.mul(2n, t), Nat.mul(2n, k))) -> Gc.Le(1n+t, k):
  half.if(Nat.is_lt(t, k), t, k, {==}, h)

# one slot of the new ones
def fits.one(even: Bool, +s: Ts.X(), +qs: H.Nexts(), +i: Nat, +t: Nat, +ss: H.Seens(), +tt: H.Seens(), +k: Nat, +ha: Half(even, i, t), +es: {H.Seens.at(tt, i) == s : Ts.X()}, +ev: Hd.Evens(k, ss, tt), +lt: Gc.Le(1n+i, Nat.mul(2n, k)), +o: H.Nexts.only(ss, qs, 0n, True{})) -> Fits(s, qs, i, even):
  match even ha:
    case False{} _: free.odd(s, qs, i)
    case True{} +e:
      +l1 = {half.lt(t, k, (%e : Gc.Le(1n+_, Nat.mul(2n, k)); lt)) : Gc.Le(1n+t, k)}
      +e1 = {Equal.trans(Ts.X(), H.Seens.at(ss, Nat.mul(2n, t)), H.Seens.at(tt, Nat.mul(2n, t)), s, Equal.sym(Ts.X(), H.Seens.at(tt, Nat.mul(2n, t)), H.Seens.at(ss, Nat.mul(2n, t)), evens.at(k, ss, tt, t, l1, ev)), (%e : {H.Seens.at(tt, _) == s : Ts.X()}; es)) : {H.Seens.at(ss, Nat.mul(2n, t)) == s : Ts.X()}}
      %e1 : Fits(_, qs, i, True{})
      %Equal.sym(Nat, i, Nat.mul(2n, t), e) : Fits(H.Seens.at(ss, Nat.mul(2n, t)), qs, _, True{})
      %par.even(t) : Fits(H.Seens.at(ss, Nat.mul(2n, t)), qs, Nat.mul(2n, t), _)
      %K.add.zero(Nat.mul(2n, t)) : Fits(H.Seens.at(ss, Nat.mul(2n, t)), qs, _, Par(Nat.mul(2n, t), True{}))
      only.at(ss, Nat.mul(2n, t), qs, 0n, True{}, o)

def only.step(+s: Ts.X(), +rest: H.Seens(), +i: Nat, +t: Nat, +even: Bool, +qs: H.Nexts(), +ss: H.Seens(), +tt: H.Seens(), +k: Nat, +ha: Half(even, i, t), +ev: Hd.Evens(k, ss, tt), +few: Gc.Le(Ts.Len(tt), Nat.mul(2n, k)), +o: H.Nexts.only(ss, qs, 0n, True{}),
  d: Gc.And({H.Seens.at(tt, i) == s : Ts.X()}, Gc.And({Drop(1n+i, tt) == rest : H.Seens()}, Gc.Le(1n+i, Ts.Len(tt)))), more: @+e1: {Drop(1n+i, tt) == rest : H.Seens()} -> H.Nexts.only(rest, qs, 1n+i, Bool.not(even))) -> H.Nexts.only(Con{s, rest}, qs, i, even):
  match d:
    case Tuple{+es, Tuple{+e1, +lt}}: fits.con(s, rest, qs, i, even, fits.one(even, s, qs, i, t, ss, tt, k, ha, es, ev, K.le.trans(1n+i, Ts.Len(tt), Nat.mul(2n, k), lt, few), o), more(e1))

def only.go(us: H.Seens(), +i: Nat, +t: Nat, +even: Bool, +qs: H.Nexts(), +ss: H.Seens(), +tt: H.Seens(), +k: Nat, +ha: Half(even, i, t), +ed: {Drop(i, tt) == us : H.Seens()}, +ev: Hd.Evens(k, ss, tt), +few: Gc.Le(Ts.Len(tt), Nat.mul(2n, k)), +o: H.Nexts.only(ss, qs, 0n, True{})) -> H.Nexts.only(us, qs, i, even):
  match us ed:
    case Nil{} _: Unit{}
    case Con{+s, +rest} +ed: only.step(s, rest, i, t, even, qs, ss, tt, k, ha, ev, few, o, drop.at(i, tt, s, rest, ed), +e1 => only.go(rest, 1n+i, Half.next(even, t), Bool.not(even), qs, ss, tt, k, half.next(even, i, t, ha), e1, ev, few, o))

# FACT: when the slots of the tickets stay, no call that nobody knows comes
def only(+qs: H.Nexts(), +ss: H.Seens(), +tt: H.Seens(), +k: Nat, +ev: Hd.Evens(k, ss, tt), +few: Gc.Le(Ts.Len(tt), Nat.mul(2n, k)), +o: H.Nexts.only(ss, qs, 0n, True{})) -> H.Nexts.only(tt, qs, 0n, True{}):
  only.go(tt, 0n, 0n, True{}, qs, ss, tt, k, {==}, {==}, ev, few, o)

# The low words
# -------------

def low.same(+a: Nat, +m: T.Mem(), +n: T.Mem(), +i: Nat, +la: Gc.Le(40n, a), +lt: Gc.Le(1n+i, 40n), +ne: {Hd.Is.its(i) == False{} : Bool}, +h: Hd.Lows(a, m, n)) -> {Nt.Mem.get(n, i) == Nt.Mem.get(m, i) : Nt.Wd}:
  Hd.lows.at(a, m, n, i, K.le.trans(1n+i, 40n, a, lt, la), ne, h)

def busy.keep(run: List<&2, H.Call>, +a: Nat, +m: T.Mem(), +n: T.Mem(), +la: Gc.Le(40n, a), +l: Hd.Lows(a, m, n), h: H.Busy.has(run, m)) -> H.Busy.has(run, n):
  match run h:
    case Nil{} e: Equal.trans(Nt.Wd, Nt.Mem.get(n, 33n), Nt.Mem.get(m, 33n), Nt.Wd.num{0n}, low.same(a, m, n, 33n, la, {==}, {==}, l), e)
    case Con{H.Call{U32{+w}, _}, Nil{}} Tuple{e, f}: (Equal.trans(Nt.Wd, Nt.Mem.get(n, 33n), Nt.Mem.get(m, 33n), Nt.Wd.num{1n}, low.same(a, m, n, 33n, la, {==}, {==}, l), e), Equal.trans(Nt.Wd, Nt.Mem.get(n, 32n), Nt.Mem.get(m, 32n), Nt.Wd.u32{w}, low.same(a, m, n, 32n, la, {==}, {==}, l), f))
    case Con{H.Call{U32{_}, _}, Con{_, _}} e: e

def last.keep(qs: H.Nexts(), +a: Nat, +m: T.Mem(), +n: T.Mem(), +la: Gc.Le(40n, a), +l: Hd.Lows(a, m, n), h: H.Last.has(qs, m)) -> H.Last.has(qs, n):
  match qs h:
    case Nil{} _: Unit{}
    case Con{+q, +rest} e: Equal.trans(Nt.Wd, Nt.Mem.get(n, 37n), Nt.Mem.get(m, 37n), Nt.Wd.num{H.Nexts.last(Con{q, rest}, 0n)}, low.same(a, m, n, 37n, la, {==}, {==}, l), e)

# the talk with other cells
def Cells(t: Pr.Talk, got: Pr.Blocks()) -> Pr.Talk:
  match t:
    case Pr.Talk{_, sent, lent, wait, open, work, rest, asked}: Pr.Talk{got, sent, lent, wait, open, work, rest, asked}

# FACT
def known.cells(t: Pr.Talk, +got: Pr.Blocks(), +cs: List<&2, Cu.Cut>, +run: List<&2, H.Call>, +qs: H.Nexts(), +ss: H.Seens(), +tt: H.Seens(), +m: T.Mem(), +n: T.Mem(), +a: Nat, +la: Gc.Le(40n, a), +l: Hd.Lows(a, m, n), +k: Nat, +ek: {k == Nu.Room() : Nat}, +ev: Hd.Evens(k, ss, tt), +few: Gc.Le(Ts.Len(tt), Nat.mul(2n, k)),
  seen: H.Got.seen(got, cs, tt), h: H.Worker.has(t, cs, run, Nil{}, qs, ss, m)) -> H.Worker.has(Cells(t, got), cs, run, Nil{}, qs, tt, n):
  match t h:
    case Pr.Talk{_, _, _, _, +open, +work, _, _} Tuple{_, Tuple{names, Tuple{Tuple{busy, Tuple{first, last}}, Tuple{calls, Tuple{nexts, +o}}}}}:
      (seen, (names, ((busy.keep(run, a, m, n, la, l, busy), (Equal.trans(Nt.Wd, Nt.Mem.get(n, 36n), Nt.Mem.get(m, 36n), Nt.Wd.num{H.Nexts.first(qs)}, low.same(a, m, n, 36n, la, {==}, {==}, l), first), last.keep(qs, a, m, n, la, l, last))),
        (calls, (nexts.seen(qs, cs, work, ss, tt, k, ek, ev, nexts), only(qs, ss, tt, k, ev, few, o))))))
