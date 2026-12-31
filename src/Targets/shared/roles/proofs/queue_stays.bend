# roles: the words that a call which comes or goes leaves as they were
# ====================================================================
#
# Q.Stays: the words of a reader, Made.at, and any words past the slots.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../worker.bend as Wk
import ./commands_evict.bend as Ev
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./queue_spec.bend as Q

def words.past(k: Nat, +m: T.Mem(), +b: Nat, +w: Nt.Wd, +z: Nat, +le: Gc.Le(Nat.add(k, z), b)) -> {Hp.Mem.words(k, Nt.Wds.set(m, b, w), z) == Hp.Mem.words(k, m, z) : T.Mem()}:
  match k le:
    case 0n _: {==}
    case 1n+(+p) +le1:
      %Equal.sym(Nt.Wd, Nt.Mem.get(Nt.Wds.set(m, b, w), z), Nt.Mem.get(m, z), Me.get.other(m, b, z, w, Me.ne.gt(b, z, K.le.trans(1n+z, 1n+Nat.add(p, z), b, L.lin([p, z], L.P{L.C{1n}, L.V{1n}}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, [], Unit{}, {==}), le1)))) : {Con{_, Hp.Mem.words(p, Nt.Wds.set(m, b, w), 1n+z)} == Con{Nt.Mem.get(m, z), Hp.Mem.words(p, m, 1n+z)} : T.Mem()}
      Equal.cong(T.Mem(), T.Mem(), l => Con{Nt.Mem.get(m, z), l}, Hp.Mem.words(p, Nt.Wds.set(m, b, w), 1n+z), Hp.Mem.words(p, m, 1n+z), words.past(p, m, b, w, 1n+z, (%Equal.sym(Nat, Nat.add(p, 1n+z), 1n+Nat.add(p, z), K.add.succ(p, z)) : Gc.Le(_, b); le1)))

def refl(+m: T.Mem(), +e: Nat, +j: Nat) -> Q.Stays(m, m, e, j):
  ({==}, ({==}, {==}))

def trans(+m: T.Mem(), +n: T.Mem(), +o: T.Mem(), +e: Nat, +j: Nat, a: Q.Stays(m, n, e, j), b: Q.Stays(n, o, e, j)) -> Q.Stays(m, o, e, j):
  match a b:
    case Tuple{a1, Tuple{a2, a3}} Tuple{b1, Tuple{b2, b3}}:
      (Equal.trans(T.Mem(), Hp.Mem.words(31n, o, 0n), Hp.Mem.words(31n, n, 0n), Hp.Mem.words(31n, m, 0n), b1, a1), (Equal.trans(Nt.Wd, Nt.Mem.get(o, Wk.Made.at()), Nt.Mem.get(n, Wk.Made.at()), Nt.Mem.get(m, Wk.Made.at()), b2, a2),
        Equal.trans(T.Mem(), Hp.Mem.words(j, o, e), Hp.Mem.words(j, n, e), Hp.Mem.words(j, m, e), b3, a3)))

# FACT: a word that is none of them is written
def set(+m: T.Mem(), +b: Nat, +w: Nt.Wd, +e: Nat, +j: Nat, +lo: Gc.Le(31n, b), +ne: {Nat.is_eq(b, Wk.Made.at()) == False{} : Bool}, +lt: Gc.Le(1n+b, e)) -> Q.Stays(m, Nt.Wds.set(m, b, w), e, j):
  (words.past(31n, m, b, w, 0n, lo), (Me.get.other(m, b, Wk.Made.at(), w, ne), Ev.words.set(j, m, b, w, e, lt)))

# past the words of a helper
def far(+m: T.Mem(), +b: Nat, +w: Nt.Wd, +e: Nat, +j: Nat, +lo: Gc.Le(40n, b), +lt: Gc.Le(1n+b, e)) -> Q.Stays(m, Nt.Wds.set(m, b, w), e, j):
  set(m, b, w, e, j, K.le.trans(31n, 40n, b, {==}, lo), Me.ne.gt(b, Wk.Made.at(), K.le.trans(39n, 40n, b, {==}, lo)), lt)

def Top(+a: Nat, +c: Nat) -> Nat:
  Nat.add(c, Nat.add(a, c))

def state(+m: T.Mem(), +w: Nt.Wd, +a: Nat, +c: Nat, +i: Nat, +e: Nat, +j: Nat, +la: Gc.Le(40n, a), +hi: Gc.Le(1n+i, c), +past: Gc.Le(Top(a, c), e)) -> Q.Stays(m, Nt.Wds.set(m, Nat.add(i, a), w), e, j):
  far(m, Nat.add(i, a), w, e, j, K.le.trans(40n, a, Nat.add(i, a), la, L.le.up(i, a)), K.le.trans(1n+Nat.add(i, a), Top(a, c), e, R.in.state(i, a, c, Top(a, c), K.le.refl(Top(a, c)), hi), past))

def slot(+m: T.Mem(), +a: Nat, +c: Nat, +i: Nat, +x: T.Slot(), +e: Nat, +j: Nat, +la: Gc.Le(40n, a), +hi: Gc.Le(1n+i, c), +past: Gc.Le(Top(a, c), e)) -> Q.Stays(m, R.Slot.mem(m, a, c, i, x), e, j):
  +n = {Nt.Wds.set(m, Nat.add(i, a), T.Slot.word(x)) : T.Mem()}
  +b = {Nat.add(i, Nat.add(a, c)) : Nat}
  trans(m, n, R.Slot.mem(m, a, c, i, x), e, j, state(m, T.Slot.word(x), a, c, i, e, j, la, hi, past),
    far(n, b, T.Slot.value(x), e, j, K.le.trans(40n, a, b, la, K.le.trans(a, Nat.add(a, c), b, K.le.add(a, c), L.le.up(i, Nat.add(a, c)))), K.le.trans(1n+b, Top(a, c), e, R.in.value(i, a, c, Top(a, c), K.le.refl(Top(a, c)), hi), past)))

# FACT: put, whatever slots get a place
def put(k: Nat, +m: T.Mem(), +a: Nat, +c: Nat, +n: Nat, +i: Nat, +x: T.Slot(), +e: Nat, +j: Nat, +la: Gc.Le(40n, a), +hi: Gc.Le(1n+i, c), +far1: R.Far(k, n, i), +past: Gc.Le(Top(a, c), e)) -> Q.Stays(m, R.Put.mem(k, m, a, c, n, i, x), e, j):
  match k far1:
    case 0n _: slot(m, a, c, i, x, e, j, la, hi, past)
    case 1n+(+p) +f:
      +m2 = {R.Slot.mem(m, a, c, n, None{}) : T.Mem()}
      +m3 = {Nt.Wds.set(m2, 31n, Nt.Wd.num{1n+n}) : T.Mem()}
      +ae = {K.le.trans(a, Top(a, c), e, K.le.trans(a, Nat.add(a, c), Top(a, c), K.le.add(a, c), L.le.up(c, Nat.add(a, c))), past) : Gc.Le(a, e)}
      trans(m, m2, R.Put.mem(p, m3, a, c, 1n+n, i, x), e, j, slot(m, a, c, n, None{}, e, j, la, K.le.trans(1n+n, 1n+i, c, R.far.le(p, n, i, f), hi), past),
        trans(m2, m3, R.Put.mem(p, m3, a, c, 1n+n, i, x), e, j, set(m2, 31n, Nt.Wd.num{1n+n}, e, j, {==}, {==}, K.le.trans(32n, 40n, e, {==}, K.le.trans(40n, a, e, la, ae))), put(p, m3, a, c, 1n+n, i, x, e, j, la, hi, R.far.next(p, n, i, f), past)))

# FACT: a word of a helper: not Made.at
def low(+m: T.Mem(), +b: Nat, +w: Nt.Wd, +a: Nat, +c: Nat, +e: Nat, +j: Nat, +la: Gc.Le(40n, a), +lo: Gc.Le(31n, b), +ne: {Nat.is_eq(b, Wk.Made.at()) == False{} : Bool}, +hi: Gc.Le(1n+b, 40n), +past: Gc.Le(Top(a, c), e)) -> Q.Stays(m, Nt.Wds.set(m, b, w), e, j):
  set(m, b, w, e, j, lo, ne, K.le.trans(1n+b, 40n, e, hi, K.le.trans(40n, a, e, la, K.le.trans(a, Top(a, c), e, K.le.trans(a, Nat.add(a, c), Top(a, c), K.le.add(a, c), L.le.up(c, Nat.add(a, c))), past))))

# The words that the next call leaves as they were
# ------------------------------------------------

def rests.refl(+m: T.Mem()) -> Q.Rests(m, m):
  ({==}, ({==}, {==}))

def rests.trans(+m: T.Mem(), +n: T.Mem(), +o: T.Mem(), a: Q.Rests(m, n), b: Q.Rests(n, o)) -> Q.Rests(m, o):
  match a b:
    case Tuple{a1, Tuple{a2, a3}} Tuple{b1, Tuple{b2, b3}}:
      (Equal.trans(T.Mem(), Hp.Mem.words(31n, o, 0n), Hp.Mem.words(31n, n, 0n), Hp.Mem.words(31n, m, 0n), b1, a1),
        (Equal.trans(T.Mem(), Hp.Mem.words(3n, o, Wk.Busy.at()), Hp.Mem.words(3n, n, Wk.Busy.at()), Hp.Mem.words(3n, m, Wk.Busy.at()), b2, a2),
          Equal.trans(T.Mem(), Hp.Mem.words(3n, o, Wk.Last.at()), Hp.Mem.words(3n, n, Wk.Last.at()), Hp.Mem.words(3n, m, Wk.Last.at()), b3, a3)))

# FACT: the word of the ticket is none of them
def rests.ticket(+m: T.Mem(), +w: Nt.Wd) -> Q.Rests(m, Nt.Wds.set(m, Wk.Ticket.at(), w)):
  (words.past(31n, m, Wk.Ticket.at(), w, 0n, {==}), (Ev.words.set(3n, m, Wk.Ticket.at(), w, Wk.Busy.at(), {==}), Ev.words.set(3n, m, Wk.Ticket.at(), w, Wk.Last.at(), {==})))

def left.refl(+m: T.Mem(), +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>) -> Q.Left(m, new, old, m):
  (Ah.keeps.refl(m, new, old), rests.refl(m))

def left.trans(+m: T.Mem(), +n: T.Mem(), +o: T.Mem(), +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, a: Q.Left(m, new, old, n), b: Q.Left(n, new, old, o)) -> Q.Left(m, new, old, o):
  match a b:
    case Tuple{ka, ra} Tuple{kb, rb}: (Ah.keeps.trans(m, new, old, n, new, old, o, new, old, ka, kb), rests.trans(m, n, o, ra, rb))
