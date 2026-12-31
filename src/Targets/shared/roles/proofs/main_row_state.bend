# roles: the memory of a main while it reads a row
# ================================================
#
# After each command the memory, the cells and the slots of commands_state.bend start anew (En). Here is what a command can do to
# them: a new low word, a slot that is free, and the answer for a ticket.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../Pair/role.bend as Pr
import ./field_spec.bend as S
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./slots_free.bend as Fe
import ./slots_number.bend as Nu
import ./commands_evict.bend as Ev
import ./commands_kids.bend as Kd
import ./talk_held.bend as H
import ./talk_slots.bend as Ts
import ./commands_held.bend as C
import ./commands_state.bend as V

# One command after the other
# ---------------------------

# v, from this memory on
def En(+v: V.Env, +n: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens()) -> V.Env:
  V.Env{V.E.y(v), V.E.q(v), V.E.max(v), V.E.r(v), V.E.g(v), V.E.cs(v), V.E.a(v), V.E.c(v), V.E.e(v), V.E.all(v), m, new, old, ss, n}

def en.ok(+v: V.Env, +n: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), ok: V.Ok(v)) -> V.Ok(En(v, n, m, new, old, ss)):
  ok

# what holds between two commands
def Core(+v: V.Env, +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots()) -> Data:
  V.Held(En(v, 0n, m, new, old, ss), got, h, m, new, old, ss, xs)

def core.to(+v: V.Env, +n: Nat, +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), t: Core(v, got, h, m, new, old, ss, xs)) -> V.Held(En(v, n, m, new, old, ss), got, h, m, new, old, ss, xs):
  match t:
    case Tuple{live, Tuple{keeps, Tuple{table, Tuple{seen, Tuple{_, Tuple{lows, Tuple{words, up}}}}}}}: (live, (keeps, (table, (seen, (C.evens.refl(n, ss), (lows, (words, up)))))))

def core.of(+v: V.Env, +n: Nat, +m0: T.Mem(), +new0: C.Spots(), +old0: C.Spots(), +ss0: H.Seens(), +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), t: V.Held(En(v, n, m0, new0, old0, ss0), got, h, m, new, old, ss, xs)) ->
  Core(v, got, h, m, new, old, ss, xs):
  match t:
    case Tuple{live, Tuple{_, Tuple{table, Tuple{seen, Tuple{_, Tuple{_, Tuple{words, up}}}}}}}: (live, (Ah.keeps.refl(m, new, old), (table, (seen, (Unit{}, (C.lows.refl(V.E.a(v), m), (words, up)))))))

# What stays
# ----------

# the low words of main that only the first command sets
def Same(+m: T.Mem(), +n: T.Mem()) -> Data:
  Gc.And({Nt.Mem.get(n, 1n) == Nt.Mem.get(m, 1n) : Nt.Wd}, Gc.And({Nt.Mem.get(n, 25n) == Nt.Mem.get(m, 25n) : Nt.Wd}, Gc.And({Nt.Mem.get(n, 26n) == Nt.Mem.get(m, 26n) : Nt.Wd},
    Gc.And({Nt.Mem.get(n, 28n) == Nt.Mem.get(m, 28n) : Nt.Wd}, Gc.And({Nt.Mem.get(n, 30n) == Nt.Mem.get(m, 30n) : Nt.Wd}, {Nt.Mem.get(n, 38n) == Nt.Mem.get(m, 38n) : Nt.Wd})))))

def same.lows(+a: Nat, +lo: Gc.Le(39n, a), +m: T.Mem(), +n: T.Mem(), +h: C.Lows(a, m, n)) -> Same(m, n):
  (C.lows.at(a, m, n, 1n, K.le.trans(2n, 39n, a, {==}, lo), {==}, h), (C.lows.at(a, m, n, 25n, K.le.trans(26n, 39n, a, {==}, lo), {==}, h), (C.lows.at(a, m, n, 26n, K.le.trans(27n, 39n, a, {==}, lo), {==}, h),
    (C.lows.at(a, m, n, 28n, K.le.trans(29n, 39n, a, {==}, lo), {==}, h), (C.lows.at(a, m, n, 30n, K.le.trans(31n, 39n, a, {==}, lo), {==}, h), C.lows.at(a, m, n, 38n, lo, {==}, h))))))

# the list of the input goes to the word 27
def same.input(+m: T.Mem(), +w: Nt.Wd) -> Same(m, Nt.Wds.set(m, 27n, w)):
  (Me.get.other(m, 27n, 1n, w, {==}), (Me.get.other(m, 27n, 25n, w, {==}), (Me.get.other(m, 27n, 26n, w, {==}), (Me.get.other(m, 27n, 28n, w, {==}), (Me.get.other(m, 27n, 30n, w, {==}), Me.get.other(m, 27n, 38n, w, {==}))))))

def same.trans(+m: T.Mem(), +n: T.Mem(), +o: T.Mem(), a: Same(m, n), b: Same(n, o)) -> Same(m, o):
  match a b:
    case Tuple{a0, Tuple{a1, Tuple{a2, Tuple{a3, Tuple{a4, a5}}}}} Tuple{b0, Tuple{b1, Tuple{b2, Tuple{b3, Tuple{b4, b5}}}}}:
      (Equal.trans(Nt.Wd, Nt.Mem.get(o, 1n), Nt.Mem.get(n, 1n), Nt.Mem.get(m, 1n), b0, a0), (Equal.trans(Nt.Wd, Nt.Mem.get(o, 25n), Nt.Mem.get(n, 25n), Nt.Mem.get(m, 25n), b1, a1), (Equal.trans(Nt.Wd, Nt.Mem.get(o, 26n), Nt.Mem.get(n, 26n), Nt.Mem.get(m, 26n), b2, a2),
        (Equal.trans(Nt.Wd, Nt.Mem.get(o, 28n), Nt.Mem.get(n, 28n), Nt.Mem.get(m, 28n), b3, a3), (Equal.trans(Nt.Wd, Nt.Mem.get(o, 30n), Nt.Mem.get(n, 30n), Nt.Mem.get(m, 30n), b4, a4), Equal.trans(Nt.Wd, Nt.Mem.get(o, 38n), Nt.Mem.get(n, 38n), Nt.Mem.get(m, 38n), b5, a5))))))

# from the memory m to n
def Moves(+m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +n: T.Mem(), +new2: C.Spots(), +old2: C.Spots()) -> Data:
  Gc.And(Ah.Keeps(m, new, old, n, new2, old2), Same(m, n))

def held.moves(+v: V.Env, +lo: Gc.Le(39n, V.E.a(v)), +n: Nat, +m0: T.Mem(), +new0: C.Spots(), +old0: C.Spots(), +ss0: H.Seens(), +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), t: V.Held(En(v, n, m0, new0, old0, ss0), got, h, m, new, old, ss, xs)) ->
  Moves(m0, new0, old0, m, new, old):
  match t:
    case Tuple{_, Tuple{keeps, Tuple{_, Tuple{_, Tuple{_, Tuple{lows, _}}}}}}: (keeps, same.lows(V.E.a(v), lo, m0, m, lows))

# the other low words are as they were
def held.low.at(+v: V.Env, +n: Nat, +m0: T.Mem(), +new0: C.Spots(), +old0: C.Spots(), +ss0: H.Seens(), +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +i: Nat, +lt: Gc.Le(1n+i, V.E.a(v)), +ne: {C.Is.its(i) == False{} : Bool}, t: V.Held(En(v, n, m0, new0, old0, ss0), got, h, m, new, old, ss, xs)) ->
  {Nt.Mem.get(m, i) == Nt.Mem.get(m0, i) : Nt.Wd}:
  match t:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{lows, _}}}}}}: C.lows.at(V.E.a(v), m0, m, i, lt, ne, lows)

def held.evens(+v: V.Env, +n: Nat, +m0: T.Mem(), +new0: C.Spots(), +old0: C.Spots(), +ss0: H.Seens(), +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), t: V.Held(En(v, n, m0, new0, old0, ss0), got, h, m, new, old, ss, xs)) -> C.Evens(n, ss0, ss):
  match t:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{evens, _}}}}}: evens

# A low word
# ----------

def core.quiet(+v: V.Env, +ok: V.Ok(v), +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), t: Core(v, got, h, m, new, old, ss, xs)) -> Ts.Low(new, old, V.E.top(v)):
  V.held.quiet(En(v, 0n, m, new, old, ss), ok, got, h, m, new, old, ss, xs, t)

def set.keeps(+v: V.Env, +ok: V.Ok(v), +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +b: Nat, +w: Nt.Wd, +low: Gc.Le(4n, b), +lt: Gc.Le(1n+b, V.E.a(v)), t: Core(v, got, h, m, new, old, ss, xs)) -> Ah.Keeps(m, new, old, Nt.Wds.set(m, b, w), new, old):
  Ts.quiet(m, new, old, V.E.top(v), b, w, low, K.le.trans(1n+b, V.E.a(v), V.E.top(v), lt, V.ok.a(v, ok)), core.quiet(v, ok, got, h, m, new, old, ss, xs, t))

# FACT: a new low word, but not the one that says how many slots there are
def core.set(+v: V.Env, +ok: V.Ok(v), +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +b: Nat, +w: Nt.Wd, +lt: Gc.Le(1n+b, V.E.a(v)), +ne: {Nat.is_eq(31n, b) == False{} : Bool}, +k: Ah.Keeps(m, new, old, Nt.Wds.set(m, b, w), new, old), t: Core(v, got, h, m, new, old, ss, xs)) ->
  Core(v, got, h, Nt.Wds.set(m, b, w), new, old, ss, xs):
  match t:
    case Tuple{live, Tuple{_, Tuple{table, Tuple{seen, Tuple{_, Tuple{_, Tuple{words, up}}}}}}}:
      +n = {Nt.Wds.set(m, b, w) : T.Mem()}
      +be = {K.le.trans(1n+b, V.E.a(v), V.E.e(v), lt, K.le.trans(V.E.a(v), V.E.top(v), V.E.e(v), V.ok.a(v, ok), V.ok.row(v, ok))) : Gc.Le(1n+b, V.E.e(v))}
      (live, (Ah.keeps.refl(n, new, old), (Ts.table.set(ss, xs, m, new, old, V.E.a(v), V.E.c(v), b, w, C.out.below(b, V.E.a(v), V.E.c(v), lt, ne), k, table), (seen, (Unit{}, (C.lows.refl(V.E.a(v), n),
        (Equal.trans(T.Mem(), Hp.Mem.words(V.E.words(v), n, V.E.e(v)), Hp.Mem.words(V.E.words(v), m, V.E.e(v)), Nt.Bytes.words(V.E.all(v)), Ev.words.set(V.E.words(v), m, b, w, V.E.e(v), be), words), up)))))))

# FACT: the list of the input
def core.input(+v: V.Env, +ok: V.Ok(v), +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +w: Nt.Wd, +t: Core(v, got, h, m, new, old, ss, xs)) -> Gc.And(Core(v, got, h, Nt.Wds.set(m, 27n, w), new, old, ss, xs), Moves(m, new, old, Nt.Wds.set(m, 27n, w), new, old)):
  +lt = {K.le.trans(28n, 32n, V.E.a(v), {==}, V.ok.lo(v, ok)) : Gc.Le(28n, V.E.a(v))}
  +k = {set.keeps(v, ok, got, h, m, new, old, ss, xs, 27n, w, {==}, lt, t) : Ah.Keeps(m, new, old, Nt.Wds.set(m, 27n, w), new, old)}
  (core.set(v, ok, got, h, m, new, old, ss, xs, 27n, w, lt, {==}, k, t), (k, same.input(m, w)))

# The slots
# ---------

# FACT: the slot i is free, and no cell has another item for it
def held.free(+v: V.Env, +ok: V.Ok(v), +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +k: U32, +b: Bool, +lt: {Nat.is_lt(Nu.Cell(k), T.Len(xs)) == b : Bool}, +q: Ts.Low(new, old, V.E.top(v)), t: V.Held(v, got, h, m, new, old, ss, xs)) ->
  V.Held(v, got, h, Fe.Free.mem(b, xs, m, V.E.a(v), V.E.c(v), Nu.Cell(k)), new, old, Ts.Free(b, ss, Nu.Cell(k)), Fe.Free(b, xs, Nu.Cell(k))):
  match t:
    case Tuple{live, Tuple{keeps, Tuple{+table, Tuple{seen, Tuple{evens, Tuple{lows, Tuple{words, up}}}}}}}:
      +a = V.E.a(v)
      +c = V.E.c(v)
      +i = Nu.Cell(k)
      +n = {Fe.Free.mem(b, xs, m, a, c, i) : T.Mem()}
      +lo = {V.ok.lo(v, ok) : Gc.Le(32n, a)}
      +hc = {V.table.few(ss, xs, m, new, old, a, c, table) : Gc.Le(T.Len(xs), c)}
      +ls = {(%V.table.len(ss, xs, m, new, old, a, c, table) : {Nat.is_lt(i, _) == b : Bool}; lt) : {Nat.is_lt(i, Ts.Len(ss)) == b : Bool}}
      (live, (Ah.keeps.trans(V.E.m0(v), V.E.new0(v), V.E.old0(v), m, new, old, n, new, old, keeps, Ts.quiet.free(b, xs, m, new, old, a, c, i, lo, hc, lt, q)), (Ts.table.free(b, ss, xs, m, new, old, a, c, i, lo, lt, q, table),
        (Ts.got.free(got, V.E.cs(v), b, ss, i, ls, seen), (C.evens.free(V.E.n(v), V.E.ss0(v), ss, b, k, ls, evens), (C.lows.trans(a, V.E.m0(v), m, n, lows, C.lows.free(a, b, xs, m, a, c, i, lt, hc, K.le.refl(a))),
          (Equal.trans(T.Mem(), Hp.Mem.words(V.E.words(v), n, V.E.e(v)), Hp.Mem.words(V.E.words(v), m, V.E.e(v)), Nt.Bytes.words(V.E.all(v)), Ev.words.free(V.E.words(v), b, xs, m, a, c, i, V.E.e(v), lt, hc, lo, V.ok.row(v, ok)), words), up)))))))

def ticket.in(+v: V.Env, +ok: V.Ok(v), +k: U32, +lt: Gc.Le(1n+U32.to_nat(k), Nu.Room())) -> Gc.Le(1n+Nu.Ticket(k), V.E.c(v)):
  K.le.trans(1n+Nu.Ticket(k), 1n+Nu.Cell(k), V.E.c(v), L.le.up(1n, 1n+Nu.Ticket(k)), V.cell.in(v, ok, k, lt))

# FACT: the answer goes to the slot of the ticket k. No cell has this slot
def core.ticket(+v: V.Env, +ok: V.Ok(v), +got: Pr.Blocks(), +h: Nat, +m: T.Mem(), +new: C.Spots(), +old: C.Spots(), +ss: H.Seens(), +xs: T.Slots(), +k: U32, +j: Nat, +s: Nat, +u: Fl.Val, +w: Nt.Wd, +lt: Gc.Le(1n+U32.to_nat(k), Nu.Room()), +far: R.Far(j, T.Len(xs), Nu.Ticket(k)),
  +good: {Re.Val.is_good(u, Re.Place.value{}) == True{} : Bool}, +hw: Ah.Holds(Re.Tree.of(u), m, new, old, w), +q: Ts.Low(new, old, V.E.top(v)), t: Core(v, got, h, m, new, old, ss, xs)) ->
  V.Held(En(v, 0n, m, new, old, ss), got, h, R.Put.mem(j, m, V.E.a(v), V.E.c(v), T.Len(xs), Nu.Ticket(k), Some{T.Full{s, w}}), new, old, Ts.Put(ss, Nu.Ticket(k), Some{H.Seen{s, u}}), T.Put(xs, Nu.Ticket(k), Some{T.Full{s, w}})):
  match t:
    case Tuple{live, Tuple{keeps, Tuple{table, Tuple{seen, Tuple{_, Tuple{lows, Tuple{words, up}}}}}}}:
      +a = V.E.a(v)
      +c = V.E.c(v)
      +i = Nu.Ticket(k)
      +y = {Some{T.Full{s, w}} : T.Slot()}
      +n = {R.Put.mem(j, m, a, c, T.Len(xs), i, y) : T.Mem()}
      +hi = {ticket.in(v, ok, k, lt) : Gc.Le(1n+i, c)}
      +lo = {V.ok.lo(v, ok) : Gc.Le(32n, a)}
      (live, (Ts.quiet.put(j, m, new, old, a, c, T.Len(xs), i, y, lo, hi, far, q), (Ts.table.put(j, ss, xs, m, new, old, a, c, i, Some{H.Seen{s, u}}, y, lo, hi, far, q, ({==}, (good, hw)), table),
        (Ts.got.ticket(got, V.E.cs(v), ss, Nu.Low(k), Some{H.Seen{s, u}}, seen), (Unit{}, (C.lows.put(a, j, m, a, c, T.Len(xs), i, y, hi, far, K.le.refl(a)),
          (Equal.trans(T.Mem(), Hp.Mem.words(V.E.words(v), n, V.E.e(v)), Hp.Mem.words(V.E.words(v), m, V.E.e(v)), Nt.Bytes.words(V.E.all(v)), V.words.put(V.E.words(v), j, m, a, c, T.Len(xs), i, y, V.E.e(v), lo, hi, far, V.ok.row(v, ok)), words), up)))))))
