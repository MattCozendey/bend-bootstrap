# roles: what is true between two slices of a handle
# ==================================================
#
# Fun.handle of ../commands.bend reads slices into slots. Held says what the memory has before each of them: the cells, the
# slots, the row, and what stays as it was at the start (Since). The facts say that each step of the code keeps it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../Pair/body.bend as B
import ../../../Pair/role.bend as Pr
import ../cut.bend as Cu
import ../slots.bend as Ss
import ./block_items.bend as I
import ./block_spec.bend as Bs
import ./field_spec.bend as S
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./slots_free.bend as Fe
import ./slots_number.bend as Nu
import ./commands_evict.bend as Ev
import ./commands_kids.bend as Kd
import ./read_state.bend as St
import ./talk_held.bend as H
import ./talk_slots.bend as Ts

def Spots() -> Data:
  List<&2, Gc.Spot>

def Cuts() -> Data:
  List<&2, Cu.Cut>

# The low words
# -------------

# what Fun.handle writes there: the place after a field, the address of the children, and how many slots are in use
def Is.its(+i: Nat) -> Bool:
  Bool.or(Nat.is_eq(24n, i), Bool.or(Nat.is_eq(29n, i), Nat.is_eq(31n, i)))

def Low.one(b: Bool, +m: T.Mem(), +n: T.Mem(), +i: Nat) -> Data:
  match b:
    case True{}: Unit
    case False{}: {Nt.Mem.get(n, i) == Nt.Mem.get(m, i) : Nt.Wd}

# the other words below the address a are the same in n as in m
def Lows(a: Nat, +m: T.Mem(), +n: T.Mem()) -> Data:
  match a:
    case 0n: Unit
    case 1n+(+p): Gc.And(Low.one(Is.its(p), m, n, p), Lows(p, m, n))

def low.of(b: Bool, +m: T.Mem(), +n: T.Mem(), +i: Nat, h: {Nt.Mem.get(n, i) == Nt.Mem.get(m, i) : Nt.Wd}) -> Low.one(b, m, n, i):
  match b:
    case True{}: Unit{}
    case False{}: h

def low.trans(b: Bool, +m: T.Mem(), +n: T.Mem(), +o: T.Mem(), +i: Nat, h: Low.one(b, m, n, i), g: Low.one(b, n, o, i)) -> Low.one(b, m, o, i):
  match b h g:
    case True{} _ _: Unit{}
    case False{} h g: Equal.trans(Nt.Wd, Nt.Mem.get(o, i), Nt.Mem.get(n, i), Nt.Mem.get(m, i), g, h)

def lows.refl(a: Nat, +m: T.Mem()) -> Lows(a, m, m):
  match a:
    case 0n: Unit{}
    case 1n+(+p): (low.of(Is.its(p), m, m, p, {==}), lows.refl(p, m))

def lows.trans(a: Nat, +m: T.Mem(), +n: T.Mem(), +o: T.Mem(), h: Lows(a, m, n), g: Lows(a, n, o)) -> Lows(a, m, o):
  match a h g:
    case 0n _ _: Unit{}
    case 1n+(+p) Tuple{h, hs} Tuple{g, gs}: (low.trans(Is.its(p), m, n, o, p, h, g), lows.trans(p, m, n, o, hs, gs))

def low.set(b: Bool, +m: T.Mem(), +j: Nat, +w: Nt.Wd, +i: Nat, +e: {Is.its(i) == b : Bool}, +h: Gc.Alt({Is.its(j) == True{} : Bool}, Gc.Le(1n+i, j)), +c: Bool, +ec: {Nat.is_eq(j, i) == c : Bool}) -> Low.one(b, m, Nt.Wds.set(m, j, w), i):
  match b h c:
    case True{} _ _: Unit{}
    case False{} _ False{}: Me.get.other(m, j, i, w, ec)
    case False{} Inl{t} True{}: K.ff({Nt.Mem.get(Nt.Wds.set(m, j, w), i) == Nt.Mem.get(m, i) : Nt.Wd}, (%e : {_ == True{} : Bool}; %K.eq.nat(j, i, ec) : {Is.its(_) == True{} : Bool}; t))
    case False{} Inr{+l} True{}: K.ff({Nt.Mem.get(Nt.Wds.set(m, j, w), i) == Nt.Mem.get(m, i) : Nt.Wd}, (%Me.ne.gt(j, i, l) : {_ == True{} : Bool}; ec))

def its.less(+a: Nat, +j: Nat, h: Gc.Alt({Is.its(j) == True{} : Bool}, Gc.Le(1n+a, j))) -> Gc.Alt({Is.its(j) == True{} : Bool}, Gc.Le(a, j)):
  match h:
    case Inl{t}: Inl{t}
    case Inr{+l}: Inr{K.le.trans(a, 1n+a, j, L.le.up(1n, a), l)}

def lows.set(a: Nat, +m: T.Mem(), +j: Nat, +w: Nt.Wd, +h: Gc.Alt({Is.its(j) == True{} : Bool}, Gc.Le(a, j))) -> Lows(a, m, Nt.Wds.set(m, j, w)):
  match a h:
    case 0n _: Unit{}
    case 1n+(+p) +h: (low.set(Is.its(p), m, j, w, p, {==}, h, Nat.is_eq(j, p), {==}), lows.set(p, m, j, w, its.less(p, j, h)))

# a word below the slots that is not the one that says how many are in use
def out.below(+i: Nat, +a: Nat, +c: Nat, +lt: Gc.Le(1n+i, a), +ne: {Nat.is_eq(31n, i) == False{} : Bool}) -> Fe.Out(i, a, c):
  (ne, (Inl{lt}, Inl{K.le.trans(1n+i, a, Nat.add(a, c), lt, K.le.add(a, c))}))

def low.slot(b: Bool, +i: Nat, +m: T.Mem(), +n: T.Mem(), +c: Bool, +e: {Is.its(i) == b : Bool}, +ec: {Nat.is_eq(31n, i) == c : Bool}, f: {Nat.is_eq(31n, i) == False{} : Bool} -> {Nt.Mem.get(n, i) == Nt.Mem.get(m, i) : Nt.Wd}) -> Low.one(b, m, n, i):
  match b c:
    case True{} _: Unit{}
    case False{} False{}: f(ec)
    case False{} True{}: K.ff({Nt.Mem.get(n, i) == Nt.Mem.get(m, i) : Nt.Wd}, (%e : {_ == True{} : Bool}; %K.eq.nat(31n, i, ec) : {Is.its(_) == True{} : Bool}; {==}))

def lows.put(j: Nat, +k: Nat, +m: T.Mem(), +a: Nat, +c: Nat, +n: Nat, +i: Nat, +x: T.Slot(), +hi: Gc.Le(1n+i, c), +far: R.Far(k, n, i), +le: Gc.Le(j, a)) -> Lows(j, m, R.Put.mem(k, m, a, c, n, i, x)):
  match j le:
    case 0n _: Unit{}
    case 1n+(+p) +le: (low.slot(Is.its(p), p, m, R.Put.mem(k, m, a, c, n, i, x), Nat.is_eq(31n, p), {==}, {==}, ne => Fe.put.same(k, m, a, c, n, i, x, p, hi, far, out.below(p, a, c, le, ne))),
      lows.put(p, k, m, a, c, n, i, x, hi, far, K.le.trans(p, 1n+p, a, L.le.up(1n, p), le)))

def lows.free(j: Nat, +t: Bool, +xs: T.Slots(), +m: T.Mem(), +a: Nat, +c: Nat, +i: Nat, +lt: {Nat.is_lt(i, T.Len(xs)) == t : Bool}, +hc: Gc.Le(T.Len(xs), c), +le: Gc.Le(j, a)) -> Lows(j, m, Fe.Free.mem(t, xs, m, a, c, i)):
  match j le:
    case 0n _: Unit{}
    case 1n+(+p) +le: (low.slot(Is.its(p), p, m, Fe.Free.mem(t, xs, m, a, c, i), Nat.is_eq(31n, p), {==}, {==}, ne => Fe.free.same(t, xs, m, a, c, i, p, lt, hc, out.below(p, a, c, le, ne))),
      lows.free(p, t, xs, m, a, c, i, lt, hc, K.le.trans(p, 1n+p, a, L.le.up(1n, p), le)))

def lows.last(b: Bool, +p: Nat, +m: T.Mem(), +n: T.Mem(), +i: Nat, +e: {Nat.is_eq(i, p) == b : Bool}, +ne: {Is.its(i) == False{} : Bool}, h: Low.one(Is.its(p), m, n, p), f: {Nat.is_eq(i, p) == False{} : Bool} -> {Nt.Mem.get(n, i) == Nt.Mem.get(m, i) : Nt.Wd}) -> {Nt.Mem.get(n, i) == Nt.Mem.get(m, i) : Nt.Wd}:
  match b:
    case False{}: f(e)
    case True{}:
      %ne : Low.one(_, m, n, i)
      %Equal.sym(Nat, i, p, K.eq.nat(i, p, e)) : Low.one(Is.its(_), m, n, _)
      h

# FACT: what a caller reads
def lows.at(a: Nat, +m: T.Mem(), +n: T.Mem(), +i: Nat, +lt: Gc.Le(1n+i, a), +ne: {Is.its(i) == False{} : Bool}, h: Lows(a, m, n)) -> {Nt.Mem.get(n, i) == Nt.Mem.get(m, i) : Nt.Wd}:
  match a lt h:
    case 0n lt _: K.ff({Nt.Mem.get(n, i) == Nt.Mem.get(m, i) : Nt.Wd}, lt)
    case 1n+(+p) +lt Tuple{h, g}: lows.last(Nat.is_eq(i, p), p, m, n, i, {==}, ne, h, e => lows.at(p, m, n, i, K.lt.le(i, p, K.lt.before(i, p, K.le.lt(i, 1n+p, lt), e)), ne, g))

# The same first words
# --------------------

def First(+k: Nat, +m: T.Mem(), +n: T.Mem()) -> Data:
  {Hp.Mem.words(k, n, 0n) == Hp.Mem.words(k, m, 0n) : T.Mem()}

def Tail(l: T.Mem()) -> T.Mem():
  match l:
    case Nil{}: Nil{}
    case Con{_, rest}: rest

def words.at(k: Nat, i: Nat, +m: T.Mem(), +n: T.Mem(), +z: Nat, +lt: Gc.Le(1n+i, k), +e: {Hp.Mem.words(k, n, z) == Hp.Mem.words(k, m, z) : T.Mem()}) -> {Nt.Mem.get(n, Nat.add(i, z)) == Nt.Mem.get(m, Nat.add(i, z)) : Nt.Wd}:
  match k i lt:
    case 0n +i lt: K.ff({Nt.Mem.get(n, Nat.add(i, z)) == Nt.Mem.get(m, Nat.add(i, z)) : Nt.Wd}, lt)
    case 1n+(+p) 0n _: Equal.cong(T.Mem(), Nt.Wd, l => Nt.Mem.get(l, 0n), Hp.Mem.words(1n+p, n, z), Hp.Mem.words(1n+p, m, z), e)
    case 1n+(+p) 1n+(+j) lt:
      %K.add.succ(j, z) : {Nt.Mem.get(n, _) == Nt.Mem.get(m, _) : Nt.Wd}
      words.at(p, j, m, n, 1n+z, lt, Equal.cong(T.Mem(), T.Mem(), l => Tail(l), Hp.Mem.words(1n+p, n, z), Hp.Mem.words(1n+p, m, z), e))

def first.at(+k: Nat, +i: Nat, +m: T.Mem(), +n: T.Mem(), +lt: Gc.Le(1n+i, k), +e: First(k, m, n)) -> {Nt.Mem.get(n, i) == Nt.Mem.get(m, i) : Nt.Wd}:
  %K.add.zero(i) : {Nt.Mem.get(n, _) == Nt.Mem.get(m, _) : Nt.Wd}
  words.at(k, i, m, n, 0n, lt, e)

def slot.first(x: T.Slot(), +k: Nat, +m: T.Mem(), +n: T.Mem(), +s: Nat, +v: Nat, +hs: Gc.Le(1n+s, k), +hv: Gc.Le(1n+v, k), +e: First(k, m, n), h: T.Slot.in(x, m, s, v)) -> T.Slot.in(x, n, s, v):
  match x h:
    case None{} h: Equal.trans(Nt.Wd, Nt.Mem.get(n, s), Nt.Mem.get(m, s), Nt.Wd.num{0n}, first.at(k, s, m, n, hs, e), h)
    case Some{T.Full{+t, +y}} Tuple{h, g}: (Equal.trans(Nt.Wd, Nt.Mem.get(n, s), Nt.Mem.get(m, s), Nt.Wd.num{1n+t}, first.at(k, s, m, n, hs, e), h), Equal.trans(Nt.Wd, Nt.Mem.get(n, v), Nt.Mem.get(m, v), y, first.at(k, v, m, n, hv, e), g))

def next.in(+l: Nat, +s: Nat, +k: Nat, +h: Gc.Le(Nat.add(1n+l, s), k)) -> Gc.Le(Nat.add(l, 1n+s), k):
  %Equal.sym(Nat, Nat.add(l, 1n+s), 1n+Nat.add(l, s), K.add.succ(l, s)) : Gc.Le(_, k)
  h

def has.first(xs: T.Slots(), +k: Nat, +m: T.Mem(), +n: T.Mem(), +s: Nat, +v: Nat, +hs: Gc.Le(Nat.add(T.Len(xs), s), k), +hv: Gc.Le(Nat.add(T.Len(xs), v), k), +e: First(k, m, n), h: T.Has(xs, m, s, v)) -> T.Has(xs, n, s, v):
  match xs hs hv h:
    case Nil{} _ _ _: Unit{}
    case Con{+x, +rest} +hs +hv Tuple{h, g}:
      +l = T.Len(rest)
      (slot.first(x, k, m, n, s, v, K.le.trans(1n+s, 1n+Nat.add(l, s), k, L.le.up(l, s), hs), K.le.trans(1n+v, 1n+Nat.add(l, v), k, L.le.up(l, v), hv), e, h), has.first(rest, k, m, n, 1n+s, 1n+v, next.in(l, s, k, hs), next.in(l, v, k, hv), e, g))

def gap.first(x: T.Slot(), +k: Nat, +m: T.Mem(), +n: T.Mem(), +v: Nat, +hv: Gc.Le(1n+v, k), +e: First(k, m, n), h: Ts.Gap(x, m, v)) -> Ts.Gap(x, n, v):
  match x h:
    case None{} h: Equal.trans(Nt.Wd, Nt.Mem.get(n, v), Nt.Mem.get(m, v), Nt.Wd.nil{}, first.at(k, v, m, n, hv, e), h)
    case Some{_} _: Unit{}

def gaps.first(xs: T.Slots(), +k: Nat, +m: T.Mem(), +n: T.Mem(), +v: Nat, +hv: Gc.Le(Nat.add(T.Len(xs), v), k), +e: First(k, m, n), h: H.Gaps(xs, m, v)) -> H.Gaps(xs, n, v):
  match xs hv h:
    case Nil{} _ _: Unit{}
    case Con{+x, +rest} +hv +h:
      +l = T.Len(rest)
      +g = {Ts.gaps.of(x, rest, m, v, h) : Gc.And(Ts.Gap(x, m, v), H.Gaps(rest, m, 1n+v))}
      Ts.gaps.con(x, rest, n, v, gap.first(x, k, m, n, v, K.le.trans(1n+v, 1n+Nat.add(l, v), k, L.le.up(l, v), hv), e, L.fst(Ts.Gap(x, m, v), H.Gaps(rest, m, 1n+v), g)), gaps.first(rest, k, m, n, 1n+v, next.in(l, v, k, hv), e, L.snd(Ts.Gap(x, m, v), H.Gaps(rest, m, 1n+v), g)))

# FACT: a run that leaves the words below k alone leaves the table alone, when its cells keep what they hold
def table.first(+ss: H.Seens(), +xs: T.Slots(), +k: Nat, +m: T.Mem(), +new: Spots(), +old: Spots(), +n: T.Mem(), +new2: Spots(), +old2: Spots(), +a: Nat, +c: Nat, +lo: Gc.Le(32n, a), +top: Gc.Le(Nat.add(c, Nat.add(a, c)), k), +e: First(k, m, n), +keeps: Ah.Keeps(m, new, old, n, new2, old2), h: H.Table(ss, xs, m, new, old, a, c)) ->
  H.Table(ss, xs, n, new2, old2, a, c):
  match h:
    case Tuple{Tuple{hu, Tuple{+hc, hs}}, Tuple{g, d}}:
      +l = T.Len(xs)
      +ts = {L.lin([l, a, c, k], L.P{L.V{0n}, L.V{1n}}, L.V{3n}, [L.F{L.V{0n}, L.V{2n}}, L.F{L.P{L.V{2n}, L.P{L.V{1n}, L.V{2n}}}, L.V{3n}}], (hc, (top, Unit{})), {==}) : Gc.Le(Nat.add(l, a), k)}
      +tv = {L.lin([l, a, c, k], L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.V{3n}, [L.F{L.V{0n}, L.V{2n}}, L.F{L.P{L.V{2n}, L.P{L.V{1n}, L.V{2n}}}, L.V{3n}}], (hc, (top, Unit{})), {==}) : Gc.Le(Nat.add(l, Nat.add(a, c)), k)}
      ((Equal.trans(Nt.Wd, Nt.Mem.get(n, 31n), Nt.Mem.get(m, 31n), Nt.Wd.num{l}, first.at(k, 31n, m, n, R.low.end(a, c, k, lo, top), e), hu), (hc, has.first(xs, k, m, n, a, Nat.add(a, c), ts, tv, e, hs))),
        (gaps.first(xs, k, m, n, Nat.add(a, c), tv, e, g), Ts.held.keep(ss, xs, m, new, old, n, new2, old2, keeps, d)))

def lows.first(j: Nat, +k: Nat, +m: T.Mem(), +n: T.Mem(), +le: Gc.Le(j, k), +e: First(k, m, n)) -> Lows(j, m, n):
  match j le:
    case 0n _: Unit{}
    case 1n+(+p) +le: (low.of(Is.its(p), m, n, p, first.at(k, p, m, n, le, e)), lows.first(p, k, m, n, K.le.trans(p, 1n+p, k, L.le.up(1n, p), le), e))

# The slots of the tickets
# ------------------------

# below the ticket n they are the same in tt as in ss
def Evens(n: Nat, +ss: H.Seens(), +tt: H.Seens()) -> Data:
  match n:
    case 0n: Unit
    case 1n+(+p): Gc.And({H.Seens.at(tt, Nat.mul(2n, p)) == H.Seens.at(ss, Nat.mul(2n, p)) : Ts.X()}, Evens(p, ss, tt))

def evens.refl(n: Nat, +ss: H.Seens()) -> Evens(n, ss, ss):
  match n:
    case 0n: Unit{}
    case 1n+(+p): ({==}, evens.refl(p, ss))

def odd.even(+t: Nat, +k: U32) -> {Nat.is_eq(Nu.Cell(k), Nat.mul(2n, t)) == False{} : Bool}:
  %Me.eq.flip(Nat.mul(2n, t), Nu.Cell(k)) : {_ == False{} : Bool}
  Ts.even.odd(t, k)

def evens.put(n: Nat, +ss: H.Seens(), +tt: H.Seens(), +k: U32, +s: Ts.X(), h: Evens(n, ss, tt)) -> Evens(n, ss, Ts.Put(tt, Nu.Cell(k), s)):
  match n h:
    case 0n _: Unit{}
    case 1n+(+p) Tuple{h, g}:
      +i = Nu.Cell(k)
      +j = Nat.mul(2n, p)
      (Equal.trans(Ts.X(), H.Seens.at(Ts.Put(tt, i, s), j), H.Seens.at(tt, j), H.Seens.at(ss, j), (%odd.even(p, k) : {H.Seens.at(Ts.Put(tt, i, s), j) == Ts.Pick(_, s, H.Seens.at(tt, j)) : Ts.X()}; Ts.at.set(tt, i, s, j)), h), evens.put(p, ss, tt, k, s, g))

def evens.free(n: Nat, +ss: H.Seens(), +tt: H.Seens(), +t: Bool, +k: U32, +lt: {Nat.is_lt(Nu.Cell(k), Ts.Len(tt)) == t : Bool}, h: Evens(n, ss, tt)) -> Evens(n, ss, Ts.Free(t, tt, Nu.Cell(k))):
  match n h:
    case 0n _: Unit{}
    case 1n+(+p) Tuple{h, g}:
      +i = Nu.Cell(k)
      +j = Nat.mul(2n, p)
      (Equal.trans(Ts.X(), H.Seens.at(Ts.Free(t, tt, i), j), H.Seens.at(tt, j), H.Seens.at(ss, j), (%odd.even(p, k) : {H.Seens.at(Ts.Free(t, tt, i), j) == Ts.Pick(_, None{}, H.Seens.at(tt, j)) : Ts.X()}; Ts.at.free(t, tt, i, j, lt)), h), evens.free(p, ss, tt, t, k, lt, g))

# The children
# ------------

def Kid.some(y: Maybe<&2, Nt.Wd>) -> Bool:
  match y:
    case None{}: False{}
    case Some{_}: True{}

def Kids.all(ns: List<&2, U32>, +xs: T.Slots()) -> Bool:
  match ns:
    case Nil{}: True{}
    case Con{+k, rest}: Kid.some(Kd.Here(T.At(xs, Nu.Cell(k)))) && Kids.all(rest, xs)

# the word that kids gives
def Kids.word(b: Bool, ok: Nt.Wd) -> Nt.Wd:
  match b:
    case True{}: ok
    case False{}: Nt.Wd.none{}

def kids.none.by(y: Maybe<&2, Nt.Wd>, +rest: List<&2, U32>, +xs: T.Slots(), h: {Kd.Kids.ok(rest, xs, Nt.Wd.none{}) == Nt.Wd.none{} : Nt.Wd}) -> {Kd.Kids.ok(rest, xs, Kd.Kid.ok(y, Nt.Wd.none{})) == Nt.Wd.none{} : Nt.Wd}:
  match y:
    case None{}: h
    case Some{_}: h

def kids.none(ns: List<&2, U32>, +xs: T.Slots()) -> {Kd.Kids.ok(ns, xs, Nt.Wd.none{}) == Nt.Wd.none{} : Nt.Wd}:
  match ns:
    case Nil{}: {==}
    case Con{+k, +rest}: kids.none.by(Kd.Here(T.At(xs, Nu.Cell(k))), rest, xs, kids.none(rest, xs))

def kids.word.by(y: Maybe<&2, Nt.Wd>, +rest: List<&2, U32>, +xs: T.Slots(), +ok: Nt.Wd, h: {Kd.Kids.ok(rest, xs, ok) == Kids.word(Kids.all(rest, xs), ok) : Nt.Wd}) -> {Kd.Kids.ok(rest, xs, Kd.Kid.ok(y, ok)) == Kids.word(Kid.some(y) && Kids.all(rest, xs), ok) : Nt.Wd}:
  match y:
    case None{}: kids.none(rest, xs)
    case Some{_}: h

def kids.word(ns: List<&2, U32>, +xs: T.Slots(), +ok: Nt.Wd) -> {Kd.Kids.ok(ns, xs, ok) == Kids.word(Kids.all(ns, xs), ok) : Nt.Wd}:
  match ns:
    case Nil{}: {==}
    case Con{+k, +rest}: kids.word.by(Kd.Here(T.At(xs, Nu.Cell(k))), rest, xs, ok, kids.word(rest, xs, ok))

# the slots of the cells ns hold the values vs
def Have(ns: List<&2, U32>, vs: B.Vals(), +xs: T.Slots(), +m: T.Mem(), +new: Spots(), +old: Spots()) -> Data:
  match ns vs:
    case Nil{} Nil{}: Unit
    case Con{+k, rest} Con{+v, more}: Gc.And(Hp.Ex(Nt.Wd, w => Gc.And({Kd.Here(T.At(xs, Nu.Cell(k))) == Some{w} : Maybe<&2, Nt.Wd>}, Ah.Holds(Re.Tree.of(v), m, new, old, w))), Have(rest, more, xs, m, new, old))
    case Nil{} Con{_, _}: Empty
    case Con{_, _} Nil{}: Empty

def here.have(s: Ts.X(), x: T.Slot(), +v: Fl.Val, +cs: Cuts(), +m: T.Mem(), +new: Spots(), +old: Spots(), c: H.Cell.seen(s, B.Item.val{v}, cs), h: H.Seen.held(s, x, m, new, old), all: {Kid.some(Kd.Here(x)) == True{} : Bool}) ->
  Hp.Ex(Nt.Wd, w => Gc.And({Kd.Here(x) == Some{w} : Maybe<&2, Nt.Wd>}, Ah.Holds(Re.Tree.of(v), m, new, old, w))):
  match s x c h all:
    case None{} None{} _ _ all: K.ff(Hp.Ex(Nt.Wd, w => Gc.And({Kd.Here(None{}) == Some{w} : Maybe<&2, Nt.Wd>}, Ah.Holds(Re.Tree.of(v), m, new, old, w))), all)
    case None{} Some{+f} _ h _: Empty.absurd(Hp.Ex(Nt.Wd, w => Gc.And({Kd.Here(Some{f}) == Some{w} : Maybe<&2, Nt.Wd>}, Ah.Holds(Re.Tree.of(v), m, new, old, w))), h)
    case Some{H.Seen{_, _}} None{} _ h _: Empty.absurd(Hp.Ex(Nt.Wd, w => Gc.And({Kd.Here(None{}) == Some{w} : Maybe<&2, Nt.Wd>}, Ah.Holds(Re.Tree.of(v), m, new, old, w))), h)
    case Some{H.Seen{+t, +u}} Some{T.Full{+t2, +w}} Tuple{+et, +ev} Tuple{+eu, Tuple{_, h}} _:
      (w, ((%Equal.sym(Nat, t2, 2n, Equal.trans(Nat, t2, t, 2n, eu, et)) : {Kd.Here(Some{T.Full{_, w}}) == Some{w} : Maybe<&2, Nt.Wd>}; {==}), (%ev : Ah.Holds(Re.Tree.of(_), m, new, old, w); h)))

# what the values of a list of cells say of the first one
def Split(x: Maybe<&2, B.Item>, +r: Maybe<&2, B.Vals()>, +vs: B.Vals()) -> Data:
  Hp.Ex(Fl.Val, v => Hp.Ex(B.Vals(), ws => Gc.And({x == Some{B.Item.val{v}} : Maybe<&2, B.Item>}, Gc.And({r == Some{ws} : Maybe<&2, B.Vals()>}, {vs == Con{v, ws} : B.Vals()}))))

def Join(x: Maybe<&2, B.Item>, +r: Maybe<&2, B.Vals()>) -> Maybe<&2, B.Vals()>:
  Maybe.bind(&2, Fl.Val, B.Vals(), Pr.Item.value(x), v => Maybe.map(&2, B.Vals(), B.Vals(), vs => Con{v, vs}, r))

def split(x: Maybe<&2, B.Item>, r: Maybe<&2, B.Vals()>, +vs: B.Vals(), +h: {Join(x, r) == Some{vs} : Maybe<&2, B.Vals()>}) -> Split(x, r, vs):
  match x r h:
    case Some{B.Item.val{+v}} Some{+ws} +h: (v, (ws, ({==}, ({==}, Equal.sym(B.Vals(), Con{v, ws}, vs, K.some.inj(B.Vals(), Con{v, ws}, vs, h))))))
    case Some{B.Item.val{+v}} None{} +h: K.none.some(B.Vals(), Split(Some{B.Item.val{v}}, None{}, vs), vs, h)
    case None{} +r h: K.none.some(B.Vals(), Split(None{}, r, vs), vs, h)
    case Some{B.Item.hole{}} +r h: K.none.some(B.Vals(), Split(Some{B.Item.hole{}}, r, vs), vs, h)
    case Some{B.Item.call{+o}} +r h: K.none.some(B.Vals(), Split(Some{B.Item.call{o}}, r, vs), vs, h)

def and.l(a: Bool, b: Bool, h: {(a && b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a h:
    case True{} _: {==}
    case False{} h: h

def and.r(a: Bool, b: Bool, h: {(a && b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a h:
    case True{} h: h
    case False{} h: K.ff({b == True{} : Bool}, h)

def have.con(+k: U32, +rest: List<&2, U32>, +vs: B.Vals(), +got: Pr.Blocks(), +cs: Cuts(), +ss: H.Seens(), +xs: T.Slots(), +m: T.Mem(), +new: Spots(), +old: Spots(), +gs: H.Got.seen(got, cs, ss), +hs: H.Seens.held(ss, xs, m, new, old),
  +all: {(Kid.some(Kd.Here(T.At(xs, Nu.Cell(k)))) && Kids.all(rest, xs)) == True{} : Bool}, h: Split(Pr.Table.get(~B.Item, got, k), Pr.Blocks.values(got, rest), vs),
  more: @+ws: B.Vals() -> {Pr.Blocks.values(got, rest) == Some{ws} : Maybe<&2, B.Vals()>} -> Have(rest, ws, xs, m, new, old)) -> Have(Con{k, rest}, vs, xs, m, new, old):
  match h:
    case Tuple{+v, Tuple{+ws, Tuple{+ex, Tuple{+er, +ev}}}}:
      +i = Nu.Cell(k)
      %Equal.sym(B.Vals(), vs, Con{v, ws}, ev) : Have(Con{k, rest}, _, xs, m, new, old)
      (here.have(H.Seens.at(ss, i), T.At(xs, i), v, cs, m, new, old, Ts.got.at(got, cs, ss, k, B.Item.val{v}, ex, gs), Ts.held.at(ss, xs, i, m, new, old, hs), and.l(Kid.some(Kd.Here(T.At(xs, i))), Kids.all(rest, xs), all)), more(ws, er))

# FACT: a role that has all children has the values that the law reads for them
def have(ns: List<&2, U32>, +vs: B.Vals(), +got: Pr.Blocks(), +cs: Cuts(), +ss: H.Seens(), +xs: T.Slots(), +m: T.Mem(), +new: Spots(), +old: Spots(), +gs: H.Got.seen(got, cs, ss), +hs: H.Seens.held(ss, xs, m, new, old),
  +all: {Kids.all(ns, xs) == True{} : Bool}, +h: {Pr.Blocks.values(got, ns) == Some{vs} : Maybe<&2, B.Vals()>}) -> Have(ns, vs, xs, m, new, old):
  match ns all h:
    case Nil{} _ +h: (%K.some.inj(B.Vals(), Nil{}, vs, h) : Have(Nil{}, _, xs, m, new, old); Unit{})
    case Con{+k, +rest} +all +h: have.con(k, rest, vs, got, cs, ss, xs, m, new, old, gs, hs, all, split(Pr.Table.get(~B.Item, got, k), Pr.Blocks.values(got, rest), vs, h),
      +ws => e => have(rest, ws, got, cs, ss, xs, m, new, old, gs, hs, and.r(Kid.some(Kd.Here(T.At(xs, Nu.Cell(k)))), Kids.all(rest, xs), all), e))

def kid.get(y: Maybe<&2, Nt.Wd>, +m: T.Mem(), +k: Nat, +j: Nat, +lt: Gc.Le(1n+j, k)) -> {Nt.Mem.get(Kd.Kid.mem(y, m, k), j) == Nt.Mem.get(m, j) : Nt.Wd}:
  match y:
    case None{}: {==}
    case Some{+w}: Me.get.other(m, k, j, w, Me.ne.gt(k, j, lt))

# a word before the children, or an earlier child
def kids.get(ns: List<&2, U32>, +bs: S.Bytes(), +xs: T.Slots(), +m: T.Mem(), +k: Nat, +j: Nat, +lt: Gc.Le(1n+j, k), +ne: {Nat.is_eq(24n, j) == False{} : Bool}) -> {Nt.Mem.get(Kd.Kids.mem(ns, bs, xs, m, k), j) == Nt.Mem.get(m, j) : Nt.Wd}:
  match ns:
    case Nil{}: Me.get.other(m, 24n, j, Nt.Wd.num{By.len(bs)}, ne)
    case Con{+v, +rest}:
      +bs2 = S.Plus(bs, S.Field(v))
      +y = {Kd.Here(T.At(xs, Nu.Cell(v))) : Maybe<&2, Nt.Wd>}
      +m1 = {Ev.Read.mem(v, bs, m) : T.Mem()}
      +m2 = {Kd.Kid.mem(y, m1, k) : T.Mem()}
      Equal.trans(Nt.Wd, Nt.Mem.get(Kd.Kids.mem(rest, bs2, xs, m2, 1n+k), j), Nt.Mem.get(m2, j), Nt.Mem.get(m, j), kids.get(rest, bs2, xs, m2, 1n+k, j, K.le.trans(1n+j, k, 1n+k, lt, L.le.up(1n, k)), ne),
        Equal.trans(Nt.Wd, Nt.Mem.get(m2, j), Nt.Mem.get(m1, j), Nt.Mem.get(m, j), kid.get(y, m1, k, j, lt), Me.get.other(m, 24n, j, Nt.Wd.num{By.len(bs2)}, ne)))

# FACT: then the children lie where the reader looks for them
def kids.at(ns: List<&2, U32>, vs: B.Vals(), +bs: S.Bytes(), +xs: T.Slots(), +m: T.Mem(), +k: Nat, +z: T.Mem(), +new: Spots(), +old: Spots(), +low: Gc.Le(32n, k), +e: {Kd.Kids.mem(ns, bs, xs, m, k) == z : T.Mem()}, h: Have(ns, vs, xs, z, new, old)) -> Bs.Kids.at(vs, z, new, old, k):
  match ns vs e h:
    case Nil{} Nil{} _ _: Unit{}
    case Con{+v, +rest} Con{+x, +more} +e Tuple{Tuple{+w, Tuple{+ew, hw}}, g}:
      +bs2 = S.Plus(bs, S.Field(v))
      +y = {Kd.Here(T.At(xs, Nu.Cell(v))) : Maybe<&2, Nt.Wd>}
      +m1 = {Ev.Read.mem(v, bs, m) : T.Mem()}
      +m2 = {Kd.Kid.mem(y, m1, k) : T.Mem()}
      +ek = {Equal.trans(Nt.Wd, Nt.Mem.get(z, k), Nt.Mem.get(m2, k), w, (%e : {Nt.Mem.get(_, k) == Nt.Mem.get(m2, k) : Nt.Wd}; kids.get(rest, bs2, xs, m2, 1n+k, k, K.le.refl(1n+k), Me.ne.lt(24n, k, K.le.trans(25n, 32n, k, {==}, low)))),
        (%Equal.sym(Maybe<&2, Nt.Wd>, y, Some{w}, ew) : {Nt.Mem.get(Kd.Kid.mem(_, m1, k), k) == w : Nt.Wd}; Me.get.same(m1, k, w))) : {Nt.Mem.get(z, k) == w : Nt.Wd}}
      ((%Equal.sym(Nt.Wd, Nt.Mem.get(z, k), w, ek) : Ah.Holds(Re.Tree.of(x), z, new, old, _); hw), kids.at(rest, more, bs2, xs, m2, 1n+k, z, new, old, K.le.trans(32n, k, 1n+k, low, L.le.up(1n, k)), e, g))
    case Nil{} Con{+x, +more} _ h: Empty.absurd(Bs.Kids.at(Con{x, more}, z, new, old, k), h)
    case Con{_, _} Nil{} _ _: Unit{}

def have.keep(ns: List<&2, U32>, vs: B.Vals(), +xs: T.Slots(), +m: T.Mem(), +new: Spots(), +old: Spots(), +n: T.Mem(), +new2: Spots(), +old2: Spots(), +k: Ah.Keeps(m, new, old, n, new2, old2), h: Have(ns, vs, xs, m, new, old)) -> Have(ns, vs, xs, n, new2, old2):
  match ns vs h:
    case Nil{} Nil{} _: Unit{}
    case Con{+v, +rest} Con{+x, +more} Tuple{Tuple{+w, Tuple{+ew, hw}}, g}: ((w, (ew, Ah.keep(Re.Tree.of(x), m, new, old, n, new2, old2, k, w, hw))), have.keep(rest, more, xs, m, new, old, n, new2, old2, k, g))
    case Nil{} Con{_, _} h: h
    case Con{_, _} Nil{} h: h

def have.len(ns: List<&2, U32>, vs: B.Vals(), +xs: T.Slots(), +m: T.Mem(), +new: Spots(), +old: Spots(), h: Have(ns, vs, xs, m, new, old)) -> {Ev.len(ns) == List.length(&2, Fl.Val, vs) : Nat}:
  match ns vs h:
    case Nil{} Nil{} _: {==}
    case Con{+v, +rest} Con{+x, +more} Tuple{_, g}: Equal.cong(Nat, Nat, n => 1n+n, Ev.len(rest), List.length(&2, Fl.Val, more), have.len(rest, more, xs, m, new, old, g))
    case Nil{} Con{+x, +more} h: Empty.absurd({Ev.len(Nil{}) == List.length(&2, Fl.Val, Con{x, more}) : Nat}, h)
    case Con{+v, +rest} Nil{} h: Empty.absurd({Ev.len(Con{v, rest}) == List.length(&2, Fl.Val, Nil{}) : Nat}, h)
