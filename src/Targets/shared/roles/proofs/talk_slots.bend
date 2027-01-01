# roles: what the slots of a role have, after one of them is written or free
# ==========================================================================
#
# The table of talk_held.bend after put, free and trim (slots_run.bend, slots_free.bend), and what this does to the cells.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as Ub
import ../../../../Compiler/Names/proof.bend as Np
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../Pair/body.bend as B
import ../../../Pair/role.bend as Pr
import ../cut.bend as Cu
import ../slots.bend as Ss
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./slots_free.bend as Fe
import ./slots_number.bend as Nu
import ./talk_held.bend as H

def X() -> Data:
  Maybe<&2, H.Seen>

def Spots() -> Data:
  List<&2, Gc.Spot>

# The list of what the slots stand for
# ------------------------------------
#
# As in slots_table.bend and slots_free.bend

def Len(xs: H.Seens()) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{_, rest}:
      1n+Len(rest)

def Put(xs: H.Seens(), i: Nat, x: X()) -> H.Seens():
  match xs i:
    case Nil{} 0n:
      [x]
    case Nil{} 1n+p:
      Con{None{}, Put(Nil{}, p, x)}
    case Con{_, rest} 0n:
      Con{x, rest}
    case Con{y, rest} 1n+p:
      Con{y, Put(rest, p, x)}

def len.set(xs: H.Seens(), i: Nat, +x: X(), +le: Gc.Le(1n+i, Len(xs))) -> {Len(Put(xs, i, x)) == Len(xs) : Nat}:
  match xs i le:
    case Nil{} 0n le:
      K.ff({1n == 0n : Nat}, le)
    case Nil{} 1n+(+p) le:
      K.ff({Len(Put(Nil{}, 1n+p, x)) == 0n : Nat}, le)
    case Con{_, _} 0n _:
      {==}
    case Con{_, +rest} 1n+(+p) +le:
      Equal.cong(Nat, Nat, n => 1n+n, Len(Put(rest, p, x)), Len(rest), len.set(rest, p, x, le))

def at.past(xs: H.Seens(), i: Nat, +le: Gc.Le(Len(xs), i)) -> {H.Seens.at(xs, i) == None{} : X()}:
  match xs i le:
    case Nil{} _ _:
      {==}
    case Con{+y, _} 0n le:
      K.ff({y == None{} : X()}, le)
    case Con{_, +rest} 1n+(+p) +le:
      at.past(rest, p, le)

def Pick(b: Bool, x: X(), y: X()) -> X():
  match b:
    case True{}:
      x
    case False{}:
      y

def at.set(xs: H.Seens(), i: Nat, +x: X(), j: Nat) -> {H.Seens.at(Put(xs, i, x), j) == Pick(Nat.is_eq(i, j), x, H.Seens.at(xs, j)) : X()}:
  match xs i j:
    case Nil{} 0n 0n:
      {==}
    case Nil{} 0n 1n+_:
      {==}
    case Nil{} 1n+_ 0n:
      {==}
    case Nil{} 1n+(+p) 1n+(+q):
      at.set(Nil{}, p, x, q)
    case Con{_, _} 0n 0n:
      {==}
    case Con{_, _} 0n 1n+_:
      {==}
    case Con{_, _} 1n+_ 0n:
      {==}
    case Con{_, +rest} 1n+(+p) 1n+(+q):
      at.set(rest, p, x, q)

def Take(n: Nat, xs: H.Seens()) -> H.Seens():
  match n xs:
    case 0n _:
      Nil{}
    case 1n+_ Nil{}:
      Nil{}
    case 1n+p Con{x, rest}:
      Con{x, Take(p, rest)}

def Cut.or(x: X(), a: H.Seens(), b: H.Seens()) -> H.Seens():
  match x:
    case None{}:
      a
    case Some{_}:
      b

def Cut(n: Nat, +xs: H.Seens()) -> H.Seens():
  match n:
    case 0n:
      Nil{}
    case 1n+(+p):
      Cut.or(H.Seens.at(xs, p), Cut(p, xs), Take(1n+p, xs))

def take.len(n: Nat, xs: H.Seens(), +le: Gc.Le(n, Len(xs))) -> {Len(Take(n, xs)) == n : Nat}:
  match n xs le:
    case 0n _ _:
      {==}
    case 1n+(+p) Nil{} le:
      K.ff({0n == 1n+p : Nat}, le)
    case 1n+(+p) Con{_, +rest} +le:
      Equal.cong(Nat, Nat, k => 1n+k, Len(Take(p, rest)), p, take.len(p, rest, le))

def take.all(xs: H.Seens()) -> {Take(Len(xs), xs) == xs : H.Seens()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(H.Seens(), H.Seens(), r => Con{x, r}, Take(Len(rest), rest), rest, take.all(rest))

def take.free(p: Nat, xs: H.Seens(), j: Nat, +e: {H.Seens.at(xs, p) == None{} : X()}) -> {H.Seens.at(Take(p, xs), j) == H.Seens.at(Take(1n+p, xs), j) : X()}:
  match p xs j:
    case 0n Nil{} _:
      {==}
    case 0n Con{+x, _} 0n:
      Equal.sym(X(), x, None{}, e)
    case 0n Con{_, _} 1n+_:
      {==}
    case 1n+_ Nil{} _:
      {==}
    case 1n+_ Con{_, _} 0n:
      {==}
    case 1n+(+q) Con{_, +rest} 1n+(+i):
      take.free(q, rest, i, e)

def cut.if(x: X(), +p: Nat, +xs: H.Seens(), +j: Nat, +e: {H.Seens.at(xs, p) == x : X()}, next: {H.Seens.at(Cut(p, xs), j) == H.Seens.at(Take(p, xs), j) : X()}) ->
  {H.Seens.at(Cut.or(x, Cut(p, xs), Take(1n+p, xs)), j) == H.Seens.at(Take(1n+p, xs), j) : X()}:
  match x:
    case None{}:
      Equal.trans(X(), H.Seens.at(Cut(p, xs), j), H.Seens.at(Take(p, xs), j), H.Seens.at(Take(1n+p, xs), j), next, take.free(p, xs, j, e))
    case Some{_}:
      {==}

def at.cut(n: Nat, +xs: H.Seens(), +j: Nat) -> {H.Seens.at(Cut(n, xs), j) == H.Seens.at(Take(n, xs), j) : X()}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      cut.if(H.Seens.at(xs, p), p, xs, j, {==}, at.cut(p, xs, j))

def at.trim(+xs: H.Seens(), +j: Nat) -> {H.Seens.at(Cut(Len(xs), xs), j) == H.Seens.at(xs, j) : X()}:
  %take.all(xs) : {H.Seens.at(Cut(Len(xs), xs), j) == H.Seens.at(_, j) : X()}
  at.cut(Len(xs), xs, j)

def Free(b: Bool, +xs: H.Seens(), +i: Nat) -> H.Seens():
  match b:
    case True{}:
      Cut(Len(xs), Put(xs, i, None{}))
    case False{}:
      xs

def past.free(+xs: H.Seens(), +i: Nat, +j: Nat, b: Bool, +e: {Nat.is_eq(i, j) == b : Bool}, +le: Gc.Le(Len(xs), i)) -> {H.Seens.at(xs, j) == Pick(b, None{}, H.Seens.at(xs, j)) : X()}:
  match b:
    case True{}:
      %K.eq.nat(i, j, e) : {H.Seens.at(xs, _) == None{} : X()}
      at.past(xs, i, le)
    case False{}:
      {==}

def at.free(t: Bool, +xs: H.Seens(), +i: Nat, +j: Nat, +lt: {Nat.is_lt(i, Len(xs)) == t : Bool}) -> {H.Seens.at(Free(t, xs, i), j) == Pick(Nat.is_eq(i, j), None{}, H.Seens.at(xs, j)) : X()}:
  match t:
    case True{}:
      +n = Len(xs)
      +ys = {Put(xs, i, None{}) : H.Seens()}
      %len.set(xs, i, None{}, K.lt.le(i, n, lt)) : {H.Seens.at(Cut(_, ys), j) == Pick(Nat.is_eq(i, j), None{}, H.Seens.at(xs, j)) : X()}
      Equal.trans(X(), H.Seens.at(Cut(Len(ys), ys), j), H.Seens.at(ys, j), Pick(Nat.is_eq(i, j), None{}, H.Seens.at(xs, j)), at.trim(ys, j), at.set(xs, i, None{}, j))
    case False{}:
      past.free(xs, i, j, Nat.is_eq(i, j), {==}, K.lt.not(i, Len(xs), lt))

# The words that hold it
# ----------------------

def held.len(ss: H.Seens(), xs: T.Slots(), +m: T.Mem(), +new: Spots(), +old: Spots(), h: H.Seens.held(ss, xs, m, new, old)) -> {T.Len(xs) == Len(ss) : Nat}:
  match ss xs h:
    case Nil{} Nil{} _: {==}
    case Con{+s, +rest} Con{+x, +more} Tuple{_, g}: Equal.cong(Nat, Nat, n => 1n+n, T.Len(more), Len(rest), held.len(rest, more, m, new, old, g))
    case Nil{} Con{+x, +more} h: Empty.absurd({T.Len(Con{x, more}) == Len(Nil{}) : Nat}, h)
    case Con{+s, +rest} Nil{} h: Empty.absurd({T.Len(Nil{}) == Len(Con{s, rest}) : Nat}, h)

# FACT: slot by slot
def held.at(ss: H.Seens(), xs: T.Slots(), i: Nat, +m: T.Mem(), +new: Spots(), +old: Spots(), h: H.Seens.held(ss, xs, m, new, old)) -> H.Seen.held(H.Seens.at(ss, i), T.At(xs, i), m, new, old):
  match ss xs i h:
    case Nil{} Nil{} _ _: Unit{}
    case Con{_, _} Con{_, _} 0n Tuple{h, _}: h
    case Con{_, +rest} Con{_, +more} 1n+(+p) Tuple{_, g}: held.at(rest, more, p, m, new, old, g)
    case Nil{} Con{+x, +more} +i h: Empty.absurd(H.Seen.held(None{}, T.At(Con{x, more}, i), m, new, old), h)
    case Con{+s, +rest} Nil{} +i h: Empty.absurd(H.Seen.held(H.Seens.at(Con{s, rest}, i), None{}, m, new, old), h)

def held.put(ss: H.Seens(), xs: T.Slots(), i: Nat, +s: X(), +x: T.Slot(), +m: T.Mem(), +new: Spots(), +old: Spots(), +hx: H.Seen.held(s, x, m, new, old), h: H.Seens.held(ss, xs, m, new, old)) -> H.Seens.held(Put(ss, i, s), T.Put(xs, i, x), m, new, old):
  match ss xs i h:
    case Nil{} Nil{} 0n _: (hx, Unit{})
    case Nil{} Nil{} 1n+(+p) _: (Unit{}, held.put(Nil{}, Nil{}, p, s, x, m, new, old, hx, Unit{}))
    case Con{_, _} Con{_, _} 0n Tuple{_, g}: (hx, g)
    case Con{_, +rest} Con{_, +more} 1n+(+p) Tuple{h, g}: (h, held.put(rest, more, p, s, x, m, new, old, hx, g))
    case Nil{} Con{+y, +more} +i h: Empty.absurd(H.Seens.held(Put(Nil{}, i, s), T.Put(Con{y, more}, i, x), m, new, old), h)
    case Con{+y, +rest} Nil{} +i h: Empty.absurd(H.Seens.held(Put(Con{y, rest}, i, s), T.Put(Nil{}, i, x), m, new, old), h)

def held.take(n: Nat, ss: H.Seens(), xs: T.Slots(), +m: T.Mem(), +new: Spots(), +old: Spots(), h: H.Seens.held(ss, xs, m, new, old)) -> H.Seens.held(Take(n, ss), Fe.Take(n, xs), m, new, old):
  match n ss xs h:
    case 0n _ _ _: Unit{}
    case 1n+_ Nil{} Nil{} _: Unit{}
    case 1n+(+p) Con{_, +rest} Con{_, +more} Tuple{h, g}: (h, held.take(p, rest, more, m, new, old, g))
    case 1n+(+p) Nil{} Con{+x, +more} h: Empty.absurd(H.Seens.held(Nil{}, Con{x, Fe.Take(p, more)}, m, new, old), h)
    case 1n+(+p) Con{+s, +rest} Nil{} h: Empty.absurd(H.Seens.held(Con{s, Take(p, rest)}, Nil{}, m, new, old), h)

def held.or(s: X(), x: T.Slot(), +a: H.Seens(), +b: H.Seens(), +c: T.Slots(), +d: T.Slots(), +m: T.Mem(), +new: Spots(), +old: Spots(), hx: H.Seen.held(s, x, m, new, old), ha: H.Seens.held(a, c, m, new, old), hb: H.Seens.held(b, d, m, new, old)) ->
  H.Seens.held(Cut.or(s, a, b), Fe.Cut.or(x, c, d), m, new, old):
  match s x hx:
    case None{} None{} _: ha
    case Some{_} Some{_} _: hb
    case None{} Some{_} h: Empty.absurd(H.Seens.held(a, d, m, new, old), h)
    case Some{H.Seen{_, _}} None{} h: Empty.absurd(H.Seens.held(b, c, m, new, old), h)

def held.cut(n: Nat, +ss: H.Seens(), +xs: T.Slots(), +m: T.Mem(), +new: Spots(), +old: Spots(), +h: H.Seens.held(ss, xs, m, new, old)) -> H.Seens.held(Cut(n, ss), Fe.Cut(n, xs), m, new, old):
  match n:
    case 0n: Unit{}
    case 1n+(+p): held.or(H.Seens.at(ss, p), T.At(xs, p), Cut(p, ss), Take(1n+p, ss), Fe.Cut(p, xs), Fe.Take(1n+p, xs), m, new, old, held.at(ss, xs, p, m, new, old, h), held.cut(p, ss, xs, m, new, old, h), held.take(1n+p, ss, xs, m, new, old, h))

def held.free(t: Bool, +ss: H.Seens(), +xs: T.Slots(), +i: Nat, +m: T.Mem(), +new: Spots(), +old: Spots(), +h: H.Seens.held(ss, xs, m, new, old)) -> H.Seens.held(Free(t, ss, i), Fe.Free(t, xs, i), m, new, old):
  match t:
    case True{}:
      %held.len(ss, xs, m, new, old, h) : H.Seens.held(Cut(_, Put(ss, i, None{})), Fe.Cut(T.Len(xs), T.Put(xs, i, None{})), m, new, old)
      held.cut(T.Len(xs), Put(ss, i, None{}), T.Put(xs, i, None{}), m, new, old, held.put(ss, xs, i, None{}, None{}, m, new, old, Unit{}, h))
    case False{}: h

def seen.keep(s: X(), x: T.Slot(), +m: T.Mem(), +new: Spots(), +old: Spots(), +n: T.Mem(), +new2: Spots(), +old2: Spots(), +k: Ah.Keeps(m, new, old, n, new2, old2), h: H.Seen.held(s, x, m, new, old)) -> H.Seen.held(s, x, n, new2, old2):
  match s x h:
    case None{} None{} _: Unit{}
    case Some{H.Seen{+t, +v}} Some{T.Full{+u, +w}} Tuple{e, Tuple{g, h}}: (e, (g, Ah.keep(Re.Tree.of(v), m, new, old, n, new2, old2, k, w, h)))
    case None{} Some{_} h: h
    case Some{H.Seen{_, _}} None{} h: h

# FACT: a write that no cell feels, and a new cell too, leave what the words hold
def held.keep(ss: H.Seens(), xs: T.Slots(), +m: T.Mem(), +new: Spots(), +old: Spots(), +n: T.Mem(), +new2: Spots(), +old2: Spots(), +k: Ah.Keeps(m, new, old, n, new2, old2), h: H.Seens.held(ss, xs, m, new, old)) -> H.Seens.held(ss, xs, n, new2, old2):
  match ss xs h:
    case Nil{} Nil{} _: Unit{}
    case Con{+s, +rest} Con{+x, +more} Tuple{h, g}: (seen.keep(s, x, m, new, old, n, new2, old2, k, h), held.keep(rest, more, m, new, old, n, new2, old2, k, g))
    case Nil{} Con{_, _} h: h
    case Con{_, _} Nil{} h: h

# The values of the free slots
# ----------------------------

def Gap(x: T.Slot(), +m: T.Mem(), +v: Nat) -> Data:
  match x:
    case None{}: {Nt.Mem.get(m, v) == Nt.Wd.nil{} : Nt.Wd}
    case Some{_}: Unit

def gaps.con(x: T.Slot(), +rest: T.Slots(), +m: T.Mem(), +v: Nat, a: Gap(x, m, v), b: H.Gaps(rest, m, 1n+v)) -> H.Gaps(Con{x, rest}, m, v):
  match x a:
    case None{} a: (a, b)
    case Some{_} _: b

def gaps.of(x: T.Slot(), +rest: T.Slots(), +m: T.Mem(), +v: Nat, h: H.Gaps(Con{x, rest}, m, v)) -> Gc.And(Gap(x, m, v), H.Gaps(rest, m, 1n+v)):
  match x h:
    case None{} h: h
    case Some{_} h: (Unit{}, h)

def gap.keep(x: T.Slot(), +m: T.Mem(), +b: Nat, +w: Nt.Wd, +v: Nat, +ne: {Nat.is_eq(b, v) == False{} : Bool}, h: Gap(x, m, v)) -> Gap(x, Nt.Wds.set(m, b, w), v):
  match x h:
    case None{} h: Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Wds.set(m, b, w), v), Nt.Mem.get(m, v), Nt.Wd.nil{}, Me.get.other(m, b, v, w, ne), h)
    case Some{_} _: Unit{}

def gap.new(x: T.Slot(), +m: T.Mem(), +v: Nat) -> Gap(x, Nt.Wds.set(m, v, T.Slot.value(x)), v):
  match x:
    case None{}: Me.get.same(m, v, Nt.Wd.nil{})
    case Some{_}: Unit{}

def gaps.keep(xs: T.Slots(), +m: T.Mem(), +b: Nat, +w: Nt.Wd, +v: Nat, +ap: T.Apart(b, T.Len(xs), v), h: H.Gaps(xs, m, v)) -> H.Gaps(xs, Nt.Wds.set(m, b, w), v):
  match xs ap h:
    case Nil{} _ _: Unit{}
    case Con{+x, +rest} +ap +h:
      +g = {gaps.of(x, rest, m, v, h) : Gc.And(Gap(x, m, v), H.Gaps(rest, m, 1n+v))}
      gaps.con(x, rest, Nt.Wds.set(m, b, w), v, gap.keep(x, m, b, w, v, T.apart.first(b, T.Len(rest), v, ap), L.fst(Gap(x, m, v), H.Gaps(rest, m, 1n+v), g)), gaps.keep(rest, m, b, w, 1n+v, T.apart.next(b, T.Len(rest), v, ap), L.snd(Gap(x, m, v), H.Gaps(rest, m, 1n+v), g)))

def gaps.set(xs: T.Slots(), i: Nat, +x: T.Slot(), +m: T.Mem(), +v: Nat, +le: Gc.Le(i, T.Len(xs)), h: H.Gaps(xs, m, v)) -> H.Gaps(T.Put(xs, i, x), Nt.Wds.set(m, Nat.add(i, v), T.Slot.value(x)), v):
  match xs i le h:
    case Nil{} 0n _ _: gaps.con(x, Nil{}, Nt.Wds.set(m, v, T.Slot.value(x)), v, gap.new(x, m, v), Unit{})
    case Nil{} 1n+(+p) le _: K.ff(H.Gaps(T.Put(Nil{}, 1n+p, x), Nt.Wds.set(m, Nat.add(1n+p, v), T.Slot.value(x)), v), le)
    case Con{+y, +rest} 0n _ +h:
      gaps.con(x, rest, Nt.Wds.set(m, v, T.Slot.value(x)), v, gap.new(x, m, v), gaps.keep(rest, m, v, T.Slot.value(x), 1n+v, Inl{K.le.refl(1n+v)}, L.snd(Gap(y, m, v), H.Gaps(rest, m, 1n+v), gaps.of(y, rest, m, v, h))))
    case Con{+y, +rest} 1n+(+p) +le +h:
      +g = {gaps.of(y, rest, m, v, h) : Gc.And(Gap(y, m, v), H.Gaps(rest, m, 1n+v))}
      +k = {1n+Nat.add(p, v) : Nat}
      gaps.con(y, T.Put(rest, p, x), Nt.Wds.set(m, k, T.Slot.value(x)), v, gap.keep(y, m, k, T.Slot.value(x), v, Me.ne.gt(k, v, L.lin([p, v], L.P{L.C{1n}, L.V{1n}}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, [], Unit{}, {==})), L.fst(Gap(y, m, v), H.Gaps(rest, m, 1n+v), g)),
        (%K.add.succ(p, v) : H.Gaps(T.Put(rest, p, x), Nt.Wds.set(m, _, T.Slot.value(x)), 1n+v); gaps.set(rest, p, x, m, 1n+v, le, L.snd(Gap(y, m, v), H.Gaps(rest, m, 1n+v), g))))

def gaps.take(n: Nat, xs: T.Slots(), +m: T.Mem(), +v: Nat, h: H.Gaps(xs, m, v)) -> H.Gaps(Fe.Take(n, xs), m, v):
  match n xs h:
    case 0n _ _: Unit{}
    case 1n+_ Nil{} _: Unit{}
    case 1n+(+p) Con{+x, +rest} +h:
      +g = {gaps.of(x, rest, m, v, h) : Gc.And(Gap(x, m, v), H.Gaps(rest, m, 1n+v))}
      gaps.con(x, Fe.Take(p, rest), m, v, L.fst(Gap(x, m, v), H.Gaps(rest, m, 1n+v), g), gaps.take(p, rest, m, 1n+v, L.snd(Gap(x, m, v), H.Gaps(rest, m, 1n+v), g)))

# one slot, whose state is before all values
def gaps.slot(+xs: T.Slots(), +i: Nat, +x: T.Slot(), +m: T.Mem(), +a: Nat, +c: Nat, +hi: Gc.Le(1n+i, c), +le: Gc.Le(i, T.Len(xs)), h: H.Gaps(xs, m, Nat.add(a, c))) -> H.Gaps(T.Put(xs, i, x), R.Slot.mem(m, a, c, i, x), Nat.add(a, c)):
  gaps.set(xs, i, x, Nt.Wds.set(m, Nat.add(i, a), T.Slot.word(x)), Nat.add(a, c), le, gaps.keep(xs, m, Nat.add(i, a), T.Slot.word(x), Nat.add(a, c), Inl{Fe.sep.one(i, a, c, hi)}, h))

def gaps.used(+xs: T.Slots(), +m: T.Mem(), +w: Nt.Wd, +a: Nat, +c: Nat, +lo: Gc.Le(32n, a), h: H.Gaps(xs, m, Nat.add(a, c))) -> H.Gaps(xs, Nt.Wds.set(m, 31n, w), Nat.add(a, c)):
  gaps.keep(xs, m, 31n, w, Nat.add(a, c), Inl{K.le.trans(32n, a, Nat.add(a, c), lo, K.le.add(a, c))}, h)

def gaps.put(k: Nat, +xs: T.Slots(), +m: T.Mem(), +a: Nat, +c: Nat, +i: Nat, +x: T.Slot(), +lo: Gc.Le(32n, a), +hi: Gc.Le(1n+i, c), +far: R.Far(k, T.Len(xs), i), h: H.Gaps(xs, m, Nat.add(a, c))) -> H.Gaps(T.Put(xs, i, x), R.Put.mem(k, m, a, c, T.Len(xs), i, x), Nat.add(a, c)):
  match k far:
    case 0n +far: gaps.slot(xs, i, x, m, a, c, hi, K.le.trans(i, 1n+i, T.Len(xs), L.le.up(1n, i), far), h)
    case 1n+(+j) +far:
      +n = T.Len(xs)
      +ys = {T.Put(xs, n, None{}) : T.Slots()}
      +e = {T.len.next(xs, None{}) : {T.Len(ys) == 1n+n : Nat}}
      +ni = {R.far.le(j, n, i, far) : Gc.Le(n, i)}
      +m2 = {R.Slot.mem(m, a, c, n, None{}) : T.Mem()}
      +m3 = {Nt.Wds.set(m2, 31n, Nt.Wd.num{1n+n}) : T.Mem()}
      %T.set.next(xs, i, x, ni) : H.Gaps(_, R.Put.mem(j, m3, a, c, 1n+n, i, x), Nat.add(a, c))
      %e : H.Gaps(T.Put(ys, i, x), R.Put.mem(j, m3, a, c, _, i, x), Nat.add(a, c))
      gaps.put(j, ys, m3, a, c, i, x, lo, hi, (%Equal.sym(Nat, T.Len(ys), 1n+n, e) : R.Far(j, _, i); R.far.next(j, n, i, far)),
        gaps.used(ys, m2, Nt.Wd.num{1n+n}, a, c, lo, gaps.slot(xs, n, None{}, m, a, c, K.le.trans(1n+n, 1n+i, c, ni, hi), K.le.refl(n), h)))

def gaps.or(x: T.Slot(), +a: T.Slots(), +b: T.Slots(), +m: T.Mem(), +n: T.Mem(), +v: Nat, ha: H.Gaps(a, m, v), hb: H.Gaps(b, n, v)) -> H.Gaps(Fe.Cut.or(x, a, b), Fe.Mem.or(x, m, n), v):
  match x:
    case None{}: ha
    case Some{_}: hb

def gaps.trim(n: Nat, +xs: T.Slots(), +m: T.Mem(), +a: Nat, +c: Nat, +lo: Gc.Le(32n, a), +h: H.Gaps(xs, m, Nat.add(a, c))) -> H.Gaps(Fe.Cut(n, xs), Fe.Trim.mem(n, xs, m), Nat.add(a, c)):
  match n:
    case 0n: Unit{}
    case 1n+(+p):
      gaps.or(T.At(xs, p), Fe.Cut(p, xs), Fe.Take(1n+p, xs), Fe.Trim.mem(p, xs, Nt.Wds.set(m, 31n, Nt.Wd.num{p})), m, Nat.add(a, c), gaps.trim(p, xs, Nt.Wds.set(m, 31n, Nt.Wd.num{p}), a, c, lo, gaps.used(xs, m, Nt.Wd.num{p}, a, c, lo, h)), gaps.take(1n+p, xs, m, Nat.add(a, c), h))

def gaps.free(t: Bool, +xs: T.Slots(), +m: T.Mem(), +a: Nat, +c: Nat, +i: Nat, +lo: Gc.Le(32n, a), +hc: Gc.Le(T.Len(xs), c), +lt: {Nat.is_lt(i, T.Len(xs)) == t : Bool}, h: H.Gaps(xs, m, Nat.add(a, c))) -> H.Gaps(Fe.Free(t, xs, i), Fe.Free.mem(t, xs, m, a, c, i), Nat.add(a, c)):
  match t:
    case True{}:
      +il = {K.lt.le(i, T.Len(xs), lt) : Gc.Le(1n+i, T.Len(xs))}
      gaps.trim(T.Len(xs), T.Put(xs, i, None{}), R.Slot.mem(m, a, c, i, None{}), a, c, lo, gaps.slot(xs, i, None{}, m, a, c, K.le.trans(1n+i, T.Len(xs), c, il, hc), K.le.trans(i, 1n+i, T.Len(xs), L.le.up(1n, i), il), h))
    case False{}: h

# Writes that no cell feels
# -------------------------

# no cell has a word below top
def Low(+new: Spots(), +old: Spots(), +top: Nat) -> Data:
  Gc.And(Hp.Spots.apart(new, 0n, top), Hp.Spots.apart(old, 0n, top))

def apart.one(ps: Spots(), +top: Nat, +b: Nat, +lt: Gc.Le(1n+b, top), h: Hp.Spots.apart(ps, 0n, top)) -> Hp.Spots.apart(ps, b, 1n):
  match ps h:
    case Nil{} _: Unit{}
    case Con{Gc.Spot{+d, +k}, +rest} Tuple{Inl{+h}, g}: (Inl{K.le.trans(1n+b, top, d, lt, (%K.add.zero(top) : Gc.Le(_, d); h))}, apart.one(rest, top, b, lt, g))
    case Con{Gc.Spot{+d, +k}, +rest} Tuple{Inr{+h}, g}: (Inr{K.le.trans(Nat.add(k, d), 0n, b, h, K.le.of_zero(b))}, apart.one(rest, top, b, lt, g))

# FACT: so a word there can be written
def quiet(+m: T.Mem(), +new: Spots(), +old: Spots(), +top: Nat, +b: Nat, +w: Nt.Wd, +lo: Gc.Le(4n, b), +lt: Gc.Le(1n+b, top), h: Low(new, old, top)) -> Ah.Keeps(m, new, old, Nt.Wds.set(m, b, w), new, old):
  match h:
    case Tuple{p, q}: Ah.put(m, new, old, [w], b, lo, apart.one(new, top, b, lt, p), apart.one(old, top, b, lt, q))

def quiet.slot(+m: T.Mem(), +new: Spots(), +old: Spots(), +a: Nat, +c: Nat, +i: Nat, +x: T.Slot(), +lo: Gc.Le(32n, a), +hi: Gc.Le(1n+i, c), +h: Low(new, old, Nat.add(c, Nat.add(a, c)))) -> Ah.Keeps(m, new, old, R.Slot.mem(m, a, c, i, x), new, old):
  +top = Nat.add(c, Nat.add(a, c))
  +s = Nat.add(i, a)
  +v = Nat.add(i, Nat.add(a, c))
  +n = {Nt.Wds.set(m, s, T.Slot.word(x)) : T.Mem()}
  Ah.keeps.trans(m, new, old, n, new, old, Nt.Wds.set(n, v, T.Slot.value(x)), new, old,
    quiet(m, new, old, top, s, T.Slot.word(x), K.le.trans(4n, 32n, s, {==}, R.past.state(i, a, lo)), R.in.state(i, a, c, top, K.le.refl(top), hi), h),
    quiet(n, new, old, top, v, T.Slot.value(x), K.le.trans(4n, 32n, v, {==}, R.past.value(i, a, c, lo)), R.in.value(i, a, c, top, K.le.refl(top), hi), h))

def quiet.used(+m: T.Mem(), +new: Spots(), +old: Spots(), +a: Nat, +c: Nat, +w: Nt.Wd, +lo: Gc.Le(32n, a), +h: Low(new, old, Nat.add(c, Nat.add(a, c)))) -> Ah.Keeps(m, new, old, Nt.Wds.set(m, 31n, w), new, old):
  quiet(m, new, old, Nat.add(c, Nat.add(a, c)), 31n, w, {==}, R.low.end(a, c, Nat.add(c, Nat.add(a, c)), lo, K.le.refl(Nat.add(c, Nat.add(a, c)))), h)

def quiet.put(k: Nat, +m: T.Mem(), +new: Spots(), +old: Spots(), +a: Nat, +c: Nat, +n: Nat, +i: Nat, +x: T.Slot(), +lo: Gc.Le(32n, a), +hi: Gc.Le(1n+i, c), +far: R.Far(k, n, i), +h: Low(new, old, Nat.add(c, Nat.add(a, c)))) -> Ah.Keeps(m, new, old, R.Put.mem(k, m, a, c, n, i, x), new, old):
  match k far:
    case 0n _: quiet.slot(m, new, old, a, c, i, x, lo, hi, h)
    case 1n+(+j) +far:
      +m2 = {R.Slot.mem(m, a, c, n, None{}) : T.Mem()}
      +m3 = {Nt.Wds.set(m2, 31n, Nt.Wd.num{1n+n}) : T.Mem()}
      Ah.keeps.trans(m, new, old, m3, new, old, R.Put.mem(j, m3, a, c, 1n+n, i, x), new, old,
        Ah.keeps.trans(m, new, old, m2, new, old, m3, new, old, quiet.slot(m, new, old, a, c, n, None{}, lo, K.le.trans(1n+n, 1n+i, c, R.far.le(j, n, i, far), hi), h), quiet.used(m2, new, old, a, c, Nt.Wd.num{1n+n}, lo, h)),
        quiet.put(j, m3, new, old, a, c, 1n+n, i, x, lo, hi, R.far.next(j, n, i, far), h))

def quiet.or(x: T.Slot(), +m: T.Mem(), +new: Spots(), +old: Spots(), +a: T.Mem(), p: Ah.Keeps(m, new, old, a, new, old)) -> Ah.Keeps(m, new, old, Fe.Mem.or(x, a, m), new, old):
  match x:
    case None{}: p
    case Some{_}: Ah.keeps.refl(m, new, old)

def quiet.trim(n: Nat, +xs: T.Slots(), +m: T.Mem(), +new: Spots(), +old: Spots(), +a: Nat, +c: Nat, +lo: Gc.Le(32n, a), +h: Low(new, old, Nat.add(c, Nat.add(a, c)))) -> Ah.Keeps(m, new, old, Fe.Trim.mem(n, xs, m), new, old):
  match n:
    case 0n: Ah.keeps.refl(m, new, old)
    case 1n+(+p):
      +m2 = {Nt.Wds.set(m, 31n, Nt.Wd.num{p}) : T.Mem()}
      quiet.or(T.At(xs, p), m, new, old, Fe.Trim.mem(p, xs, m2), Ah.keeps.trans(m, new, old, m2, new, old, Fe.Trim.mem(p, xs, m2), new, old, quiet.used(m, new, old, a, c, Nt.Wd.num{p}, lo, h), quiet.trim(p, xs, m2, new, old, a, c, lo, h)))

def quiet.free(t: Bool, +xs: T.Slots(), +m: T.Mem(), +new: Spots(), +old: Spots(), +a: Nat, +c: Nat, +i: Nat, +lo: Gc.Le(32n, a), +hc: Gc.Le(T.Len(xs), c), +lt: {Nat.is_lt(i, T.Len(xs)) == t : Bool}, +h: Low(new, old, Nat.add(c, Nat.add(a, c)))) ->
  Ah.Keeps(m, new, old, Fe.Free.mem(t, xs, m, a, c, i), new, old):
  match t:
    case True{}:
      +m2 = {R.Slot.mem(m, a, c, i, None{}) : T.Mem()}
      Ah.keeps.trans(m, new, old, m2, new, old, Fe.Trim.mem(T.Len(xs), T.Put(xs, i, None{}), m2), new, old, quiet.slot(m, new, old, a, c, i, None{}, lo, K.le.trans(1n+i, T.Len(xs), c, K.lt.le(i, T.Len(xs), lt), hc), h),
        quiet.trim(T.Len(xs), T.Put(xs, i, None{}), m2, new, old, a, c, lo, h))
    case False{}: Ah.keeps.refl(m, new, old)

def low.fit(+y: Rt.Layout, r: Gc.Regs, +new: Spots(), +old: Spots(), +top: Nat, +ls: Gc.Le(top, Rt.Layout.start(y)), +lo: Gc.Le(top, Rt.Layout.old(y)), h: Gc.Regs.fit(y, r, new, old)) -> Low(new, old, top):
  match r h:
    case Gc.Regs{+hp, _, +from, +to, +tp, _, _, _} Inl{Tuple{_, Tuple{f, Tuple{_, Tuple{g, _}}}}}:
      (Hp.apart.below(new, Rt.Layout.start(y), hp, f, 0n, top, (%Equal.sym(Nat, Nat.add(top, 0n), top, K.add.zero(top)) : Gc.Le(_, Rt.Layout.start(y)); ls)),
        Wr.old.below(from, to, old, Rt.Layout.old(y), tp, g, 0n, top, (%Equal.sym(Nat, Nat.add(top, 0n), top, K.add.zero(top)) : Gc.Le(_, Rt.Layout.old(y)); lo)))
    case Gc.Regs{+hp, _, +from, +to, _, _, _, _} Inr{Tuple{_, Tuple{+e, Tuple{g, _}}}}:
      ((%Equal.sym(Spots(), new, Nil{}, e) : Hp.Spots.apart(_, 0n, top); Unit{}), Wr.old.below(from, to, old, Rt.Layout.old(y), hp, g, 0n, top, (%Equal.sym(Nat, Nat.add(top, 0n), top, K.add.zero(top)) : Gc.Le(_, Rt.Layout.old(y)); lo)))

# FACT: the slots are in front of all cells of the layout of a role
def low.live(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +top: Nat, +ls: Gc.Le(top, Rt.Layout.start(y)), +lo: Gc.Le(top, Rt.Layout.old(y)), live: Hp.Live(y, q, max, r, g, new, old)) -> Low(new, old, top):
  low.fit(y, r, new, old, top, ls, lo, Wr.live.fit(y, q, max, r, g, new, old, live))

# The table
# ---------

# FACT: put
def table.put(+k: Nat, +ss: H.Seens(), +xs: T.Slots(), +m: T.Mem(), +new: Spots(), +old: Spots(), +a: Nat, +c: Nat, +i: Nat, +s: X(), +x: T.Slot(), +lo: Gc.Le(32n, a), +hi: Gc.Le(1n+i, c), +far: R.Far(k, T.Len(xs), i), +low: Low(new, old, Nat.add(c, Nat.add(a, c))),
  +hx: H.Seen.held(s, x, m, new, old), h: H.Table(ss, xs, m, new, old, a, c)) -> H.Table(Put(ss, i, s), T.Put(xs, i, x), R.Put.mem(k, m, a, c, T.Len(xs), i, x), new, old, a, c):
  match h:
    case Tuple{t, Tuple{g, d}}:
      (Fe.put.table(k, xs, m, a, c, i, x, lo, hi, far, t), (gaps.put(k, xs, m, a, c, i, x, lo, hi, far, g),
        held.keep(Put(ss, i, s), T.Put(xs, i, x), m, new, old, R.Put.mem(k, m, a, c, T.Len(xs), i, x), new, old, quiet.put(k, m, new, old, a, c, T.Len(xs), i, x, lo, hi, far, low), held.put(ss, xs, i, s, x, m, new, old, hx, d))))

# FACT: free
def table.free(+t: Bool, +ss: H.Seens(), +xs: T.Slots(), +m: T.Mem(), +new: Spots(), +old: Spots(), +a: Nat, +c: Nat, +i: Nat, +lo: Gc.Le(32n, a), +lt: {Nat.is_lt(i, T.Len(xs)) == t : Bool}, +low: Low(new, old, Nat.add(c, Nat.add(a, c))),
  h: H.Table(ss, xs, m, new, old, a, c)) -> H.Table(Free(t, ss, i), Fe.Free(t, xs, i), Fe.Free.mem(t, xs, m, a, c, i), new, old, a, c):
  match h:
    case Tuple{Tuple{+hu, Tuple{+hc, +hs}}, Tuple{g, +d}}:
      (Fe.free.table(t, xs, m, a, c, i, lo, lt, (hu, (hc, hs))), (gaps.free(t, xs, m, a, c, i, lo, hc, lt, g),
        held.keep(Free(t, ss, i), Fe.Free(t, xs, i), m, new, old, Fe.Free.mem(t, xs, m, a, c, i), new, old, quiet.free(t, xs, m, new, old, a, c, i, lo, hc, lt, low), held.free(t, ss, xs, i, m, new, old, d))))

def apart.few(+b: Nat, +n: Nat, +c: Nat, +s: Nat, +le: Gc.Le(n, c), h: T.Apart(b, c, s)) -> T.Apart(b, n, s):
  match h:
    case Inl{h}: Inl{h}
    case Inr{+h}: Inr{L.lin([n, c, s, b], L.P{L.V{0n}, L.V{2n}}, L.V{3n}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.V{1n}, L.V{2n}}, L.V{3n}}], (le, (h, Unit{})), {==})}

# FACT: any other write past or before the table
def table.set(+ss: H.Seens(), +xs: T.Slots(), +m: T.Mem(), +new: Spots(), +old: Spots(), +a: Nat, +c: Nat, +b: Nat, +w: Nt.Wd, out: Fe.Out(b, a, c), +k: Ah.Keeps(m, new, old, Nt.Wds.set(m, b, w), new, old), h: H.Table(ss, xs, m, new, old, a, c)) ->
  H.Table(ss, xs, Nt.Wds.set(m, b, w), new, old, a, c):
  match out h:
    case Tuple{+ne, Tuple{+oa, +ob}} Tuple{Tuple{hu, Tuple{+hc, hs}}, Tuple{g, d}}:
      +n = T.Len(xs)
      +ov = {apart.few(b, n, c, Nat.add(a, c), hc, ob) : T.Apart(b, n, Nat.add(a, c))}
      ((Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Wds.set(m, b, w), 31n), Nt.Mem.get(m, 31n), Nt.Wd.num{n}, Me.get.other(m, b, 31n, w, (%Me.eq.flip(31n, b) : {_ == False{} : Bool}; ne)), hu),
          (hc, T.has.keep(xs, m, b, w, a, Nat.add(a, c), apart.few(b, n, c, a, hc, oa), ov, hs))),
        (gaps.keep(xs, m, b, w, Nat.add(a, c), ov, g), held.keep(ss, xs, m, new, old, Nt.Wds.set(m, b, w), new, old, k, d)))

# The cells
# ---------

def twice.odd(x: Nat, y: Nat) -> {Nat.is_eq(Nat.add(x, x), 1n+Nat.add(y, y)) == False{} : Bool}:
  match x y:
    case 0n _: {==}
    case 1n+(+p) 0n: (%Equal.sym(Nat, Nat.add(p, 1n+p), 1n+Nat.add(p, p), K.add.succ(p, p)) : {Nat.is_eq(1n+_, 1n) == False{} : Bool}; {==})
    case 1n+(+p) 1n+(+q):
      %Equal.sym(Nat, Nat.add(p, 1n+p), 1n+Nat.add(p, p), K.add.succ(p, p)) : {Nat.is_eq(1n+_, 2n+Nat.add(q, 1n+q)) == False{} : Bool}
      %Equal.sym(Nat, Nat.add(q, 1n+q), 1n+Nat.add(q, q), K.add.succ(q, q)) : {Nat.is_eq(2n+Nat.add(p, p), 2n+_) == False{} : Bool}
      twice.odd(p, q)

def twice.is(+x: Nat) -> {Nat.mul(2n, x) == Nat.add(x, x) : Nat}:
  Equal.cong(Nat, Nat, k => Nat.add(x, k), Nat.add(x, 0n), x, K.add.zero(x))

# FACT: a ticket and a cell never have the same slot
def even.odd(+t: Nat, +k: U32) -> {Nat.is_eq(Nat.mul(2n, t), Nu.Cell(k)) == False{} : Bool}:
  %Equal.sym(Nat, Nat.mul(2n, t), Nat.add(t, t), twice.is(t)) : {Nat.is_eq(_, Nu.Cell(k)) == False{} : Bool}
  %Equal.sym(Nat, Nat.mul(2n, Nu.Low(k)), Nat.add(Nu.Low(k), Nu.Low(k)), twice.is(Nu.Low(k))) : {Nat.is_eq(Nat.add(t, t), 1n+_) == False{} : Bool}
  twice.odd(t, Nu.Low(k))

def twice.same(x: Nat, y: Nat, h: {Nat.is_eq(Nat.add(x, x), Nat.add(y, y)) == True{} : Bool}) -> {x == y : Nat}:
  match x y h:
    case 0n 0n _: {==}
    case 0n 1n+(+q) h: K.ff({0n == 1n+q : Nat}, h)
    case 1n+(+p) 0n h: K.ff({1n+p == 0n : Nat}, h)
    case 1n+(+p) 1n+(+q) +h:
      Equal.cong(Nat, Nat, n => 1n+n, p, q, twice.same(p, q, (%K.add.succ(q, q) : {Nat.is_eq(1n+Nat.add(p, p), _) == True{} : Bool}; %K.add.succ(p, p) : {Nat.is_eq(_, Nat.add(q, 1n+q)) == True{} : Bool}; h)))

def nat.same(+j: U32, +k: U32, e: {U32.to_nat(j) == U32.to_nat(k) : Nat}) -> {U32.is_eq(j, k) == True{} : Bool}:
  %(Equal.trans(U32, j, U32.from_nat(U32.to_nat(j)), k, Equal.sym(U32, U32.from_nat(U32.to_nat(j)), j, Ub.back(j)), Equal.trans(U32, U32.from_nat(U32.to_nat(j)), U32.from_nat(U32.to_nat(k)), k, Equal.cong(Nat, U32, n => U32.from_nat(n), U32.to_nat(j), U32.to_nat(k), e), Ub.back(k)))) : {U32.is_eq(j, _) == True{} : Bool}
  Np.u32.refl(j)

def low.is(b: Bool, +k: Nat, +e: {Nat.is_lt(k, Nu.Room()) == b : Bool}, +lt: Gc.Le(1n+k, Nu.Room())) -> {Nu.Least(b, k) == k : Nat}:
  match b:
    case True{}: {==}
    case False{}: K.ff({Nu.Room() == k : Nat}, L.lin([k, Nu.Room()], L.C{1n}, L.C{0n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.V{1n}, L.V{0n}}], (lt, (K.lt.not(k, Nu.Room(), e), Unit{})), {==}))

def low.same(b: Bool, +j: Nat, +k: Nat, +e: {Nat.is_lt(j, Nu.Room()) == b : Bool}, +lt: Gc.Le(1n+k, Nu.Room()), h: {k == Nu.Least(b, j) : Nat}) -> {j == k : Nat}:
  match b:
    case True{}: Equal.sym(Nat, k, j, h)
    case False{}: K.ff({j == k : Nat}, (%K.lt.ne(k, k, K.le.lt(k, k, (%Equal.sym(Nat, k, Nu.Room(), h) : Gc.Le(1n+k, _); lt))) : {_ == True{} : Bool}; K.eq.refl(k)))

# FACT: a cell with a slot has it alone
def cell.own(+k: U32, +j: U32, +lt: Gc.Le(1n+U32.to_nat(k), Nu.Room()), +h: {Nat.is_eq(Nu.Cell(k), Nu.Cell(j)) == True{} : Bool}) -> {U32.is_eq(j, k) == True{} : Bool}:
  +e = {twice.same(Nu.Low(k), Nu.Low(j), (%twice.is(Nu.Low(k)) : {Nat.is_eq(_, Nat.add(Nu.Low(j), Nu.Low(j))) == True{} : Bool}; %twice.is(Nu.Low(j)) : {Nat.is_eq(Nat.mul(2n, Nu.Low(k)), _) == True{} : Bool}; h)) : {Nu.Low(k) == Nu.Low(j) : Nat}}
  +nk = U32.to_nat(k)
  nat.same(j, k, low.same(Nat.is_lt(U32.to_nat(j), Nu.Room()), U32.to_nat(j), nk, {==}, lt, (%low.is(Nat.is_lt(nk, Nu.Room()), nk, {==}, lt) : {_ == Nu.Low(j) : Nat}; e)))

# the slots of the cells are the same, or free
def Fewer(got: Pr.Blocks(), +ss: H.Seens(), +tt: H.Seens()) -> Data:
  match got:
    case Nil{}: Unit
    case Con{Pr.Row{+k, _}, rest}: Gc.And(Gc.Alt({H.Seens.at(tt, Nu.Cell(k)) == H.Seens.at(ss, Nu.Cell(k)) : X()}, {H.Seens.at(tt, Nu.Cell(k)) == None{} : X()}), Fewer(rest, ss, tt))

def got.fewer(got: Pr.Blocks(), +cs: List<&2, Cu.Cut>, +ss: H.Seens(), +tt: H.Seens(), f: Fewer(got, ss, tt), h: H.Got.seen(got, cs, ss)) -> H.Got.seen(got, cs, tt):
  match got f h:
    case Nil{} _ _: Unit{}
    case Con{Pr.Row{+k, +x}, +rest} Tuple{Inl{+e}, f} Tuple{h, g}: ((%Equal.sym(X(), H.Seens.at(tt, Nu.Cell(k)), H.Seens.at(ss, Nu.Cell(k)), e) : H.Cell.seen(_, x, cs); h), got.fewer(rest, cs, ss, tt, f, g))
    case Con{Pr.Row{+k, +x}, +rest} Tuple{Inr{+e}, f} Tuple{_, g}: ((%Equal.sym(X(), H.Seens.at(tt, Nu.Cell(k)), None{}, e) : H.Cell.seen(_, x, cs); Unit{}), got.fewer(rest, cs, ss, tt, f, g))

def fewer.if(b: Bool, +s: X(), +y: X(), h: {y == Pick(b, None{}, s) : X()}) -> Gc.Alt({y == s : X()}, {y == None{} : X()}):
  match b:
    case True{}: Inr{h}
    case False{}: Inl{h}

def fewer.free(got: Pr.Blocks(), +t: Bool, +ss: H.Seens(), +i: Nat, +lt: {Nat.is_lt(i, Len(ss)) == t : Bool}) -> Fewer(got, ss, Free(t, ss, i)):
  match got:
    case Nil{}: Unit{}
    case Con{Pr.Row{+k, _}, +rest}: (fewer.if(Nat.is_eq(i, Nu.Cell(k)), H.Seens.at(ss, Nu.Cell(k)), H.Seens.at(Free(t, ss, i), Nu.Cell(k)), at.free(t, ss, i, Nu.Cell(k), lt)), fewer.free(rest, t, ss, i, lt))

# FACT: a slot that is free takes nothing away from the others
def got.free(+got: Pr.Blocks(), +cs: List<&2, Cu.Cut>, +t: Bool, +ss: H.Seens(), +i: Nat, +lt: {Nat.is_lt(i, Len(ss)) == t : Bool}, h: H.Got.seen(got, cs, ss)) -> H.Got.seen(got, cs, Free(t, ss, i)):
  got.fewer(got, cs, ss, Free(t, ss, i), fewer.free(got, t, ss, i, lt), h)

def fewer.ticket(got: Pr.Blocks(), +ss: H.Seens(), +t: Nat, +s: X()) -> Fewer(got, ss, Put(ss, Nat.mul(2n, t), s)):
  match got:
    case Nil{}: Unit{}
    case Con{Pr.Row{+k, _}, +rest}:
      +i = Nat.mul(2n, t)
      (Inl{(%even.odd(t, k) : {H.Seens.at(Put(ss, i, s), Nu.Cell(k)) == Pick(_, s, H.Seens.at(ss, Nu.Cell(k))) : X()}; at.set(ss, i, s, Nu.Cell(k)))}, fewer.ticket(rest, ss, t, s))

# FACT: the slot of a ticket, Nu.Ticket(t) too, has nothing to do with the cells
def got.ticket(+got: Pr.Blocks(), +cs: List<&2, Cu.Cut>, +ss: H.Seens(), +t: Nat, +s: X(), h: H.Got.seen(got, cs, ss)) -> H.Got.seen(got, cs, Put(ss, Nat.mul(2n, t), s)):
  got.fewer(got, cs, ss, Put(ss, Nat.mul(2n, t), s), fewer.ticket(got, ss, t, s), h)

def row.unless(b: Bool, +k: U32, +x: B.Item, +rest: Pr.Blocks(), +cs: List<&2, Cu.Cut>, +ss: H.Seens(), h: H.Cell.seen(H.Seens.at(ss, Nu.Cell(k)), x, cs), g: H.Got.seen(rest, cs, ss)) -> H.Got.seen(Pr.Row.unless(B.Item, b, Pr.Row{k, x}, rest), cs, ss):
  match b:
    case True{}: g
    case False{}: (h, g)

# FACT: with a cell less
def got.del(got: Pr.Blocks(), +cs: List<&2, Cu.Cut>, +ss: H.Seens(), +k: U32, h: H.Got.seen(got, cs, ss)) -> H.Got.seen(Pr.Table.del(~B.Item, got, k), cs, ss):
  match got h:
    case Nil{} _: Unit{}
    case Con{Pr.Row{+j, +x}, +rest} Tuple{h, g}: row.unless(U32.is_eq(j, k), j, x, Pr.Table.del(~B.Item, rest, k), cs, ss, h, got.del(rest, cs, ss, k, g))

# FACT: and with those of ks less
def got.cut(ks: List<&2, U32>, +got: Pr.Blocks(), +cs: List<&2, Cu.Cut>, +ss: H.Seens(), +h: H.Got.seen(got, cs, ss)) -> H.Got.seen(Pr.Table.cut(~B.Item, ks, got), cs, ss):
  match ks:
    case Nil{}: h
    case Con{+k, +rest}: got.del(Pr.Table.cut(~B.Item, rest, got), cs, ss, k, got.cut(rest, got, cs, ss, h))

def free.at(+t: Bool, +ss: H.Seens(), +i: Nat, +lt: {Nat.is_lt(i, Len(ss)) == t : Bool}) -> {H.Seens.at(Free(t, ss, i), i) == None{} : X()}:
  %K.eq.refl(i) : {H.Seens.at(Free(t, ss, i), i) == Pick(_, None{}, H.Seens.at(ss, i)) : X()}
  at.free(t, ss, i, i, lt)

# FACT: a cell that the role has no value for is one that its slot does not have
def got.lost(+got: Pr.Blocks(), +cs: List<&2, Cu.Cut>, +t: Bool, +ss: H.Seens(), +k: U32, +x: B.Item, +lt: {Nat.is_lt(Nu.Cell(k), Len(ss)) == t : Bool}, h: H.Got.seen(got, cs, ss)) -> H.Got.seen(Pr.Table.put(~B.Item, got, k, x), cs, Free(t, ss, Nu.Cell(k))):
  +tt = {Free(t, ss, Nu.Cell(k)) : H.Seens()}
  ((%Equal.sym(X(), H.Seens.at(tt, Nu.Cell(k)), None{}, free.at(t, ss, Nu.Cell(k), lt)) : H.Cell.seen(_, x, cs); Unit{}), got.del(got, cs, tt, k, got.free(got, cs, t, ss, Nu.Cell(k), lt, h)))

# the slot of j is not that of k, or j is k
def other(b: Bool, +k: U32, +j: U32, +ss: H.Seens(), +s: X(), +lt: Gc.Le(1n+U32.to_nat(k), Nu.Room()), +e: {Nat.is_eq(Nu.Cell(k), Nu.Cell(j)) == b : Bool}, +ne: {U32.is_eq(j, k) == False{} : Bool}) ->
  {H.Seens.at(Put(ss, Nu.Cell(k), s), Nu.Cell(j)) == H.Seens.at(ss, Nu.Cell(j)) : X()}:
  match b:
    case True{}: K.ff({H.Seens.at(Put(ss, Nu.Cell(k), s), Nu.Cell(j)) == H.Seens.at(ss, Nu.Cell(j)) : X()}, (%ne : {_ == True{} : Bool}; cell.own(k, j, lt, e)))
    case False{}:
      %e : {H.Seens.at(Put(ss, Nu.Cell(k), s), Nu.Cell(j)) == Pick(_, s, H.Seens.at(ss, Nu.Cell(j))) : X()}
      at.set(ss, Nu.Cell(k), s, Nu.Cell(j))

def rest.one(b: Bool, +j: U32, +x: B.Item, +rest: Pr.Blocks(), +cs: List<&2, Cu.Cut>, +ss: H.Seens(), +k: U32, +s: X(), +lt: Gc.Le(1n+U32.to_nat(k), Nu.Room()), +e: {U32.is_eq(j, k) == b : Bool}, h: H.Cell.seen(H.Seens.at(ss, Nu.Cell(j)), x, cs), g: H.Got.seen(rest, cs, Put(ss, Nu.Cell(k), s))) ->
  H.Got.seen(Pr.Row.unless(B.Item, b, Pr.Row{j, x}, rest), cs, Put(ss, Nu.Cell(k), s)):
  match b:
    case True{}: g
    case False{}: ((%Equal.sym(X(), H.Seens.at(Put(ss, Nu.Cell(k), s), Nu.Cell(j)), H.Seens.at(ss, Nu.Cell(j)), other(Nat.is_eq(Nu.Cell(k), Nu.Cell(j)), k, j, ss, s, lt, {==}, e)) : H.Cell.seen(_, x, cs); h), g)

def rest.put(got: Pr.Blocks(), +cs: List<&2, Cu.Cut>, +ss: H.Seens(), +k: U32, +s: X(), +lt: Gc.Le(1n+U32.to_nat(k), Nu.Room()), h: H.Got.seen(got, cs, ss)) -> H.Got.seen(Pr.Table.del(~B.Item, got, k), cs, Put(ss, Nu.Cell(k), s)):
  match got h:
    case Nil{} _: Unit{}
    case Con{Pr.Row{+j, +x}, +rest} Tuple{h, g}: rest.one(U32.is_eq(j, k), j, x, Pr.Table.del(~B.Item, rest, k), cs, ss, k, s, lt, {==}, h, rest.put(rest, cs, ss, k, s, lt, g))

def put.at(+ss: H.Seens(), +i: Nat, +s: X()) -> {H.Seens.at(Put(ss, i, s), i) == s : X()}:
  %K.eq.refl(i) : {H.Seens.at(Put(ss, i, s), i) == Pick(_, s, H.Seens.at(ss, i)) : X()}
  at.set(ss, i, s, i)

# FACT: a cell gets a block
def got.put(+got: Pr.Blocks(), +cs: List<&2, Cu.Cut>, +ss: H.Seens(), +k: U32, +x: B.Item, +v: Fl.Val, +lt: Gc.Le(1n+U32.to_nat(k), Nu.Room()), +made: H.Item.made(x, cs, v), h: H.Got.seen(got, cs, ss)) ->
  H.Got.seen(Pr.Table.put(~B.Item, got, k, x), cs, Put(ss, Nu.Cell(k), Some{H.Seen{2n, v}})):
  +s = {Some{H.Seen{2n, v}} : X()}
  ((%Equal.sym(X(), H.Seens.at(Put(ss, Nu.Cell(k), s), Nu.Cell(k)), s, put.at(ss, Nu.Cell(k), s)) : H.Cell.seen(_, x, cs); ({==}, made)), rest.put(got, cs, ss, k, s, lt, h))

def get.if(b: Bool, +j: U32, +y: B.Item, +rest: Pr.Blocks(), +cs: List<&2, Cu.Cut>, +ss: H.Seens(), +k: U32, +x: B.Item, +e: {U32.is_eq(j, k) == b : Bool}, +hit: {Bool.pick(Maybe<&2, B.Item>, b, Some{y}, Pr.Table.get(~B.Item, rest, k)) == Some{x} : Maybe<&2, B.Item>},
  h: H.Cell.seen(H.Seens.at(ss, Nu.Cell(j)), y, cs), more: {Pr.Table.get(~B.Item, rest, k) == Some{x} : Maybe<&2, B.Item>} -> H.Cell.seen(H.Seens.at(ss, Nu.Cell(k)), x, cs)) -> H.Cell.seen(H.Seens.at(ss, Nu.Cell(k)), x, cs):
  match b:
    case True{}:
      %Ub.u32.eq(j, k, e) : H.Cell.seen(H.Seens.at(ss, Nu.Cell(_)), x, cs)
      %Equal.cong(Maybe<&2, B.Item>, B.Item, z => Maybe.default(&2, B.Item, z, y), Some{y}, Some{x}, hit) : H.Cell.seen(H.Seens.at(ss, Nu.Cell(j)), _, cs)
      h
    case False{}: more(hit)

# FACT: what the slot of a cell has
def got.at(got: Pr.Blocks(), +cs: List<&2, Cu.Cut>, +ss: H.Seens(), +k: U32, +x: B.Item, +hit: {Pr.Table.get(~B.Item, got, k) == Some{x} : Maybe<&2, B.Item>}, h: H.Got.seen(got, cs, ss)) -> H.Cell.seen(H.Seens.at(ss, Nu.Cell(k)), x, cs):
  match got hit h:
    case Nil{} hit _: K.none.some(B.Item, H.Cell.seen(H.Seens.at(ss, Nu.Cell(k)), x, cs), x, hit)
    case Con{Pr.Row{+j, +y}, +rest} +hit Tuple{h, +g}: get.if(U32.is_eq(j, k), j, y, rest, cs, ss, k, x, {==}, hit, h, e => got.at(rest, cs, ss, k, x, e, g))
