# roles: a row of commands as the fields that the readers of a role take
# ======================================================================
#
# Pair/role.bend puts names, counts and sizes as fields (Says.bytes). The code reads each field as a U32 (field_spec.bend). A
# name is one; a count and a size are fewer than the bytes of the row, so they are one, too, when the row is not longer
# than a U32 can say (Short).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/u32.bend as U
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../Pair/Model/impl.bend as F
import ../../../Pair/role.bend as Ro
import ./field_spec.bend as S
import ./field_write.bend as W
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/limits.bend as Li
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ./row_bytes.bend as Rb

def Slices() -> Data:
  List<&2, Ro.Slice<S.Bytes()>>

def Says() -> Data:
  List<&2, Ro.Say<S.Bytes()>>

# The row by its fields
# ---------------------

def Count(n: Nat) -> U32:
  U32.from_nat(n)

# the names ns after their count
def List.row(+ns: Rb.Us(), tail: S.Bytes()) -> S.Bytes():
  Rb.Name(Count(List.length(&2, U32, ns)), Rb.Names(ns, tail))

# the bytes bs after their number
def Bytes.row(+bs: S.Bytes(), tail: S.Bytes()) -> S.Bytes():
  Rb.Name(Count(By.len(bs)), S.Plus(bs, tail))

def Slices.row(ss: Slices(), tail: S.Bytes()) -> S.Bytes():
  match ss:
    case Nil{}: tail
    case Con{Ro.Slice{cell, kids, body}, rest}: Rb.Name(cell, List.row(kids, Bytes.row(body, Slices.row(rest, tail))))

def Handle.row(h: Ro.Handle<S.Bytes()>, tail: S.Bytes()) -> S.Bytes():
  match h:
    case Ro.Handle{root, +ss}: Rb.Name(root, Rb.Name(Count(List.length(&2, Ro.Slice<S.Bytes()>, ss)), Slices.row(ss, tail)))

def Say.row(s: Ro.Say<S.Bytes()>, tail: S.Bytes()) -> S.Bytes():
  match s:
    case Ro.Say.begin{i}: Rb.Name(1, Bytes.row(i, tail))
    case Ro.Say.response{r}: Rb.Name(2, Bytes.row(r, tail))
    case Ro.Say.submit{t, h}: Rb.Name(3, Rb.Name(t, Handle.row(h, tail)))
    case Ro.Say.cancel{t}: Rb.Name(4, Rb.Name(t, tail))
    case Ro.Say.local{t}: Rb.Name(6, Rb.Name(t, tail))
    case Ro.Say.value{t, h}: Rb.Name(7, Rb.Name(t, Handle.row(h, tail)))
    case Ro.Say.evict{cells}: Rb.Name(9, List.row(cells, tail))
    case Ro.Say.welcome{True{}}: Rb.Name(11, tail)
    case Ro.Say.welcome{False{}}: Rb.Name(12, tail)

def Says.row(ss: Says()) -> S.Bytes():
  match ss:
    case Nil{}: Rb.Name(0, Nil{})
    case Con{s, rest}: Say.row(s, Says.row(rest))

# Short rows
# ----------

# a U32 can say how long bs is
def Short(+bs: S.Bytes()) -> Data:
  {N.fits(32n, By.len(bs)) == True{} : Bool}

def short.le(+a: Nat, +bs: S.Bytes(), +le: Gc.Le(a, By.len(bs)), +h: Short(bs)) -> {N.fits(32n, a) == True{} : Bool}:
  N.fits.le(32n, a, By.len(bs), le, h)

def Len(+bs: S.Bytes()) -> Nat:
  By.len(bs)

# a field has a byte
def write.some(b: Bool, +n: Nat, +tail: S.Bytes(), -more: Nat -> S.Bytes() -> S.Bytes(), h: Gc.Le(Len(tail), Len(more(Nat.div(n, 128n))(tail)))) -> Gc.Le(1n+Len(tail), Len(F.Field.write(b, n, tail, more))):
  match b:
    case True{}: K.le.refl(1n+Len(tail))
    case False{}: h

def go.some(k: Nat, +n: Nat, +tail: S.Bytes()) -> Gc.Le(1n+Len(tail), Len(F.Field.go(k, n, tail))):
  match k:
    case 0n: K.le.refl(1n+Len(tail))
    case 1n+(+j): write.some(Nat.is_lt(n, 128n), n, tail, m => bs => F.Field.go(j, m, bs), K.le.trans(Len(tail), 1n+Len(tail), Len(F.Field.go(j, Nat.div(n, 128n), tail)), L.le.up(1n, Len(tail)), go.some(j, Nat.div(n, 128n), tail)))

def put.some(+n: Nat, +tail: S.Bytes()) -> Gc.Le(1n+Len(tail), Len(F.Field.put(n, tail))):
  go.some(n, n, tail)

# what follows a put is not longer
def put.le(+n: Nat, +tail: S.Bytes()) -> Gc.Le(Len(tail), Len(F.Field.put(n, tail))):
  K.le.trans(Len(tail), 1n+Len(tail), Len(F.Field.put(n, tail)), L.le.up(1n, Len(tail)), put.some(n, tail))

def put.short(+n: Nat, +tail: S.Bytes(), +h: Short(F.Field.put(n, tail))) -> Short(tail):
  short.le(Len(tail), F.Field.put(n, tail), put.le(n, tail), h)

# Counts
# ------

def count.is(+n: Nat, +tail: S.Bytes(), +f: {N.fits(32n, n) == True{} : Bool}) -> {F.Field.put(n, tail) == Rb.Name(Count(n), tail) : S.Bytes()}:
  +e = {U.to.from(n, f) : {U32.to_nat(Count(n)) == n : Nat}}
  %Equal.sym(Nat, U32.to_nat(Count(n)), n, e) : {F.Field.put(n, tail) == F.Field.put(_, tail) : S.Bytes()}
  {==}

# b is a row of the bytes t after something, and is a, too
def Is(+a: S.Bytes(), +b: S.Bytes(), +t: S.Bytes()) -> Data:
  Gc.And({a == b : S.Bytes()}, Short(t))

def names.is(ns: Rb.Us(), +tail: S.Bytes()) -> {Ro.Names.put(ns, tail) == Rb.Names(ns, tail) : S.Bytes()}:
  match ns:
    case Nil{}: {==}
    case Con{+v, +rest}: Equal.cong(S.Bytes(), S.Bytes(), x => Rb.Name(v, x), Ro.Names.put(rest, tail), Rb.Names(rest, tail), names.is(rest, tail))

def names.le(ns: Rb.Us(), +tail: S.Bytes()) -> Gc.Le(Nat.add(List.length(&2, U32, ns), Len(tail)), Len(Rb.Names(ns, tail))):
  match ns:
    case Nil{}: K.le.refl(Len(tail))
    case Con{+v, +rest}: K.le.trans(1n+Nat.add(List.length(&2, U32, rest), Len(tail)), 1n+Len(Rb.Names(rest, tail)), Len(Rb.Name(v, Rb.Names(rest, tail))), names.le(rest, tail), put.some(U32.to_nat(v), Rb.Names(rest, tail)))

def list.is(+ns: Rb.Us(), +tail: S.Bytes(), +h: Short(Ro.Names.list(ns, tail))) -> Is(Ro.Names.list(ns, tail), List.row(ns, tail), tail):
  +c = List.length(&2, U32, ns)
  +h1 = {(%names.is(ns, tail) : Short(F.Field.put(c, _)); h) : Short(F.Field.put(c, Rb.Names(ns, tail)))}
  +h2 = put.short(c, Rb.Names(ns, tail), h1)
  +l = names.le(ns, tail)
  ((%Equal.sym(S.Bytes(), Ro.Names.put(ns, tail), Rb.Names(ns, tail), names.is(ns, tail)) : {F.Field.put(c, _) == List.row(ns, tail) : S.Bytes()};
    count.is(c, Rb.Names(ns, tail), short.le(c, Rb.Names(ns, tail), K.le.trans(c, Nat.add(c, Len(tail)), Len(Rb.Names(ns, tail)), K.le.add(c, Len(tail)), l), h2))),
    short.le(Len(tail), Rb.Names(ns, tail), K.le.trans(Len(tail), Nat.add(c, Len(tail)), Len(Rb.Names(ns, tail)), L.le.up(c, Len(tail)), l), h2))

def size.is(bs: S.Bytes()) -> {Ro.size(bs) == Len(bs) : Nat}:
  match bs:
    case Nil{}: {==}
    case Con{_, +rest}: Equal.cong(Nat, Nat, n => 1n+n, Ro.size(rest), Len(rest), size.is(rest))

def bytes.is(+bs: S.Bytes(), +tail: S.Bytes(), +h: Short(Ro.Bytes.put(bs, tail))) -> Is(Ro.Bytes.put(bs, tail), Bytes.row(bs, tail), tail):
  +ys = S.Plus(bs, tail)
  +h1 = {(%size.is(bs) : Short(F.Field.put(_, ys)); h) : Short(F.Field.put(Len(bs), ys))}
  +h2 = put.short(Len(bs), ys, h1)
  +e = {K.len.app(Word(8n), bs, tail) : {Len(ys) == Nat.add(Len(bs), Len(tail)) : Nat}}
  ((%Equal.sym(Nat, Ro.size(bs), Len(bs), size.is(bs)) : {F.Field.put(_, ys) == Bytes.row(bs, tail) : S.Bytes()}; count.is(Len(bs), ys, short.le(Len(bs), ys, (%Equal.sym(Nat, Len(ys), Nat.add(Len(bs), Len(tail)), e) : Gc.Le(Len(bs), _); K.le.add(Len(bs), Len(tail))), h2))),
    short.le(Len(tail), ys, (%Equal.sym(Nat, Len(ys), Nat.add(Len(bs), Len(tail)), e) : Gc.Le(Len(tail), _); L.le.up(Len(bs), Len(tail))), h2))

# Slices
# ------

def slices.end(+cell: U32, +kids: Rb.Us(), +body: S.Bytes(), +t0: S.Bytes(), +r0: S.Bytes(), +tail: S.Bytes(), +e2: {Ro.Names.list(kids, Ro.Bytes.put(body, t0)) == List.row(kids, Ro.Bytes.put(body, t0)) : S.Bytes()}, +e1: {Ro.Bytes.put(body, t0) == Bytes.row(body, t0) : S.Bytes()}, h: Is(t0, r0, tail)) ->
  Is(Rb.Name(cell, Ro.Names.list(kids, Ro.Bytes.put(body, t0))), Rb.Name(cell, List.row(kids, Bytes.row(body, r0))), tail):
  (+e0, s) = h
  ((%e0 : {Rb.Name(cell, Ro.Names.list(kids, Ro.Bytes.put(body, t0))) == Rb.Name(cell, List.row(kids, Bytes.row(body, _))) : S.Bytes()}; %e1 : {Rb.Name(cell, Ro.Names.list(kids, Ro.Bytes.put(body, t0))) == Rb.Name(cell, List.row(kids, _)) : S.Bytes()};
    Equal.cong(S.Bytes(), S.Bytes(), x => Rb.Name(cell, x), Ro.Names.list(kids, Ro.Bytes.put(body, t0)), List.row(kids, Ro.Bytes.put(body, t0)), e2)), s)

def slices.body(+cell: U32, +kids: Rb.Us(), +body: S.Bytes(), +t0: S.Bytes(), +r0: S.Bytes(), +tail: S.Bytes(), +e2: {Ro.Names.list(kids, Ro.Bytes.put(body, t0)) == List.row(kids, Ro.Bytes.put(body, t0)) : S.Bytes()}, b: Is(Ro.Bytes.put(body, t0), Bytes.row(body, t0), t0), g: @+s0: Short(t0) -> Is(t0, r0, tail)) ->
  Is(Rb.Name(cell, Ro.Names.list(kids, Ro.Bytes.put(body, t0))), Rb.Name(cell, List.row(kids, Bytes.row(body, r0))), tail):
  (+e1, +s0) = b
  slices.end(cell, kids, body, t0, r0, tail, e2, e1, g(s0))

def slices.of(+cell: U32, +kids: Rb.Us(), +body: S.Bytes(), +t0: S.Bytes(), +r0: S.Bytes(), +tail: S.Bytes(), a: Is(Ro.Names.list(kids, Ro.Bytes.put(body, t0)), List.row(kids, Ro.Bytes.put(body, t0)), Ro.Bytes.put(body, t0)),
  f: @+s1: Short(Ro.Bytes.put(body, t0)) -> Is(Ro.Bytes.put(body, t0), Bytes.row(body, t0), t0), g: @+s0: Short(t0) -> Is(t0, r0, tail)) -> Is(Rb.Name(cell, Ro.Names.list(kids, Ro.Bytes.put(body, t0))), Rb.Name(cell, List.row(kids, Bytes.row(body, r0))), tail):
  (+e2, +s1) = a
  slices.body(cell, kids, body, t0, r0, tail, e2, f(s1), g)

def slices.is(ss: Slices(), +tail: S.Bytes(), +h: Short(Ro.Slices.put(ss, tail))) -> Is(Ro.Slices.put(ss, tail), Slices.row(ss, tail), tail):
  match ss h:
    case Nil{} h1: ({==}, h1)
    case Con{Ro.Slice{+cell, +kids, +body}, +rest} +h1:
      +t0 = Ro.Slices.put(rest, tail)
      +t1 = Ro.Bytes.put(body, t0)
      +t2 = Ro.Names.list(kids, t1)
      slices.of(cell, kids, body, t0, Slices.row(rest, tail), tail, list.is(kids, t1, put.short(U32.to_nat(cell), t2, h1)), +s1 => bytes.is(body, t0, s1), +s0 => slices.is(rest, tail, s0))

# as many bytes as slices, at least
def slices.le(ss: Slices(), +tail: S.Bytes()) -> Gc.Le(Nat.add(List.length(&2, Ro.Slice<S.Bytes()>, ss), Len(tail)), Len(Slices.row(ss, tail))):
  match ss:
    case Nil{}: K.le.refl(Len(tail))
    case Con{Ro.Slice{+cell, +kids, +body}, +rest}:
      +r0 = Slices.row(rest, tail)
      +r1 = Bytes.row(body, r0)
      +r2 = List.row(kids, r1)
      +l1 = {K.le.trans(Len(r0), Len(S.Plus(body, r0)), Len(r1), (%Equal.sym(Nat, Len(S.Plus(body, r0)), Nat.add(Len(body), Len(r0)), K.len.app(Word(8n), body, r0)) : Gc.Le(Len(r0), _); L.le.up(Len(body), Len(r0))), put.le(U32.to_nat(Count(Len(body))), S.Plus(body, r0))) : Gc.Le(Len(r0), Len(r1))}
      +l2 = {K.le.trans(Len(r1), Len(Rb.Names(kids, r1)), Len(r2), K.le.trans(Len(r1), Nat.add(List.length(&2, U32, kids), Len(r1)), Len(Rb.Names(kids, r1)), L.le.up(List.length(&2, U32, kids), Len(r1)), names.le(kids, r1)), put.le(U32.to_nat(Count(List.length(&2, U32, kids))), Rb.Names(kids, r1))) : Gc.Le(Len(r1), Len(r2))}
      K.le.trans(1n+Nat.add(List.length(&2, Ro.Slice<S.Bytes()>, rest), Len(tail)), 1n+Len(r2), Len(Rb.Name(cell, r2)), K.le.trans(Nat.add(List.length(&2, Ro.Slice<S.Bytes()>, rest), Len(tail)), Len(r0), Len(r2), slices.le(rest, tail), K.le.trans(Len(r0), Len(r1), Len(r2), l1, l2)), put.some(U32.to_nat(cell), r2))

def handle.of(+root: U32, +ss: Slices(), +tail: S.Bytes(), +h: Short(Ro.Slices.put(ss, tail)), i: Is(Ro.Slices.put(ss, tail), Slices.row(ss, tail), tail)) -> Is(Ro.Handle.put(Ro.Handle{root, ss}, tail), Handle.row(Ro.Handle{root, ss}, tail), tail):
  (+e, s) = i
  +c = List.length(&2, Ro.Slice<S.Bytes()>, ss)
  +h1 = {(%e : Short(_); h) : Short(Slices.row(ss, tail))}
  +f = short.le(c, Slices.row(ss, tail), K.le.trans(c, Nat.add(c, Len(tail)), Len(Slices.row(ss, tail)), K.le.add(c, Len(tail)), slices.le(ss, tail)), h1)
  ((%e : {Ro.Handle.put(Ro.Handle{root, ss}, tail) == Rb.Name(root, Rb.Name(Count(c), _)) : S.Bytes()}; Equal.cong(S.Bytes(), S.Bytes(), x => Rb.Name(root, x), F.Field.put(c, Ro.Slices.put(ss, tail)), Rb.Name(Count(c), Ro.Slices.put(ss, tail)), count.is(c, Ro.Slices.put(ss, tail), f))), s)

def handle.is(x: Ro.Handle<S.Bytes()>, +tail: S.Bytes(), +h: Short(Ro.Handle.put(x, tail))) -> Is(Ro.Handle.put(x, tail), Handle.row(x, tail), tail):
  match x h:
    case Ro.Handle{+root, +ss} +h1:
      +c = List.length(&2, Ro.Slice<S.Bytes()>, ss)
      +t0 = Ro.Slices.put(ss, tail)
      +h2 = put.short(c, t0, put.short(U32.to_nat(root), F.Field.put(c, t0), h1))
      handle.of(root, ss, tail, h2, slices.is(ss, tail, h2))

# Commands
# --------

# a name in front
def under(+v: U32, +a: S.Bytes(), +b: S.Bytes(), +t: S.Bytes(), h: Is(a, b, t)) -> Is(Rb.Name(v, a), Rb.Name(v, b), t):
  (e, s) = h
  (Equal.cong(S.Bytes(), S.Bytes(), x => Rb.Name(v, x), a, b, e), s)

def say.is(s: Ro.Say<S.Bytes()>, +tail: S.Bytes(), +h: Short(Ro.Say.put(s, tail))) -> Is(Ro.Say.put(s, tail), Say.row(s, tail), tail):
  match s h:
    case Ro.Say.begin{+i} +h1: under(1, Ro.Bytes.put(i, tail), Bytes.row(i, tail), tail, bytes.is(i, tail, put.short(1n, Ro.Bytes.put(i, tail), h1)))
    case Ro.Say.response{+r} +h1: under(2, Ro.Bytes.put(r, tail), Bytes.row(r, tail), tail, bytes.is(r, tail, put.short(2n, Ro.Bytes.put(r, tail), h1)))
    case Ro.Say.submit{+t, +x} +h1: under(3, Rb.Name(t, Ro.Handle.put(x, tail)), Rb.Name(t, Handle.row(x, tail)), tail, under(t, Ro.Handle.put(x, tail), Handle.row(x, tail), tail, handle.is(x, tail, put.short(U32.to_nat(t), Ro.Handle.put(x, tail), put.short(3n, Rb.Name(t, Ro.Handle.put(x, tail)), h1)))))
    case Ro.Say.cancel{+t} +h1: ({==}, put.short(U32.to_nat(t), tail, put.short(4n, Rb.Name(t, tail), h1)))
    case Ro.Say.local{+t} +h1: ({==}, put.short(U32.to_nat(t), tail, put.short(6n, Rb.Name(t, tail), h1)))
    case Ro.Say.value{+t, +x} +h1: under(7, Rb.Name(t, Ro.Handle.put(x, tail)), Rb.Name(t, Handle.row(x, tail)), tail, under(t, Ro.Handle.put(x, tail), Handle.row(x, tail), tail, handle.is(x, tail, put.short(U32.to_nat(t), Ro.Handle.put(x, tail), put.short(7n, Rb.Name(t, Ro.Handle.put(x, tail)), h1)))))
    case Ro.Say.evict{+cells} +h1: under(9, Ro.Names.list(cells, tail), List.row(cells, tail), tail, list.is(cells, tail, put.short(9n, Ro.Names.list(cells, tail), h1)))
    case Ro.Say.welcome{True{}} +h1: ({==}, put.short(11n, tail, h1))
    case Ro.Say.welcome{False{}} +h1: ({==}, put.short(12n, tail, h1))

def says.of(+s: Ro.Say<S.Bytes()>, +t: S.Bytes(), +r: S.Bytes(), h: Is(Ro.Say.put(s, t), Say.row(s, t), t), g: @+x: Short(t) -> {t == r : S.Bytes()}) -> {Ro.Say.put(s, t) == Say.row(s, r) : S.Bytes()}:
  (+e, +x) = h
  %g(x) : {Ro.Say.put(s, t) == Say.row(s, _) : S.Bytes()}
  e

# FACT: a row of commands is its fields
def says.is(ss: Says(), +h: Short(Ro.Says.bytes(ss))) -> {Ro.Says.bytes(ss) == Says.row(ss) : S.Bytes()}:
  match ss h:
    case Nil{} _: {==}
    case Con{+s, +rest} +h1: says.of(s, Ro.Says.bytes(rest), Says.row(rest), say.is(s, Ro.Says.bytes(rest), h1), +x => says.is(rest, x))

# A row in the memory is short
# ----------------------------

def len.fits(n: Nat, +a: Nat, +end: Nat, +c: Ft.Cap(Gc.Pages.most(), end), +two: Gc.Le(2n, a), +le: Gc.Le(Nat.add(Nt.Byte.words(n), a), end)) -> {N.fits(32n, n) == True{} : Bool}:
  match n le:
    case 0n _: {==}
    case 1n+(+k) l: Li.fits(1n+k, W.place.fits(k, a, end, c, two, l))

def room.short(+bs: S.Bytes(), +a: Nat, +end: Nat, +g: Hp.Eng, h: S.Room(bs, a, end, g)) -> Short(bs):
  (_, (+c, (+two, +le))) = h
  len.fits(Len(bs), a, end, c, two, le)

# FACT: so the row that a step gets is its fields
def says.row(+ss: Says(), +a: Nat, +end: Nat, +g: Hp.Eng, +h: S.Room(Ro.Says.bytes(ss), a, end, g)) -> {Ro.Says.bytes(ss) == Says.row(ss) : S.Bytes()}:
  says.is(ss, room.short(Ro.Says.bytes(ss), a, end, g, h))
