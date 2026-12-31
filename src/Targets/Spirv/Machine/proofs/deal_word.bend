import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./together.bend as T
import ./zones.bend as Zo
import ./deals.bend as D
import ./control.bend as C
import ./cuts.bend as Cu
import ./dispatch_deal.bend as Dd
import ./together_seq.bend as Sq

# Nobody writes the word 1 of control
# ===================================
#
# The word 1 says which module the host runs next. In the deal of a dispatch (./dispatch_deal.bend) it belongs to nobody. So lanes that stay in their deal, one after the other, keep it (still of ./together_seq.bend).

def Module() -> T.Touch:
  T.Touch{True{}, 0, 1}

# the zones have no write of it
def Not(+zs: Zo.Zones()) -> Data:
  {Zo.Zones.have(zs, Module()) == False{} : Bool}

def or.no(a: Bool, +b: Bool, h: {a == False{} : Bool}, g: {b == False{} : Bool}) -> {(a || b) == False{} : Bool}:
  match a h:
    case False{} _:
      g
    case True{} e:
      e

def give(m: Bool, f: Bool, +d: D.Deal, +xs: Zo.Zones(), +h: {Zo.Zone.has(D.Deal.zone(d, True{}), Module()) == False{} : Bool}, +r: {Zo.Zone.has(D.Deal.zone(d, False{}), Module()) == False{} : Bool}, +g: Not(xs)) -> Not(D.Give(m, f, d, xs)):
  match m f:
    case True{} _:
      or.no(Zo.Zone.has(D.Deal.zone(d, True{}), Module()), Zo.Zones.have(xs, Module()), h, g)
    case False{} True{}:
      or.no(Zo.Zone.has(D.Deal.zone(d, False{}), Module()), Zo.Zones.have(xs, Module()), r, g)
    case False{} False{}:
      g

def later(q: Bool, +c: Nat, +n: Nat, w: Bool, +who: Nat, +e: {Nat.is_le(c, 1n) == q : Bool}, h: Sq.Yes(Nat.is_lt(1n, c))) -> {Zo.Zone.has(D.Deal.zone(D.Deal{0, c, n, who}, w), Module()) == False{} : Bool}:
  match q w:
    case True{} _:
      K.ff(({Zo.Zone.has(D.Deal.zone(D.Deal{0, c, n, who}, w), Module()) == False{} : Bool}), K.lt.le.lt(1n, c, 1n, h, e))
    case False{} True{}:
      %Equal.sym(Bool, Nat.is_le(c, 1n), False{}, e) : {(_ && Nat.is_lt(1n, Nat.add(c, n))) == False{} : Bool}
      {==}
    case False{} False{}:
      {==}

# LEMMA: a row that begins behind the word, and then ys
def row(ps: C.Parts(), +c: Nat, +l: Nat, +ys: D.Deals(), +h: Sq.Yes(Nat.is_lt(1n, c)), +g: Not(D.Zones(l, ys))) -> Not(D.Zones(l, List.append(&2, D.Deal, C.Row(ps, 0, c), ys))):
  match ps:
    case Nil{}:
      g
    case Con{C.Part{+n, +who}, +rest}:
      give(Nat.is_eq(who, 1n+l), Nat.is_eq(who, 0n), D.Deal{0, c, n, who}, D.Zones(l, List.append(&2, D.Deal, C.Row(rest, 0, Nat.add(c, n)), ys)), later(Nat.is_le(c, 1n), c, n, True{}, who, {==}, h), later(Nat.is_le(c, 1n), c, n, False{}, who, {==}, h),
        row(rest, Nat.add(c, n), l, ys, K.lt.add(1n, c, n, h), g))

def aside(+b: U32, +c: Nat, +n: Nat, +w: Bool, +who: Nat, h: {U32.is_eq(0, b) == False{} : Bool}) -> {Zo.Zone.has(D.Deal.zone(D.Deal{b, c, n, who}, w), Module()) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(0, b), False{}, h) : {(_ && ((Bool.not(True{}) || w) && (Nat.is_le(c, 1n) && Nat.is_lt(1n, Nat.add(c, n))))) == False{} : Bool}
  {==}

# LEMMA: and a row of another buffer
def beside(ps: C.Parts(), +b: U32, +c: Nat, +l: Nat, +ys: D.Deals(), +h: {U32.is_eq(0, b) == False{} : Bool}, +g: Not(D.Zones(l, ys))) -> Not(D.Zones(l, List.append(&2, D.Deal, C.Row(ps, b, c), ys))):
  match ps:
    case Nil{}:
      g
    case Con{C.Part{+n, +who}, +rest}:
      give(Nat.is_eq(who, 1n+l), Nat.is_eq(who, 0n), D.Deal{b, c, n, who}, D.Zones(l, List.append(&2, D.Deal, C.Row(rest, b, Nat.add(c, n)), ys)), aside(b, c, n, True{}, who, h), aside(b, c, n, False{}, who, h), beside(rest, b, Nat.add(c, n), l, ys, h, g))

def mem(xs: Dd.Places(), +l: Nat) -> Not(D.Zones(l, Cu.Dealt(Dd.Mem(xs)))):
  match xs:
    case Nil{}:
      {==}
    case Con{Dd.Place{Gc.Spot{+a, _}, +ps}, +rest}:
      beside(ps, 1, Nat.double(a), l, Cu.Dealt(Dd.Mem(rest)), {==}, mem(rest, l))

# the parts of control behind its first three words
def Behind(+two: Nat, +b: Bool, +w: U32) -> C.Parts():
  Con{C.Part{Nat.add(125n, Nat.mul(32n, two)), 1n}, C.And(C.And(C.Links(0n, b, w), C.Slices(63n, 1n, two, b, w)), C.Counts(64n, 0n))}

def front(+l: Nat, +ys: D.Deals(), +g: Not(D.Zones(l, ys))) -> Not(D.Zones(l, Con{D.Deal{0, 0n, 1n, 1n}, Con{D.Deal{0, 1n, 2n, 0n}, ys}})):
  give(Nat.is_eq(1n, 1n+l), False{}, D.Deal{0, 0n, 1n, 1n}, D.Zones(l, Con{D.Deal{0, 1n, 2n, 0n}, ys}), {==}, {==}, g)

# LAW: in the deal of a dispatch no lane has a write of the word 1
def lane(+l: Nat, +two: Nat, +b: Bool, +w: U32, +code: Nat, +arr: Nat, +xs: Dd.Places()) -> Not(D.Zones(l, Cu.Dealt(Dd.Cuts(two, b, w, code, arr, xs)))):
  front(l, List.append(&2, D.Deal, C.Row(Behind(two, b, w), 0, 3n), Cu.Dealt(Con{Cu.Cut{3, 0n, [C.Part{code, 0n}]}, Con{Cu.Cut{2, 0n, [C.Part{arr, 1n}]}, Dd.Mem(xs)}})),
    row(Behind(two, b, w), 3n, l, Cu.Dealt(Con{Cu.Cut{3, 0n, [C.Part{code, 0n}]}, Con{Cu.Cut{2, 0n, [C.Part{arr, 1n}]}, Dd.Mem(xs)}}), {==},
      beside([C.Part{code, 0n}], 3, 0n, l, Cu.Dealt(Con{Cu.Cut{2, 0n, [C.Part{arr, 1n}]}, Dd.Mem(xs)}), {==}, beside([C.Part{arr, 1n}], 2, 0n, l, Cu.Dealt(Dd.Mem(xs)), {==}, mem(xs, l)))))

# LAW: so nobody has one
def lanes(n: Nat, +l: Nat, +two: Nat, +b: Bool, +w: U32, +code: Nat, +arr: Nat, +xs: Dd.Places()) -> Sq.Nobody(n, l, Cu.Dealt(Dd.Cuts(two, b, w, code, arr, xs)), 0, 1):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      (lane(l, two, b, w, code, arr, xs), lanes(p, 1n+l, two, b, w, code, arr, xs))
