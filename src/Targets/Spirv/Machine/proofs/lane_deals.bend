import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./together.bend as T
import ./together_order.bend as Or
import ./zones.bend as Zo
import ./lane_spots.bend as Sp

# Who may write each word of the memory, and the zones of all lanes from it
# =========================================================================
#
# A deal gives each spot of the memory to one lane, or to nobody. The state changes hands only between two dispatches, so one deal holds for a whole dispatch: when the spots are
# apart, no two lanes meet.

# who: 0 when nobody writes the spot, 1+l when only the lane l may
type Deal is Data:
  Deal{s: Gc.Spot, who: Nat}

def Deals() -> Data:
  List<&2, Deal>

def Spots(ds: Deals()) -> Sp.Spots():
  match ds:
    case Nil{}:
      Nil{}
    case Con{Deal{s, _}, rest}:
      Con{s, Spots(rest)}

def Give(b: Bool, s: Gc.Spot, xs: Sp.Spots()) -> Sp.Spots():
  match b:
    case True{}:
      Con{s, xs}
    case False{}:
      xs

# what k has
def Has(ds: Deals(), +k: Nat) -> Sp.Spots():
  match ds:
    case Nil{}:
      Nil{}
    case Con{Deal{s, who}, rest}:
      Give(Nat.is_eq(who, k), s, Has(rest, k))

# only the first lane has arrays
def Arr(l: Nat, arr: Sp.Spots()) -> Sp.Spots():
  match l:
    case 0n:
      arr
    case 1n+_:
      Nil{}

def Lane.own(+l: Nat, ds: Deals(), arr: Sp.Spots(), +size: Nat) -> Sp.Own:
  Sp.Own{Gc.Spot{Nat.mul(l, size), size}, Sp.Words(Has(ds, 1n+l)), Arr(l, arr)}

# the zones of the lane l. size: how many words a slice has; code: how many the program has
def Lane.zones(+l: Nat, +ds: Deals(), arr: Sp.Spots(), +size: Nat, code: Nat) -> Zo.Zones():
  Sp.Zones(Lane.own(l, ds, arr, size), Sp.Words(Has(ds, 0n)), code)

# those of w lanes from the lane l on
def Lanes.zones(w: Nat, +l: Nat, +ds: Deals(), +arr: Sp.Spots(), +size: Nat, +code: Nat) -> List<&2, Zo.Zones()>:
  match w:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Lane.zones(l, ds, arr, size, code), Lanes.zones(p, 1n+l, ds, arr, size, code)}

# Two owners
# ----------

def give.miss(b: Bool, +s: Gc.Spot, +xs: Sp.Spots(), +x: Gc.Spot, +h: Sp.Yes(Sp.Spot.is_apart(x, s)), +g: Sp.Yes(Sp.Spots.miss(xs, x))) -> Sp.Yes(Sp.Spots.miss(Give(b, s, xs), x)):
  match b:
    case True{}:
      K.and.i(Sp.Spot.is_apart(x, s), Sp.Spots.miss(xs, x), h, g)
    case False{}:
      g

def has.miss(ds: Deals(), +k: Nat, +x: Gc.Spot, +h: Sp.Yes(Sp.Spots.miss(Spots(ds), x))) -> Sp.Yes(Sp.Spots.miss(Has(ds, k), x)):
  match ds:
    case Nil{}:
      {==}
    case Con{Deal{+s, +who}, +rest}:
      give.miss(Nat.is_eq(who, k), s, Has(rest, k), x, K.and.l(Sp.Spot.is_apart(x, s), Sp.Spots.miss(Spots(rest), x), h), has.miss(rest, k, x, K.and.r(Sp.Spot.is_apart(x, s), Sp.Spots.miss(Spots(rest), x), h)))

def both(a: Bool, b: Bool, +who: Nat, +j: Nat, +k: Nat, ea: {Nat.is_eq(who, j) == a : Bool}, eb: {Nat.is_eq(who, k) == b : Bool}, ne: {Nat.is_eq(j, k) == False{} : Bool}, +s: Gc.Spot, +xs: Sp.Spots(), +ys: Sp.Spots(),
  +hx: Sp.Yes(Sp.Spots.miss(xs, s)), +hy: Sp.Yes(Sp.Spots.miss(ys, s)), +g: Sp.Yes(Sp.Apart(xs, ys))) -> Sp.Yes(Sp.Apart(Give(a, s, xs), Give(b, s, ys))):
  match a b:
    case True{} True{}:
      +e = K.eq.nat(who, j, ea)
      K.ft(Sp.Yes(Sp.Apart(Con{s, xs}, Con{s, ys})), Equal.trans(Bool, True{}, Nat.is_eq(j, k), False{}, Equal.sym(Bool, Nat.is_eq(j, k), True{}, (%e : {Nat.is_eq(_, k) == True{} : Bool}; eb)), ne))
    case True{} False{}:
      K.and.i(Sp.Spots.miss(ys, s), Sp.Apart(xs, ys), hy, g)
    case False{} True{}:
      Sp.add.one(xs, s, ys, hx, g)
    case False{} False{}:
      g

# WHAT TWO OWNERS HAVE IS APART when the spots are
def owners(ds: Deals(), +j: Nat, +k: Nat, +ne: {Nat.is_eq(j, k) == False{} : Bool}, +h: Sp.Yes(Sp.Spots.are_apart(Spots(ds)))) -> Sp.Yes(Sp.Apart(Has(ds, j), Has(ds, k))):
  match ds:
    case Nil{}:
      {==}
    case Con{Deal{+s, +who}, +rest}:
      +m = K.and.l(Sp.Spots.miss(Spots(rest), s), Sp.Spots.are_apart(Spots(rest)), h)
      both(Nat.is_eq(who, j), Nat.is_eq(who, k), who, j, k, {==}, {==}, ne, s, Has(rest, j), Has(rest, k), has.miss(rest, j, s, m), has.miss(rest, k, s, m), owners(rest, j, k, ne, K.and.r(Sp.Spots.miss(Spots(rest), s), Sp.Spots.are_apart(Spots(rest)), h)))

# All lanes
# ---------

# the lane l and each lane from 1+q on
def later(p: Nat, +q: Nat, +l: Nat, +ds: Deals(), +arr: Sp.Spots(), +size: Nat, +code: Nat, +less: Sp.Yes(Nat.is_lt(l, 1n+q)), +le: Sp.Yes(Nat.is_le(Nat.add(Nat.mul(l, size), size), Nat.mul(1n+q, size))), +h: Sp.Yes(Sp.Spots.are_apart(Spots(ds)))) ->
  Zo.All.apart.from(Lane.zones(l, ds, arr, size, code), Lanes.zones(p, 1n+q, ds, arr, size, code)):
  match p:
    case 0n:
      Unit{}
    case 1n++p:
      (Sp.two(Lane.own(l, ds, arr, size), Lane.own(1n+q, ds, arr, size), Sp.Words(Has(ds, 0n)), code,
        (Bo.or.l(Nat.is_le(Nat.add(Nat.mul(l, size), size), Nat.mul(1n+q, size)), Nat.is_le(Nat.add(Nat.mul(1n+q, size), size), Nat.mul(l, size)), le),
          (Sp.words(Has(ds, 1n+l), Has(ds, 2n+q), owners(ds, 1n+l, 2n+q, K.lt.ne(l, 1n+q, less), h)), (Sp.apart.nil(Arr(l, arr)), (Sp.words(Has(ds, 1n+l), Has(ds, 0n), owners(ds, 1n+l, 0n, {==}, h)), Sp.words(Has(ds, 0n), Has(ds, 2n+q), owners(ds, 0n, 2n+q, {==}, h))))))),
       later(p, 1n+q, l, ds, arr, size, code, K.lt.succ(l, 1n+q, less), K.le.trans(Nat.add(Nat.mul(l, size), size), Nat.mul(1n+q, size), Nat.mul(2n+q, size), le, K.le.right(size, Nat.mul(1n+q, size))), h))

# THE ZONES OF ALL LANES ARE APART
def lanes(w: Nat, +l: Nat, +ds: Deals(), +arr: Sp.Spots(), +size: Nat, +code: Nat, +h: Sp.Yes(Sp.Spots.are_apart(Spots(ds)))) -> Zo.All.apart(Lanes.zones(w, l, ds, arr, size, code)):
  match w:
    case 0n:
      Unit{}
    case 1n++p:
      (later(p, l, l, ds, arr, size, code, K.lt.next(l), (%K.add.comm(size, Nat.mul(l, size)) : Sp.Yes(Nat.is_le(_, Nat.mul(1n+l, size))); K.le.refl(Nat.mul(1n+l, size))), h), lanes(p, 1n+l, ds, arr, size, code, h))

# SO LANES THAT STAY IN THEIR ZONES NEVER RACE
def apart(+tss: List<&2, T.Touches()>, +w: Nat, +ds: Deals(), +arr: Sp.Spots(), +size: Nat, +code: Nat, +h: Sp.Yes(Sp.Spots.are_apart(Spots(ds))), in: Zo.All.inside(tss, Lanes.zones(w, 0n, ds, arr, size, code))) -> Or.Apart(tss):
  Zo.apart(tss, Lanes.zones(w, 0n, ds, arr, size, code), in, lanes(w, 0n, ds, arr, size, code, h))

# The premise holds for the words of a real memory: the bottom frame with the word 1 of the arrays, a shown cell and the spaces of two lanes
def holds() -> K.P2(Sp.Yes(Sp.Spots.are_apart(Spots([Deal{Gc.Spot{0n, 1n}, 0n}, Deal{Gc.Spot{1n, 1n}, 1n}, Deal{Gc.Spot{2n, 2n}, 0n}, Deal{Gc.Spot{4n, 5n}, 0n}, Deal{Gc.Spot{9n, 7n}, 2n}, Deal{Gc.Spot{16n, 8n}, 1n}]))),
  {Has([Deal{Gc.Spot{0n, 1n}, 0n}, Deal{Gc.Spot{1n, 1n}, 1n}, Deal{Gc.Spot{2n, 2n}, 0n}, Deal{Gc.Spot{4n, 5n}, 0n}, Deal{Gc.Spot{9n, 7n}, 2n}, Deal{Gc.Spot{16n, 8n}, 1n}], 1n) == [Gc.Spot{1n, 1n}, Gc.Spot{16n, 8n}] : Sp.Spots()}):
  ({==}, {==})
