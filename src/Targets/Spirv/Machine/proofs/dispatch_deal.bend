import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./together.bend as T
import ./together_order.bend as Or
import ./zones.bend as Zo
import ./deals.bend as D
import ./control.bend as C
import ./cuts.bend as Cu
import ./lane_spots.bend as Sp

# The deal of a dispatch
# ======================
#
# All buffers in one list: control with its slices, the program, the arrays, and the places of the memory with who has each part of them. The state says that the places of the memory are
# apart (S.Cells.fine of ../../Build/proofs/lanes_state.bend); the rest is apart by its form. So no two lanes race that stay in what the deal gives them.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# a place of the memory, in words of 64 bits, and its parts, in words of 32 bits
type Place is Data:
  Place{s: Gc.Spot, ps: C.Parts()}

def Places() -> Data:
  List<&2, Place>

def Spots(xs: Places()) -> Sp.Spots():
  match xs:
    case Nil{}:
      Nil{}
    case Con{Place{s, _}, rest}:
      Con{s, Spots(rest)}

# the parts of each place are as long as the place
def Full(xs: Places()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{Place{Gc.Spot{_, n}, ps}, rest}:
      K.P2({C.Len(ps) == Nat.double(n) : Nat}, Full(rest))

def Mem(xs: Places()) -> Cu.Cuts():
  match xs:
    case Nil{}:
      Nil{}
    case Con{Place{Gc.Spot{a, _}, ps}, rest}:
      Con{Cu.Cut{1, Nat.double(a), ps}, Mem(rest)}

# w: how many lanes the dispatch has; b: the bank that it reads; code, arr: the words of the program and of the arrays
def Cuts(+two: Nat, +b: Bool, +w: U32, code: Nat, arr: Nat, xs: Places()) -> Cu.Cuts():
  Con{Cu.Cut{0, 0n, C.Control(two, b, w)}, Con{Cu.Cut{3, 0n, [C.Part{code, 0n}]}, Con{Cu.Cut{2, 0n, [C.Part{arr, 1n}]}, Mem(xs)}}}

# The memory
# ----------

# a place as a run
def Run(s: Gc.Spot) -> D.Deal:
  match s:
    case Gc.Spot{a, n}:
      D.Deal{1, Nat.double(a), Nat.double(n), 0n}

def Runs(xs: Sp.Spots()) -> D.Deals():
  match xs:
    case Nil{}:
      Nil{}
    case Con{s, rest}:
      Con{Run(s), Runs(rest)}

def runs.are(xs: Places(), h: Full(xs)) -> {Cu.Places(Mem(xs)) == Runs(Spots(xs)) : D.Deals()}:
  match xs h:
    case Nil{} _:
      {==}
    case Con{Place{Gc.Spot{+a, +n}, +ps}, +rest} Tuple{h1, h2}:
      %Equal.sym(Nat, C.Len(ps), Nat.double(n), h1) : {Con{D.Deal{1, Nat.double(a), _, 0n}, Cu.Places(Mem(rest))} == Con{D.Deal{1, Nat.double(a), Nat.double(n), 0n}, Runs(Spots(rest))} : D.Deals()}
      Equal.cong(D.Deals(), D.Deals(), z => Con{D.Deal{1, Nat.double(a), Nat.double(n), 0n}, z}, Cu.Places(Mem(rest)), Runs(Spots(rest)), runs.are(rest, h2))

def pair(x: Gc.Spot, y: Gc.Spot, h: Yes(Sp.Spot.is_apart(x, y))) -> Yes(Cu.Apart(Run(x), Run(y))):
  match x y:
    case Gc.Spot{+a, +n} Gc.Spot{+c, +k}:
      Bo.or.r(Bool.not(U32.is_eq(1, 1)), Nat.is_le(Nat.add(Nat.double(a), Nat.double(n)), Nat.double(c)) || Nat.is_le(Nat.add(Nat.double(c), Nat.double(k)), Nat.double(a)), Sp.twice(Gc.Spot{a, n}, Gc.Spot{c, k}, h))

def misses(xs: Sp.Spots(), +x: Gc.Spot, +h: Yes(Sp.Spots.miss(xs, x))) -> Yes(D.Deal.miss(Run(x), Runs(xs))):
  match xs:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      K.and.i(Cu.Apart(Run(x), Run(y)), D.Deal.miss(Run(x), Runs(rest)), pair(x, y, K.and.l(Sp.Spot.is_apart(x, y), Sp.Spots.miss(rest, x), h)), misses(rest, x, K.and.r(Sp.Spot.is_apart(x, y), Sp.Spots.miss(rest, x), h)))

def runs.fine(xs: Sp.Spots(), +h: Yes(Sp.Spots.are_apart(xs))) -> Yes(D.Deals.fine(Runs(xs))):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      K.and.i(D.Deal.miss(Run(x), Runs(rest)), D.Deals.fine(Runs(rest)), misses(rest, x, K.and.l(Sp.Spots.miss(rest, x), Sp.Spots.are_apart(rest), h)), runs.fine(rest, K.and.r(Sp.Spots.miss(rest, x), Sp.Spots.are_apart(rest), h)))

# a run of another buffer misses the memory
def aside(xs: Sp.Spots(), +c: U32, +a: Nat, +n: Nat, +h: Yes(Bool.not(U32.is_eq(c, 1)))) -> Yes(D.Deal.miss(D.Deal{c, a, n, 0n}, Runs(xs))):
  match xs:
    case Nil{}:
      {==}
    case Con{Gc.Spot{+d, +k}, +rest}:
      K.and.i(Cu.Apart(D.Deal{c, a, n, 0n}, Run(Gc.Spot{d, k})), D.Deal.miss(D.Deal{c, a, n, 0n}, Runs(rest)),
        Bo.or.l(Bool.not(U32.is_eq(c, 1)), Nat.is_le(Nat.add(a, n), Nat.double(d)) || Nat.is_le(Nat.add(Nat.double(d), Nat.double(k)), a), h), aside(rest, c, a, n, h))

# THE DEAL IS FINE when the places of the memory are apart
def fine(+two: Nat, +b: Bool, +w: U32, +code: Nat, +arr: Nat, +xs: Places(), +f: Full(xs), +h: Yes(Sp.Spots.are_apart(Spots(xs)))) -> Yes(D.Deals.fine(Cu.Places(Cuts(two, b, w, code, arr, xs)))):
  +rs = Runs(Spots(xs))
  +c0 : D.Deal = D.Deal{0, 0n, C.Len(C.Control(two, b, w)), 0n}
  +c3 : D.Deal = D.Deal{3, 0n, Nat.add(code, 0n), 0n}
  +c2 : D.Deal = D.Deal{2, 0n, Nat.add(arr, 0n), 0n}
  %Equal.sym(D.Deals(), Cu.Places(Mem(xs)), rs, runs.are(xs, f)) : Yes(D.Deals.fine(Con{c0, Con{c3, Con{c2, _}}}))
  K.and.i(D.Deal.miss(c0, Con{c3, Con{c2, rs}}), D.Deals.fine(Con{c3, Con{c2, rs}}), aside(Spots(xs), 0, 0n, C.Len(C.Control(two, b, w)), {==}),
    K.and.i(D.Deal.miss(c3, Con{c2, rs}), D.Deals.fine(Con{c2, rs}), aside(Spots(xs), 3, 0n, Nat.add(code, 0n), {==}), K.and.i(D.Deal.miss(c2, rs), D.Deals.fine(rs), aside(Spots(xs), 2, 0n, Nat.add(arr, 0n), {==}), runs.fine(Spots(xs), h))))

# LAW: LANES THAT STAY IN WHAT THE DEAL GIVES THEM NEVER RACE. tss: what each lane touches; the memory is apart by the state
def apart(+tss: List<&2, T.Touches()>, +n: Nat, +two: Nat, +b: Bool, +w: U32, +code: Nat, +arr: Nat, +xs: Places(), +f: Full(xs), +h: Yes(Sp.Spots.are_apart(Spots(xs))), in: Zo.All.inside(tss, D.Lanes(n, 0n, Cu.Dealt(Cuts(two, b, w, code, arr, xs))))) -> Or.Apart(tss):
  Cu.apart(tss, n, Cuts(two, b, w, code, arr, xs), fine(two, b, w, code, arr, xs, f, h), in)

# The zones of control are among those of the deal
# ------------------------------------------------

def give(m: Bool, f: Bool, +d: D.Deal, +xs: Zo.Zones(), +ys: Zo.Zones(), +t: T.Touch, h: Yes(Zo.Zones.have(D.Give(m, f, d, xs), t)), go: @g: Yes(Zo.Zones.have(xs, t)) -> Yes(Zo.Zones.have(ys, t))) -> Yes(Zo.Zones.have(D.Give(m, f, d, ys), t)):
  match m f:
    case True{} _:
      Bo.or.map.r(Zo.Zone.has(D.Deal.zone(d, True{}), t), Zo.Zones.have(xs, t), Zo.Zones.have(ys, t), h, go)
    case False{} True{}:
      Bo.or.map.r(Zo.Zone.has(D.Deal.zone(d, False{}), t), Zo.Zones.have(xs, t), Zo.Zones.have(ys, t), h, go)
    case False{} False{}:
      go(h)

def zones.more(ds: D.Deals(), +es: D.Deals(), +l: Nat, +t: T.Touch, +h: Yes(Zo.Zones.have(D.Zones(l, ds), t))) -> Yes(Zo.Zones.have(D.Zones(l, List.append(&2, D.Deal, ds, es)), t)):
  match ds:
    case Nil{}:
      K.ff(Yes(Zo.Zones.have(D.Zones(l, es), t)), h)
    case Con{+d, +rest}:
      give(Nat.is_eq(D.Deal.who(d), 1n+l), Nat.is_eq(D.Deal.who(d), 0n), d, D.Zones(l, rest), D.Zones(l, List.append(&2, D.Deal, rest, es)), t, h, g => zones.more(rest, es, l, t, g))

# LAW: what is in the zones of control (./flow.bend) is in what the deal gives the lane
def control(+l: Nat, +two: Nat, +b: Bool, +w: U32, +code: Nat, +arr: Nat, +xs: Places(), +t: T.Touch, h: Yes(Zo.Zones.have(D.Zones(l, C.Row(C.Control(two, b, w), 0, 0n)), t))) -> Yes(Zo.Zones.have(D.Zones(l, Cu.Dealt(Cuts(two, b, w, code, arr, xs))), t)):
  zones.more(C.Row(C.Control(two, b, w), 0, 0n), Cu.Dealt(Con{Cu.Cut{3, 0n, [C.Part{code, 0n}]}, Con{Cu.Cut{2, 0n, [C.Part{arr, 1n}]}, Mem(xs)}}), l, t, h)
