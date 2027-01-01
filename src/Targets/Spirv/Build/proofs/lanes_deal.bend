import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_order.bend as Or
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/deals.bend as D
import ../../Machine/proofs/control.bend as C
import ../../Machine/proofs/cuts.bend as Cu
import ../../Machine/proofs/lane_spots.bend as Sp
import ../../Machine/proofs/dispatch_deal.bend as Dd
import ./lanes_state.bend as S

# The deal of a dispatch, from the state
# ======================================
#
# S.Cells.fine says that the bottom frame, the shown cells, the notes and what each lane has are apart. Here they become the places of ../../Machine/proofs/dispatch_deal.bend: nobody
# writes a shown cell, a lane alone has its spans, the first lane has the word of the arrays, and each note has the parts that the proof gives it (Record of cuts.bend for a record).

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# places with one owner
def Whole(xs: List<&2, Gc.Spot>, +who: Nat) -> Dd.Places():
  match xs:
    case Nil{}:
      Nil{}
    case Con{Gc.Spot{+a, +n}, rest}:
      Con{Dd.Place{Gc.Spot{a, n}, [C.Part{Nat.double(n), who}]}, Whole(rest, who)}

def And(xs: Dd.Places(), ys: Dd.Places()) -> Dd.Places():
  List.append(&2, Dd.Place, xs, ys)

# what each lane has
def Lanes(ss: List<&2, S.Lane>, +y: Rt.Layout) -> Dd.Places():
  match ss:
    case Nil{}:
      Nil{}
    case Con{S.Lane{l, s}, rest}:
      And(Whole(S.Space.spans(y, s), 1n+l), Lanes(rest, y))

# the bottom frame: only the first lane writes there, the word 0 (where a program leaves its output) and the word 1 (of the arrays), and no other lane touches these two
def Low() -> Dd.Place:
  Dd.Place{S.Low.words(), [C.Part{2n, 1n}, C.Part{2n, 1n}, C.Part{4n, 0n}]}

# ns: the notes, with their parts
def Places(+y: Rt.Layout, shown: List<&2, Gc.Spot>, ns: Dd.Places(), ss: List<&2, S.Lane>) -> Dd.Places():
  Con{Low(), And(Whole(shown, 0n), And(ns, Lanes(ss, y)))}

# They are those of the state
# ---------------------------

def both(xs: Dd.Places(), +ys: Dd.Places()) -> {Dd.Spots(And(xs, ys)) == List.append(&2, Gc.Spot, Dd.Spots(xs), Dd.Spots(ys)) : List<&2, Gc.Spot>}:
  match xs:
    case Nil{}:
      {==}
    case Con{Dd.Place{+s, +ps}, +rest}:
      Equal.cong(List<&2, Gc.Spot>, List<&2, Gc.Spot>, z => Con{s, z}, Dd.Spots(And(rest, ys)), List.append(&2, Gc.Spot, Dd.Spots(rest), Dd.Spots(ys)), both(rest, ys))

def whole(xs: List<&2, Gc.Spot>, +who: Nat) -> {Dd.Spots(Whole(xs, who)) == xs : List<&2, Gc.Spot>}:
  match xs:
    case Nil{}:
      {==}
    case Con{Gc.Spot{+a, +n}, +rest}:
      Equal.cong(List<&2, Gc.Spot>, List<&2, Gc.Spot>, z => Con{Gc.Spot{a, n}, z}, Dd.Spots(Whole(rest, who)), rest, whole(rest, who))

def lanes(ss: List<&2, S.Lane>, +y: Rt.Layout) -> {Dd.Spots(Lanes(ss, y)) == S.Spaces.spans(ss, y) : List<&2, Gc.Spot>}:
  match ss:
    case Nil{}:
      {==}
    case Con{S.Lane{+l, +s}, +rest}:
      +xs = S.Space.spans(y, s)
      Equal.trans(List<&2, Gc.Spot>, Dd.Spots(And(Whole(xs, 1n+l), Lanes(rest, y))), List.append(&2, Gc.Spot, Dd.Spots(Whole(xs, 1n+l)), Dd.Spots(Lanes(rest, y))), List.append(&2, Gc.Spot, xs, S.Spaces.spans(rest, y)),
        both(Whole(xs, 1n+l), Lanes(rest, y)),
        K.cong2(List<&2, Gc.Spot>, List<&2, Gc.Spot>, List<&2, Gc.Spot>, a => b => List.append(&2, Gc.Spot, a, b), Dd.Spots(Whole(xs, 1n+l)), xs, Dd.Spots(Lanes(rest, y)), S.Spaces.spans(rest, y), whole(xs, 1n+l), lanes(rest, y)))

def places(+y: Rt.Layout, +shown: List<&2, Gc.Spot>, +ns: Dd.Places(), +ss: List<&2, S.Lane>) ->
  {Dd.Spots(Places(y, shown, ns, ss)) == Con{S.Low.words(), List.append(&2, Gc.Spot, shown, List.append(&2, Gc.Spot, Dd.Spots(ns), S.Spaces.spans(ss, y)))} : List<&2, Gc.Spot>}:
  +more = And(ns, Lanes(ss, y))
  +tail = List.append(&2, Gc.Spot, Dd.Spots(ns), S.Spaces.spans(ss, y))
  Equal.cong(List<&2, Gc.Spot>, List<&2, Gc.Spot>, z => Con{S.Low.words(), z}, Dd.Spots(And(Whole(shown, 0n), more)), List.append(&2, Gc.Spot, shown, tail),
    Equal.trans(List<&2, Gc.Spot>, Dd.Spots(And(Whole(shown, 0n), more)), List.append(&2, Gc.Spot, Dd.Spots(Whole(shown, 0n)), Dd.Spots(more)), List.append(&2, Gc.Spot, shown, tail), both(Whole(shown, 0n), more),
      K.cong2(List<&2, Gc.Spot>, List<&2, Gc.Spot>, List<&2, Gc.Spot>, a => b => List.append(&2, Gc.Spot, a, b), Dd.Spots(Whole(shown, 0n)), shown, Dd.Spots(more), tail, whole(shown, 0n),
        Equal.trans(List<&2, Gc.Spot>, Dd.Spots(more), List.append(&2, Gc.Spot, Dd.Spots(ns), Dd.Spots(Lanes(ss, y))), tail, both(ns, Lanes(ss, y)),
          Equal.cong(List<&2, Gc.Spot>, List<&2, Gc.Spot>, z => List.append(&2, Gc.Spot, Dd.Spots(ns), z), Dd.Spots(Lanes(ss, y)), S.Spaces.spans(ss, y), lanes(ss, y))))))

# Their parts are as long as they are
# -----------------------------------

def full.both(xs: Dd.Places(), +ys: Dd.Places(), h: Dd.Full(xs), g: Dd.Full(ys)) -> Dd.Full(And(xs, ys)):
  match xs h:
    case Nil{} _:
      g
    case Con{Dd.Place{Gc.Spot{+a, +n}, +ps}, +rest} Tuple{h1, h2}:
      (h1, full.both(rest, ys, h2, g))

def full.whole(xs: List<&2, Gc.Spot>, +who: Nat) -> Dd.Full(Whole(xs, who)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest}:
      (K.add.zero(Nat.double(n)), full.whole(rest, who))

def full.lanes(ss: List<&2, S.Lane>, +y: Rt.Layout) -> Dd.Full(Lanes(ss, y)):
  match ss:
    case Nil{}:
      Unit{}
    case Con{S.Lane{+l, +s}, +rest}:
      full.both(Whole(S.Space.spans(y, s), 1n+l), Lanes(rest, y), full.whole(S.Space.spans(y, s), 1n+l), full.lanes(rest, y))

def full(+y: Rt.Layout, +shown: List<&2, Gc.Spot>, +ns: Dd.Places(), +ss: List<&2, S.Lane>, f: Dd.Full(ns)) -> Dd.Full(Places(y, shown, ns, ss)):
  ({==}, full.both(Whole(shown, 0n), And(ns, Lanes(ss, y)), full.whole(shown, 0n), full.both(ns, Lanes(ss, y), f, full.lanes(ss, y))))

# The state and the zones say apart in the same way
# -------------------------------------------------

def spot(x: Gc.Spot, y: Gc.Spot, h: Yes(S.Spot.is_apart(x, y))) -> Yes(Sp.Spot.is_apart(x, y)):
  match x y:
    case Gc.Spot{+a, +n} Gc.Spot{+c, +k}:
      h

def miss(xs: List<&2, Gc.Spot>, +a: Gc.Spot, +h: Yes(S.Spots.miss(xs, a))) -> Yes(Sp.Spots.miss(xs, a)):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      K.and.i(Sp.Spot.is_apart(a, x), Sp.Spots.miss(rest, a), spot(a, x, K.and.l(S.Spot.is_apart(a, x), S.Spots.miss(rest, a), h)), miss(rest, a, K.and.r(S.Spot.is_apart(a, x), S.Spots.miss(rest, a), h)))

def same(xs: List<&2, Gc.Spot>, +h: Yes(S.Spots.are_apart(xs))) -> Yes(Sp.Spots.are_apart(xs)):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      K.and.i(Sp.Spots.miss(rest, x), Sp.Spots.are_apart(rest), miss(rest, x, K.and.l(S.Spots.miss(rest, x), S.Spots.are_apart(rest), h)), same(rest, K.and.r(S.Spots.miss(rest, x), S.Spots.are_apart(rest), h)))

# LAW: LANES THAT STAY IN WHAT THE STATE GIVES THEM NEVER RACE. ns: the notes, each with who may write its halves; b: the bank that the dispatch reads; w: how many lanes take part, n: how
# many the host starts; code, arr: the words of the program and of the arrays
def apart(+tss: List<&2, T.Touches()>, +n: Nat, +two: Nat, +b: Bool, +w: U32, +code: Nat, +arr: Nat, +y: Rt.Layout, +m: List<&2, Nt.Wd>, +shown: List<&2, Gc.Spot>, +ns: Dd.Places(), +ss: List<&2, S.Lane>, +f: Dd.Full(ns),
  h: S.Cells.fine(y, S.Cells{m, shown, Dd.Spots(ns), ss}), in: Zo.All.inside(tss, D.Lanes(n, 0n, Cu.Dealt(Dd.Cuts(two, b, w, code, arr, Places(y, shown, ns, ss)))))) -> Or.Apart(tss):
  match h:
    case Tuple{_, Tuple{_, +a}}:
      Dd.apart(tss, n, two, b, w, code, arr, Places(y, shown, ns, ss), full(y, shown, ns, ss, f),
        (%Equal.sym(List<&2, Gc.Spot>, Dd.Spots(Places(y, shown, ns, ss)), Con{S.Low.words(), List.append(&2, Gc.Spot, shown, List.append(&2, Gc.Spot, Dd.Spots(ns), S.Spaces.spans(ss, y)))}, places(y, shown, ns, ss)) : Yes(Sp.Spots.are_apart(_));
          same(Con{S.Low.words(), List.append(&2, Gc.Spot, shown, List.append(&2, Gc.Spot, Dd.Spots(ns), S.Spaces.spans(ss, y)))}, a)), in)
