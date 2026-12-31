import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Shared/proofs/numop.bend as Np
import ./together.bend as T
import ./together_order.bend as Or
import ./zones.bend as Zo
import ./deals.bend as D
import ./control.bend as C

# Places of the buffers, and who has each part of them
# ====================================================
#
# The state says that its places are apart, as a whole: the slices, a record, a shown cell. Who may touch a place changes within it: in a record some halves are of the lane that works
# and some of the lane that waits. So a cut is a place with the parts that it has, and the parts are apart when the places are.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# the parts ps of the buffer b, end to end from the word a on
type Cut is Data:
  Cut{b: U32, a: Nat, ps: C.Parts()}

def Cuts() -> Data:
  List<&2, Cut>

def Place(c: Cut) -> D.Deal:
  match c:
    case Cut{b, a, ps}:
      D.Deal{b, a, C.Len(ps), 0n}

# the places as wholes: this is what the state says to be apart
def Places(cs: Cuts()) -> D.Deals():
  match cs:
    case Nil{}:
      Nil{}
    case Con{c, rest}:
      Con{Place(c), Places(rest)}

def Parted(c: Cut) -> D.Deals():
  match c:
    case Cut{b, a, ps}:
      C.Row(ps, b, a)

# the deal of a dispatch
def Dealt(cs: Cuts()) -> D.Deals():
  match cs:
    case Nil{}:
      Nil{}
    case Con{c, rest}:
      List.append(&2, D.Deal, Parted(c), Dealt(rest))

def Apart(d: D.Deal, e: D.Deal) -> Bool:
  Zo.Zone.is_apart(D.Deal.zone(d, True{}), D.Deal.zone(e, True{}))

# A place and a part of another one
# ---------------------------------

def front.nat(+x: Nat, +k: Nat, +a: Nat, +n: Nat, +m: Nat, h: Yes(Nat.is_le(Nat.add(x, k), a) || Nat.is_le(Nat.add(a, Nat.add(n, m)), x))) -> Yes(Nat.is_le(Nat.add(x, k), a) || Nat.is_le(Nat.add(a, n), x)):
  Bo.or.map.r(Nat.is_le(Nat.add(x, k), a), Nat.is_le(Nat.add(a, Nat.add(n, m)), x), Nat.is_le(Nat.add(a, n), x), h,
    g => K.le.trans(Nat.add(a, n), Nat.add(a, Nat.add(n, m)), x, (%K.add.assoc(a, n, m) : Yes(Nat.is_le(Nat.add(a, n), _)); K.le.add(Nat.add(a, n), m)), g))

def back.nat(+x: Nat, +k: Nat, +a: Nat, +n: Nat, +m: Nat, h: Yes(Nat.is_le(Nat.add(x, k), a) || Nat.is_le(Nat.add(a, Nat.add(n, m)), x))) -> Yes(Nat.is_le(Nat.add(x, k), Nat.add(a, n)) || Nat.is_le(Nat.add(Nat.add(a, n), m), x)):
  Bo.or.map(Nat.is_le(Nat.add(x, k), a), Nat.is_le(Nat.add(a, Nat.add(n, m)), x), Nat.is_le(Nat.add(x, k), Nat.add(a, n)), Nat.is_le(Nat.add(Nat.add(a, n), m), x), h,
    g => K.le.trans(Nat.add(x, k), a, Nat.add(a, n), g, K.le.add(a, n)), g => (%Equal.sym(Nat, Nat.add(Nat.add(a, n), m), Nat.add(a, Nat.add(n, m)), K.add.assoc(a, n, m)) : Yes(Nat.is_le(_, x)); g))

def front(d: D.Deal, +b: U32, +a: Nat, +n: Nat, +m: Nat, +p: Nat, +q: Nat, h: Yes(Apart(d, D.Deal{b, a, Nat.add(n, m), p}))) -> Yes(Apart(d, D.Deal{b, a, n, q})):
  match d:
    case D.Deal{+c, +x, +k, _}:
      Bo.or.map.r(Bool.not(U32.is_eq(c, b)), Nat.is_le(Nat.add(x, k), a) || Nat.is_le(Nat.add(a, Nat.add(n, m)), x), Nat.is_le(Nat.add(x, k), a) || Nat.is_le(Nat.add(a, n), x), h, g => front.nat(x, k, a, n, m, g))

def back(d: D.Deal, +b: U32, +a: Nat, +n: Nat, +m: Nat, +p: Nat, +q: Nat, h: Yes(Apart(d, D.Deal{b, a, Nat.add(n, m), p}))) -> Yes(Apart(d, D.Deal{b, Nat.add(a, n), m, q})):
  match d:
    case D.Deal{+c, +x, +k, _}:
      Bo.or.map.r(Bool.not(U32.is_eq(c, b)), Nat.is_le(Nat.add(x, k), a) || Nat.is_le(Nat.add(a, Nat.add(n, m)), x), Nat.is_le(Nat.add(x, k), Nat.add(a, n)) || Nat.is_le(Nat.add(Nat.add(a, n), m), x), h, g => back.nat(x, k, a, n, m, g))

# a run that misses a place misses each part of it
def parts(ps: C.Parts(), +d: D.Deal, +b: U32, +a: Nat, +h: Yes(Apart(d, D.Deal{b, a, C.Len(ps), 0n}))) -> Yes(D.Deal.miss(d, C.Row(ps, b, a))):
  match ps:
    case Nil{}:
      {==}
    case Con{C.Part{+n, +who}, +rest}:
      K.and.i(Apart(d, D.Deal{b, a, n, who}), D.Deal.miss(d, C.Row(rest, b, Nat.add(a, n))), front(d, b, a, n, C.Len(rest), 0n, who, h), parts(rest, d, b, Nat.add(a, n), back(d, b, a, n, C.Len(rest), 0n, 0n, h)))

# Lists
# -----

def miss.both(xs: D.Deals(), +ys: D.Deals(), +d: D.Deal, +h: Yes(D.Deal.miss(d, xs)), +g: Yes(D.Deal.miss(d, ys))) -> Yes(D.Deal.miss(d, List.append(&2, D.Deal, xs, ys))):
  match xs:
    case Nil{}:
      g
    case Con{+x, +rest}:
      K.and.i(Apart(d, x), D.Deal.miss(d, List.append(&2, D.Deal, rest, ys)), K.and.l(Apart(d, x), D.Deal.miss(d, rest), h), miss.both(rest, ys, d, K.and.r(Apart(d, x), D.Deal.miss(d, rest), h), g))

def cut(c: Cut, +d: D.Deal, h: Yes(Apart(d, Place(c)))) -> Yes(D.Deal.miss(d, Parted(c))):
  match c:
    case Cut{+b, +a, +ps}:
      parts(ps, d, b, a, h)

# a run that misses all places misses all parts
def all.parts(cs: Cuts(), +d: D.Deal, +h: Yes(D.Deal.miss(d, Places(cs)))) -> Yes(D.Deal.miss(d, Dealt(cs))):
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      miss.both(Parted(c), Dealt(rest), d, cut(c, d, K.and.l(Apart(d, Place(c)), D.Deal.miss(d, Places(rest)), h)), all.parts(rest, d, K.and.r(Apart(d, Place(c)), D.Deal.miss(d, Places(rest)), h)))

def flip(d: D.Deal, e: D.Deal, h: Yes(Apart(d, e))) -> Yes(Apart(e, d)):
  D.turned(d, e, True{}, True{}, h)

# a part of a place misses the places that the place misses
def front.miss(ds: D.Deals(), +b: U32, +a: Nat, +n: Nat, +m: Nat, +p: Nat, +q: Nat, +h: Yes(D.Deal.miss(D.Deal{b, a, Nat.add(n, m), p}, ds))) -> Yes(D.Deal.miss(D.Deal{b, a, n, q}, ds)):
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      K.and.i(Apart(D.Deal{b, a, n, q}, d), D.Deal.miss(D.Deal{b, a, n, q}, rest),
        flip(d, D.Deal{b, a, n, q}, front(d, b, a, n, m, p, q, flip(D.Deal{b, a, Nat.add(n, m), p}, d, K.and.l(Apart(D.Deal{b, a, Nat.add(n, m), p}, d), D.Deal.miss(D.Deal{b, a, Nat.add(n, m), p}, rest), h)))),
        front.miss(rest, b, a, n, m, p, q, K.and.r(Apart(D.Deal{b, a, Nat.add(n, m), p}, d), D.Deal.miss(D.Deal{b, a, Nat.add(n, m), p}, rest), h)))

def back.miss(ds: D.Deals(), +b: U32, +a: Nat, +n: Nat, +m: Nat, +p: Nat, +q: Nat, +h: Yes(D.Deal.miss(D.Deal{b, a, Nat.add(n, m), p}, ds))) -> Yes(D.Deal.miss(D.Deal{b, Nat.add(a, n), m, q}, ds)):
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      K.and.i(Apart(D.Deal{b, Nat.add(a, n), m, q}, d), D.Deal.miss(D.Deal{b, Nat.add(a, n), m, q}, rest),
        flip(d, D.Deal{b, Nat.add(a, n), m, q}, back(d, b, a, n, m, p, q, flip(D.Deal{b, a, Nat.add(n, m), p}, d, K.and.l(Apart(D.Deal{b, a, Nat.add(n, m), p}, d), D.Deal.miss(D.Deal{b, a, Nat.add(n, m), p}, rest), h)))),
        back.miss(rest, b, a, n, m, p, q, K.and.r(Apart(D.Deal{b, a, Nat.add(n, m), p}, d), D.Deal.miss(D.Deal{b, a, Nat.add(n, m), p}, rest), h)))

# the parts of one place, before the parts of the places that it misses
def before(ps: C.Parts(), +b: U32, +a: Nat, +cs: Cuts(), +h: Yes(D.Deal.miss(D.Deal{b, a, C.Len(ps), 0n}, Places(cs))), +g: Yes(D.Deals.fine(Dealt(cs)))) -> Yes(D.Deals.fine(List.append(&2, D.Deal, C.Row(ps, b, a), Dealt(cs)))):
  match ps:
    case Nil{}:
      g
    case Con{C.Part{+n, +who}, +rest}:
      +more = C.Row(rest, b, Nat.add(a, n))
      K.and.i(D.Deal.miss(D.Deal{b, a, n, who}, List.append(&2, D.Deal, more, Dealt(cs))), D.Deals.fine(List.append(&2, D.Deal, more, Dealt(cs))),
        miss.both(more, Dealt(cs), D.Deal{b, a, n, who}, C.past(b, a, n, who, rest, Nat.add(a, n), K.le.refl(Nat.add(a, n))), all.parts(cs, D.Deal{b, a, n, who}, front.miss(Places(cs), b, a, n, C.Len(rest), 0n, who, h))),
        before(rest, b, Nat.add(a, n), cs, back.miss(Places(cs), b, a, n, C.Len(rest), 0n, 0n, h), g))

# THE PARTS ARE APART WHEN THE PLACES ARE
def fine(cs: Cuts(), +h: Yes(D.Deals.fine(Places(cs)))) -> Yes(D.Deals.fine(Dealt(cs))):
  match cs:
    case Nil{}:
      {==}
    case Con{Cut{+b, +a, +ps}, +rest}:
      before(ps, b, a, rest, K.and.l(D.Deal.miss(D.Deal{b, a, C.Len(ps), 0n}, Places(rest)), D.Deals.fine(Places(rest)), h), fine(rest, K.and.r(D.Deal.miss(D.Deal{b, a, C.Len(ps), 0n}, Places(rest)), D.Deals.fine(Places(rest)), h)))

# LANES THAT STAY IN THEIR PARTS OF THE PLACES NEVER RACE
def apart(+tss: List<&2, T.Touches()>, +w: Nat, +cs: Cuts(), +h: Yes(D.Deals.fine(Places(cs))), in: Zo.All.inside(tss, D.Lanes(w, 0n, Dealt(cs)))) -> Or.Apart(tss):
  D.apart(tss, w, Dealt(cs), fine(cs, h), in)

# A record of the memory
# ----------------------

# The 12 halves of the record of an offer: 0 and 1 its frame; 2 and 3 whether there is a result, in two banks; 4 and 5 the result; 6 and 7 whether the lane that offered has left, in two
# banks; 8 what it left; 9 and 10 whether nobody needs the result, in two banks; 11 nothing. b: the bank that this dispatch reads. Each has an owner, 0 when nobody writes it any more:
# says: the lane that does the work, or the one that said its result a dispatch ago; value: the one that does the work; left: the lane that waits, or one that was away and does not know that
# another one has its work now; waits: the lane that waits
def Record(+b: Bool, +says: Nat, +value: Nat, +left: Nat, +waits: Nat) -> C.Parts():
  Con{C.Part{2n, 0n}, C.And(C.Banks(b, 1n, says), Con{C.Part{2n, value}, C.And(C.Banks(b, 1n, left), Con{C.Part{1n, waits}, C.And(C.Banks(b, 1n, waits), [C.Part{1n, waits}])})})}

def record(b: Bool, +says: Nat, +value: Nat, +left: Nat, +waits: Nat) -> {C.Len(Record(b, says, value, left, waits)) == 12n : Nat}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

# Control, the program and a memory with a record between two lanes: its places are apart, the lane 1 may write the result, and the lane 0 only reads the bank with the flag
def Try() -> Cuts():
  [Cut{0, 0n, C.Control(4n, False{}, 2)}, Cut{3, 0n, [C.Part{90n, 0n}]}, Cut{1, 0n, [C.Part{6n, 0n}, C.Part{2n, 1n}]}, Cut{1, 8n, Record(False{}, 2n, 2n, 1n, 1n)}, Cut{1, 20n, [C.Part{40n, 1n}]}, Cut{1, 60n, [C.Part{40n, 2n}]}, Cut{2, 0n, [C.Part{64n, 1n}]}]

def holds() -> K.P2(Yes(D.Deals.fine(Places(Try()))), K.P2(Yes(Zo.Zones.have(D.Zones(1n, Dealt(Try())), T.Touch{True{}, 1, 12})), K.P2(Yes(Zo.Zones.have(D.Zones(0n, Dealt(Try())), T.Touch{False{}, 1, 10})), Yes(Bool.not(Zo.Zones.have(D.Zones(0n, Dealt(Try())), T.Touch{False{}, 1, 11})))))):
  ({==}, ({==}, ({==}, {==})))
