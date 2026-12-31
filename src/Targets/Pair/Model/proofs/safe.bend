# A byte in a range of the table or in a view is not safe to write for the machine that owns it
# =============================================================================================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/tree_nat.bend as Tn
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Bo
import ../host.bend as H
import ./host.bend as S
import ./facts.bend as F

def MK() -> Data:
  Maybe<&2, H.Backing>

# Numbers
# -------

def le.no(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(1n+b, a) == False{} : Bool}:
  match a b:
    case 0n _:
      {==}
    case 1n+_ 0n:
      K.ff({Nat.is_le(1n, a) == False{} : Bool}, h)
    case 1n+a1 1n+b1:
      le.no(a1, b1, h)

# s is in the n bytes from a
def size.no(n: Nat, +a: Nat, +s: Nat, lo: {Nat.is_le(a, s) == True{} : Bool}, hi: {Nat.is_le(1n+s, Nat.add(a, n)) == True{} : Bool}) -> {Nat.is_eq(n, 0n) == False{} : Bool}:
  match n:
    case 0n:
      K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, Nat.is_le(1n+s, a), False{},
        (%K.add.zero(a) : {True{} == Nat.is_le(1n+s, _) : Bool}; Equal.sym(Bool, Nat.is_le(1n+s, Nat.add(a, 0n)), True{}, hi)), le.no(a, s, lo)))
    case 1n+_:
      {==}

def or.none(-a: Bool, -b: Bool, -c: Bool, -d: Bool, ea: {a == False{} : Bool}, eb: {b == False{} : Bool}, ec: {c == False{} : Bool}, ed: {d == False{} : Bool}) -> {(a || b || c || d) == False{} : Bool}:
  %Equal.sym(Bool, a, False{}, ea) : {(_ || b || c || d) == False{} : Bool}
  %Equal.sym(Bool, b, False{}, eb) : {(False{} || _ || c || d) == False{} : Bool}
  %Equal.sym(Bool, c, False{}, ec) : {(False{} || False{} || _ || d) == False{} : Bool}
  ed

def backing.no(+k: Nat, +v: Nat, +a: Nat, +n: Nat, +s: Nat, +lo: {Nat.is_le(a, s) == True{} : Bool}, +hi: {Nat.is_le(1n+s, Nat.add(a, n)) == True{} : Bool}) ->
  {H.Backing.safe(Some{H.Backing{Some{k}, v, a, n}}, k, s, 1n+s) == False{} : Bool}:
  or.none(Bool.not(Nat.is_eq(k, k)), Nat.is_eq(n, 0n), Nat.is_le(1n+s, a), Nat.is_le(Nat.add(a, n), s),
    (%Equal.sym(Bool, Nat.is_eq(k, k), True{}, K.eq.refl(k)) : {Bool.not(_) == False{} : Bool}; {==}),
    size.no(n, a, s, lo, hi), le.no(a, s, lo), le.no(1n+s, Nat.add(a, n), hi))

def end.next(+s: Nat) -> {Nat.add(s, 1n) == 1n+s : Nat}:
  Equal.trans(Nat, Nat.add(s, 1n), 1n+Nat.add(s, 0n), 1n+s, K.add.succ(s, 0n), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(s, 0n), s, K.add.zero(s)))

# the byte j of a range in a longer one is a byte of the longer one
def part.lo(+base: Nat, +ra: Nat, +j: Nat) -> {Nat.is_le(base, Nat.add(Nat.add(base, ra), j)) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(Nat.add(base, ra), j), Nat.add(base, Nat.add(ra, j)), K.add.assoc(base, ra, j)) : {Nat.is_le(base, _) == True{} : Bool}
  K.le.add(base, Nat.add(ra, j))

def part.hi(+base: Nat, +size: Nat, +ra: Nat, +n: Nat, +j: Nat, lt: {Nat.is_lt(j, n) == True{} : Bool}, fits: {Nat.is_le(Nat.add(ra, n), size) == True{} : Bool}) ->
  {Nat.is_le(1n+Nat.add(Nat.add(base, ra), j), Nat.add(base, size)) == True{} : Bool}:
  %K.add.succ(Nat.add(base, ra), j) : {Nat.is_le(_, Nat.add(base, size)) == True{} : Bool}
  %Equal.sym(Nat, Nat.add(Nat.add(base, ra), 1n+j), Nat.add(base, Nat.add(ra, 1n+j)), K.add.assoc(base, ra, 1n+j)) : {Nat.is_le(_, Nat.add(base, size)) == True{} : Bool}
  K.le.mono(base, Nat.add(ra, 1n+j), size, K.le.trans(Nat.add(ra, 1n+j), Nat.add(ra, n), size, K.le.mono(ra, 1n+j, n, K.lt.le(j, n, lt)), fits))

# A tree with an entry that is not safe
# -------------------------------------

def and.first(-a: Bool, -b: Bool, -c: Bool, h: {a == False{} : Bool}) -> {(a && b && c) == False{} : Bool}:
  %Equal.sym(Bool, a, False{}, h) : {(_ && b && c) == False{} : Bool}
  {==}

def and.second(a: Bool, -b: Bool, -c: Bool, h: {b == False{} : Bool}) -> {(a && b && c) == False{} : Bool}:
  match a:
    case True{}:
      %Equal.sym(Bool, b, False{}, h) : {(True{} && _ && c) == False{} : Bool}
      {==}
    case False{}:
      {==}

def and.third(a: Bool, b: Bool, -c: Bool, h: {c == False{} : Bool}) -> {(a && b && c) == False{} : Bool}:
  match a b:
    case True{} True{}:
      h
    case True{} False{}:
      {==}
    case False{} _:
      {==}

def or.first(-a: Bool, -b: Bool, -c: Bool, h: {a == True{} : Bool}) -> {(a || b || c) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, h) : {(_ || b || c) == True{} : Bool}
  {==}

def or.second(a: Bool, -b: Bool, -c: Bool, h: {b == True{} : Bool}) -> {(a || b || c) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Bool, b, True{}, h) : {(False{} || _ || c) == True{} : Bool}
      {==}

def or.third(a: Bool, b: Bool, -c: Bool, h: {c == True{} : Bool}) -> {(a || b || c) == True{} : Bool}:
  match a b:
    case False{} False{}:
      h
    case False{} True{}:
      {==}
    case True{} _:
      {==}

def regions.no.side(b: Bool, x: Maybe<&2, H.Backing>, +lo: Tr.Tree<Maybe<&2, H.Backing>>, +hi: Tr.Tree<Maybe<&2, H.Backing>>, +i: Nat, -y: Maybe<&2, H.Backing>, +k: Nat, +s: Nat, +z: Nat, e: {Bool.pick(Unit -> Maybe<&2, H.Backing>, b, u => Tn.Tree.nat.at(~Maybe<&2, H.Backing>, ~None{}, lo, i), u => Tn.Tree.nat.at(~Maybe<&2, H.Backing>, ~None{}, hi, i))(Unit{}) == y : Maybe<&2, H.Backing>},
  l: {Tn.Tree.nat.at(~Maybe<&2, H.Backing>, ~None{}, lo, i) == y : Maybe<&2, H.Backing>} -> {H.Regions.safe(lo, k, s, z) == False{} : Bool}, r: {Tn.Tree.nat.at(~Maybe<&2, H.Backing>, ~None{}, hi, i) == y : Maybe<&2, H.Backing>} -> {H.Regions.safe(hi, k, s, z) == False{} : Bool}) -> {H.Regions.safe(Tr.Tree.node{x, lo, hi}, k, s, z) == False{} : Bool}:
  match b:
    case True{}:
      and.second(H.Backing.safe(x, k, s, z), H.Regions.safe(lo, k, s, z), H.Regions.safe(hi, k, s, z), l(e))
    case False{}:
      and.third(H.Backing.safe(x, k, s, z), H.Regions.safe(lo, k, s, z), H.Regions.safe(hi, k, s, z), r(e))

def regions.no(t: Tr.Tree<Maybe<&2, H.Backing>>, +i: Nat, +y: H.Backing, +k: Nat, +s: Nat, +z: Nat, +e: {Tn.Tree.nat.at(~Maybe<&2, H.Backing>, ~None{}, t, i) == Some{y} : Maybe<&2, H.Backing>}, +h: {H.Backing.safe(Some{y}, k, s, z) == False{} : Bool}) -> {H.Regions.safe(t, k, s, z) == False{} : Bool}:
  match t i:
    case Tr.Tree.none{} _:
      K.none.some(H.Backing, {H.Regions.safe(Tr.Tree.none{}, k, s, z) == False{} : Bool}, y, e)
    case Tr.Tree.node{+x, +lo, +hi} 0n:
      and.first(H.Backing.safe(x, k, s, z), H.Regions.safe(lo, k, s, z), H.Regions.safe(hi, k, s, z), (%Equal.sym(Maybe<&2, H.Backing>, x, Some{y}, e) : {H.Backing.safe(_, k, s, z) == False{} : Bool}; h))
    case Tr.Tree.node{+x, +lo, +hi} 1n+(+p):
      regions.no.side(Tn.Nat.is_even(p), x, lo, hi, Nat.div(p, 2n), Some{y}, k, s, z, e, g => regions.no(lo, Nat.div(p, 2n), y, k, s, z, g, h), g => regions.no(hi, Nat.div(p, 2n), y, k, s, z, g, h))

def ports.no.side(b: Bool, x: Maybe<&2, H.Port>, +lo: Tr.Tree<Maybe<&2, H.Port>>, +hi: Tr.Tree<Maybe<&2, H.Port>>, +i: Nat, -y: Maybe<&2, H.Port>, +k: Nat, +s: Nat, +z: Nat, e: {Bool.pick(Unit -> Maybe<&2, H.Port>, b, u => Tn.Tree.nat.at(~Maybe<&2, H.Port>, ~None{}, lo, i), u => Tn.Tree.nat.at(~Maybe<&2, H.Port>, ~None{}, hi, i))(Unit{}) == y : Maybe<&2, H.Port>},
  l: {Tn.Tree.nat.at(~Maybe<&2, H.Port>, ~None{}, lo, i) == y : Maybe<&2, H.Port>} -> {H.Ports.safe(lo, k, s, z) == False{} : Bool}, r: {Tn.Tree.nat.at(~Maybe<&2, H.Port>, ~None{}, hi, i) == y : Maybe<&2, H.Port>} -> {H.Ports.safe(hi, k, s, z) == False{} : Bool}) -> {H.Ports.safe(Tr.Tree.node{x, lo, hi}, k, s, z) == False{} : Bool}:
  match b:
    case True{}:
      and.second(H.Port.safe(x, k, s, z), H.Ports.safe(lo, k, s, z), H.Ports.safe(hi, k, s, z), l(e))
    case False{}:
      and.third(H.Port.safe(x, k, s, z), H.Ports.safe(lo, k, s, z), H.Ports.safe(hi, k, s, z), r(e))

def ports.no(t: Tr.Tree<Maybe<&2, H.Port>>, +i: Nat, +y: H.Port, +k: Nat, +s: Nat, +z: Nat, +e: {Tn.Tree.nat.at(~Maybe<&2, H.Port>, ~None{}, t, i) == Some{y} : Maybe<&2, H.Port>}, +h: {H.Port.safe(Some{y}, k, s, z) == False{} : Bool}) -> {H.Ports.safe(t, k, s, z) == False{} : Bool}:
  match t i:
    case Tr.Tree.none{} _:
      K.none.some(H.Port, {H.Ports.safe(Tr.Tree.none{}, k, s, z) == False{} : Bool}, y, e)
    case Tr.Tree.node{+x, +lo, +hi} 0n:
      and.first(H.Port.safe(x, k, s, z), H.Ports.safe(lo, k, s, z), H.Ports.safe(hi, k, s, z), (%Equal.sym(Maybe<&2, H.Port>, x, Some{y}, e) : {H.Port.safe(_, k, s, z) == False{} : Bool}; h))
    case Tr.Tree.node{+x, +lo, +hi} 1n+(+p):
      ports.no.side(Tn.Nat.is_even(p), x, lo, hi, Nat.div(p, 2n), Some{y}, k, s, z, e, g => ports.no(lo, Nat.div(p, 2n), y, k, s, z, g, h), g => ports.no(hi, Nat.div(p, 2n), y, k, s, z, g, h))

def ports.has.side(b: Bool, x: Maybe<&2, H.Port>, +lo: Tr.Tree<Maybe<&2, H.Port>>, +hi: Tr.Tree<Maybe<&2, H.Port>>, +i: Nat, -y: Maybe<&2, H.Port>, +k: Nat, e: {Bool.pick(Unit -> Maybe<&2, H.Port>, b, u => Tn.Tree.nat.at(~Maybe<&2, H.Port>, ~None{}, lo, i), u => Tn.Tree.nat.at(~Maybe<&2, H.Port>, ~None{}, hi, i))(Unit{}) == y : Maybe<&2, H.Port>},
  l: {Tn.Tree.nat.at(~Maybe<&2, H.Port>, ~None{}, lo, i) == y : Maybe<&2, H.Port>} -> {H.Ports.has(lo, k) == True{} : Bool}, r: {Tn.Tree.nat.at(~Maybe<&2, H.Port>, ~None{}, hi, i) == y : Maybe<&2, H.Port>} -> {H.Ports.has(hi, k) == True{} : Bool}) -> {H.Ports.has(Tr.Tree.node{x, lo, hi}, k) == True{} : Bool}:
  match b:
    case True{}:
      or.second(H.Port.has(x, k), H.Ports.has(lo, k), H.Ports.has(hi, k), l(e))
    case False{}:
      or.third(H.Port.has(x, k), H.Ports.has(lo, k), H.Ports.has(hi, k), r(e))

def ports.has(t: Tr.Tree<Maybe<&2, H.Port>>, +i: Nat, +y: H.Port, +k: Nat, +e: {Tn.Tree.nat.at(~Maybe<&2, H.Port>, ~None{}, t, i) == Some{y} : Maybe<&2, H.Port>}, +h: {H.Port.has(Some{y}, k) == True{} : Bool}) -> {H.Ports.has(t, k) == True{} : Bool}:
  match t i:
    case Tr.Tree.none{} _:
      K.none.some(H.Port, {H.Ports.has(Tr.Tree.none{}, k) == True{} : Bool}, y, e)
    case Tr.Tree.node{+x, +lo, +hi} 0n:
      or.first(H.Port.has(x, k), H.Ports.has(lo, k), H.Ports.has(hi, k), (%Equal.sym(Maybe<&2, H.Port>, x, Some{y}, e) : {H.Port.has(_, k) == True{} : Bool}; h))
    case Tr.Tree.node{+x, +lo, +hi} 1n+(+p):
      ports.has.side(Tn.Nat.is_even(p), x, lo, hi, Nat.div(p, 2n), Some{y}, k, e, g => ports.has(lo, Nat.div(p, 2n), y, k, g, h), g => ports.has(hi, Nat.div(p, 2n), y, k, g, h))

# A range of the table
# --------------------

def none.no(-G: Data, -b: H.Backing, e: {None{} == Some{b} : MK()}) -> G:
  K.none.some(H.Backing, G, b, e)

def of.owner(b: MK()) -> Maybe<&2, Nat>:
  match b:
    case Some{H.Backing{o, _, _, _}}:
      o
    case None{}:
      None{}

def of.start(b: MK()) -> Nat:
  match b:
    case Some{H.Backing{_, _, a, _}}:
      a
    case None{}:
      0n

def of.size(b: MK()) -> Nat:
  match b:
    case Some{H.Backing{_, _, _, n}}:
      n
    case None{}:
      0n

# the byte j of the range from ra on, rn long, of a backing from base on, size long
def cut.no(c1: Bool, c2: Bool, +own: Maybe<&2, Nat>, +v: Nat, +st: Nat, +base: Nat, +size: Nat, +ra: Nat, +rn: Nat, +k: Nat, +u: Nat, +a: Nat, +n: Nat, +j: Nat,
  fits: {Nat.is_le(Nat.add(ra, rn), size) == c2 : Bool}, +hit: {Bool.pick(MK(), Bool.and(c1, c2), Some{H.Backing{own, v, Nat.add(base, ra), rn}}, None{}) == Some{H.Backing{Some{k}, u, a, n}} : MK()}, lt: {Nat.is_lt(j, n) == True{} : Bool}) ->
  {H.Backing.safe(Some{H.Backing{own, st, base, size}}, k, Nat.add(a, j), 1n+Nat.add(a, j)) == False{} : Bool}:
  match c1 c2:
    case True{} True{}:
      +eo = Equal.cong(MK(), Maybe<&2, Nat>, b => of.owner(b), Some{H.Backing{own, v, Nat.add(base, ra), rn}}, Some{H.Backing{Some{k}, u, a, n}}, hit)
      +ea = Equal.cong(MK(), Nat, b => of.start(b), Some{H.Backing{own, v, Nat.add(base, ra), rn}}, Some{H.Backing{Some{k}, u, a, n}}, hit)
      +en = Equal.cong(MK(), Nat, b => of.size(b), Some{H.Backing{own, v, Nat.add(base, ra), rn}}, Some{H.Backing{Some{k}, u, a, n}}, hit)
      %Equal.sym(Maybe<&2, Nat>, own, Some{k}, eo) : {H.Backing.safe(Some{H.Backing{_, st, base, size}}, k, Nat.add(a, j), 1n+Nat.add(a, j)) == False{} : Bool}
      %ea : {H.Backing.safe(Some{H.Backing{Some{k}, st, base, size}}, k, Nat.add(_, j), 1n+Nat.add(_, j)) == False{} : Bool}
      backing.no(k, st, base, size, Nat.add(Nat.add(base, ra), j), part.lo(base, ra, j),
        part.hi(base, size, ra, rn, j, (%Equal.sym(Nat, rn, n, en) : {Nat.is_lt(j, _) == True{} : Bool}; lt), fits))
    case True{} False{}:
      none.no({H.Backing.safe(Some{H.Backing{own, st, base, size}}, k, Nat.add(a, j), 1n+Nat.add(a, j)) == False{} : Bool}, H.Backing{Some{k}, u, a, n}, hit)
    case False{} _:
      none.no({H.Backing.safe(Some{H.Backing{own, st, base, size}}, k, Nat.add(a, j), 1n+Nat.add(a, j)) == False{} : Bool}, H.Backing{Some{k}, u, a, n}, hit)

def region.at(b: MK(), +t: H.Regions(), +i: Nat, +v: Nat, +ra: Nat, +rn: Nat, +k: Nat, +u: Nat, +a: Nat, +n: Nat, +j: Nat, at: {Tn.Tree.nat.get(~H.Backing, t, i) == b : MK()},
  hit: {H.Range.cut(H.Range{i, v, ra, rn}, b) == Some{H.Backing{Some{k}, u, a, n}} : MK()}, lt: {Nat.is_lt(j, n) == True{} : Bool}) -> {H.Regions.safe(t, k, Nat.add(a, j), 1n+Nat.add(a, j)) == False{} : Bool}:
  match b:
    case None{}:
      none.no({H.Regions.safe(t, k, Nat.add(a, j), 1n+Nat.add(a, j)) == False{} : Bool}, H.Backing{Some{k}, u, a, n}, hit)
    case Some{H.Backing{+own, +st, +base, +size}}:
      regions.no(t, i, H.Backing{own, st, base, size}, k, Nat.add(a, j), 1n+Nat.add(a, j), at, cut.no(Nat.is_eq(v, st), Nat.is_le(Nat.add(ra, rn), size), own, v, st, base, size, ra, rn, k, u, a, n, j, {==}, hit, lt))

def region.named(r: H.Range, +t: H.Regions(), +k: Nat, +u: Nat, +a: Nat, +n: Nat, +j: Nat, hit: {H.Range.lookup(r, t) == Some{H.Backing{Some{k}, u, a, n}} : MK()}, lt: {Nat.is_lt(j, n) == True{} : Bool}) ->
  {H.Regions.safe(t, k, Nat.add(a, j), 1n+Nat.add(a, j)) == False{} : Bool}:
  match r:
    case H.Range{+i, +v, +ra, +rn}:
      region.at(Tn.Tree.nat.get(~H.Backing, t, i), t, i, v, ra, rn, k, u, a, n, j, {==}, hit, lt)

# A view
# ------

def pins.no(pins: List<&2, H.Pin>, +k: Nat, +a: Nat, +n: Nat, +w: Bool, +j: Nat, h: F.In(H.Pin, H.Pin{k, a, n, w}, pins), +lt: {Nat.is_lt(j, n) == True{} : Bool}) ->
  {H.Pins.safe(pins, k, Nat.add(a, j), 1n+Nat.add(a, j)) == False{} : Bool}:
  match pins h:
    case Nil{} h0:
      Empty.absurd({True{} == False{} : Bool}, h0)
    case Con{+y, +rest} Inl{e}:
      %e : {H.Pins.safe(Con{_, rest}, k, Nat.add(a, j), 1n+Nat.add(a, j)) == False{} : Bool}
      %Equal.sym(Bool, H.Backing.safe(Some{H.Backing{Some{k}, 0n, a, n}}, k, Nat.add(a, j), 1n+Nat.add(a, j)), False{},
        backing.no(k, 0n, a, n, Nat.add(a, j), K.le.add(a, j), (%K.add.succ(a, j) : {Nat.is_le(_, Nat.add(a, n)) == True{} : Bool}; K.le.mono(a, 1n+j, n, K.lt.le(j, n, lt))))) :
        {(_ && H.Pins.safe(rest, k, Nat.add(a, j), 1n+Nat.add(a, j))) == False{} : Bool}
      {==}
    case Con{H.Pin{+o, +b, +m, _}, +rest} Inr{g}:
      %Equal.sym(Bool, H.Pins.safe(rest, k, Nat.add(a, j), 1n+Nat.add(a, j)), False{}, pins.no(rest, k, a, n, w, j, g, lt)) :
        {(H.Backing.safe(Some{H.Backing{Some{o}, 0n, b, m}}, k, Nat.add(a, j), 1n+Nat.add(a, j)) && _) == False{} : Bool}
      K.and.f(H.Backing.safe(Some{H.Backing{Some{o}, 0n, b, m}}, k, Nat.add(a, j), 1n+Nat.add(a, j)))

def or.right(a: Bool, -b: Bool, h: {b == True{} : Bool}) -> {(a || b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def pins.has(pins: List<&2, H.Pin>, +k: Nat, +a: Nat, +n: Nat, +w: Bool, h: F.In(H.Pin, H.Pin{k, a, n, w}, pins)) -> {H.Pins.has(pins, k) == True{} : Bool}:
  match pins h:
    case Nil{} h0:
      Empty.absurd({False{} == True{} : Bool}, h0)
    case Con{+y, +rest} Inl{e}:
      %e : {H.Pins.has(Con{_, rest}, k) == True{} : Bool}
      %Equal.sym(Bool, Nat.is_eq(k, k), True{}, K.eq.refl(k)) : {(_ || H.Pins.has(rest, k)) == True{} : Bool}
      {==}
    case Con{H.Pin{+o, _, _, _}, +rest} Inr{g}:
      or.right(Nat.is_eq(o, k), H.Pins.has(rest, k), pins.has(rest, k, a, n, w, g))

# Both
# ----

def held.at(+t: H.Regions(), +ps: H.Ports(), +k: Nat, +a: Nat, +n: Nat, +j: Nat, h: F.Held(t, ps, k, a, n), +lt: {Nat.is_lt(j, n) == True{} : Bool}) ->
  {(H.Regions.safe(t, k, Nat.add(a, j), 1n+Nat.add(a, j)) && H.Ports.safe(ps, k, Nat.add(a, j), 1n+Nat.add(a, j))) == False{} : Bool}:
  match h:
    case Inl{(+r, (+u, hit))}:
      %Equal.sym(Bool, H.Regions.safe(t, k, Nat.add(a, j), 1n+Nat.add(a, j)), False{}, region.named(r, t, k, u, a, n, j, hit, lt)) : {(_ && H.Ports.safe(ps, k, Nat.add(a, j), 1n+Nat.add(a, j))) == False{} : Bool}
      {==}
    case Inr{(+i, (+pins, (+w, (+at, g))))}:
      %Equal.sym(Bool, H.Ports.safe(ps, k, Nat.add(a, j), 1n+Nat.add(a, j)), False{}, ports.no(ps, i, H.Port.running{pins}, k, Nat.add(a, j), 1n+Nat.add(a, j), at, pins.no(pins, k, a, n, w, j, g, lt))) :
        {(H.Regions.safe(t, k, Nat.add(a, j), 1n+Nat.add(a, j)) && _) == False{} : Bool}
      K.and.f(H.Regions.safe(t, k, Nat.add(a, j), 1n+Nat.add(a, j)))

# LEMMA: no byte of a range that is held is safe to write for its own machine. An empty range has no byte
def held.no(+t: H.Regions(), +ps: H.Ports(), +k: Nat, +a: Nat, +n: Nat, +j: Nat, h: F.Held(t, ps, k, a, n), +lt: {Nat.is_lt(j, n) == True{} : Bool}) -> {H.Live.safe(H.Live{k, t, ps}, Nat.add(a, j), 1n) == False{} : Bool}:
  %Equal.sym(Nat, Nat.add(Nat.add(a, j), 1n), 1n+Nat.add(a, j), end.next(Nat.add(a, j))) : {(H.Regions.safe(t, k, Nat.add(a, j), _) && H.Ports.safe(ps, k, Nat.add(a, j), _)) == False{} : Bool}
  held.at(t, ps, k, a, n, j, h, lt)

# LEMMA: a view names its owner, so the owner is not stopped
def pinned.has(+ps: H.Ports(), +o: Nat, +a: Nat, +n: Nat, h: F.Pinned(ps, o, a, n)) -> {H.Ports.has(ps, o) == True{} : Bool}:
  (+k, (+pins, (+w, (+at, i)))) = h
  ports.has(ps, k, H.Port.running{pins}, o, at, pins.has(pins, o, a, n, w, i))
