# A part of a range that is safe to write is safe to write
# ========================================================

import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/proofs/kit.bend as K
import ../Model/host.bend as H

def or.i(a: Bool, -b: Bool, c: Bool, -d: Bool, f: {a == True{} : Bool} -> {c == True{} : Bool}, g: {b == True{} : Bool} -> {d == True{} : Bool}, h: {Bool.or(a, b) == True{} : Bool}) -> {Bool.or(c, d) == True{} : Bool}:
  match a c:
    case _ True{}:
      {==}
    case True{} False{}:
      K.ff({d == True{} : Bool}, f({==}))
    case False{} False{}:
      g(h)

def and.i(a: Bool, b: Bool, c: Bool, -d: Bool, f: {a == True{} : Bool} -> {c == True{} : Bool}, g: {b == True{} : Bool} -> {d == True{} : Bool}, h: {Bool.and(a, b) == True{} : Bool}) -> {Bool.and(c, d) == True{} : Bool}:
  match a b c:
    case True{} True{} True{}:
      g({==})
    case True{} True{} False{}:
      K.ff({False{} == True{} : Bool}, f({==}))
    case True{} False{} _:
      K.ff({Bool.and(c, d) == True{} : Bool}, h)
    case False{} _ _:
      K.ff({Bool.and(c, d) == True{} : Bool}, h)

def backing(+b: Maybe<&2, H.Backing>, +k: Nat, +s: Nat, +z: Nat, +s2: Nat, +z2: Nat, +hs: {Nat.is_le(s, s2) == True{} : Bool}, +hz: {Nat.is_le(z2, z) == True{} : Bool}, h: {H.Backing.safe(b, k, s, z) == True{} : Bool}) -> {H.Backing.safe(b, k, s2, z2) == True{} : Bool}:
  match b:
    case Some{H.Backing{Some{+o}, _, +a, +n}}:
      or.i(Bool.not(Nat.is_eq(k, o)) || Nat.is_eq(n, 0n) || Nat.is_le(z, a), Nat.is_le(Nat.add(a, n), s), Bool.not(Nat.is_eq(k, o)) || Nat.is_eq(n, 0n) || Nat.is_le(z2, a), Nat.is_le(Nat.add(a, n), s2),
        e => or.i(Bool.not(Nat.is_eq(k, o)) || Nat.is_eq(n, 0n), Nat.is_le(z, a), Bool.not(Nat.is_eq(k, o)) || Nat.is_eq(n, 0n), Nat.is_le(z2, a), g => g, g => K.le.trans(z2, z, a, hz, g), e),
        e => K.le.trans(Nat.add(a, n), s, s2, e, hs), h)
    case Some{H.Backing{None{}, _, _, _}}:
      {==}
    case None{}:
      {==}

def regions(t: H.Regions(), +k: Nat, +s: Nat, +z: Nat, +s2: Nat, +z2: Nat, +hs: {Nat.is_le(s, s2) == True{} : Bool}, +hz: {Nat.is_le(z2, z) == True{} : Bool}, h: {H.Regions.safe(t, k, s, z) == True{} : Bool}) -> {H.Regions.safe(t, k, s2, z2) == True{} : Bool}:
  match t:
    case Tr.Tree.none{}:
      {==}
    case Tr.Tree.node{+b, +l, +r}:
      and.i(H.Backing.safe(b, k, s, z) && H.Regions.safe(l, k, s, z), H.Regions.safe(r, k, s, z), H.Backing.safe(b, k, s2, z2) && H.Regions.safe(l, k, s2, z2), H.Regions.safe(r, k, s2, z2),
        e => and.i(H.Backing.safe(b, k, s, z), H.Regions.safe(l, k, s, z), H.Backing.safe(b, k, s2, z2), H.Regions.safe(l, k, s2, z2), g => backing(b, k, s, z, s2, z2, hs, hz, g), g => regions(l, k, s, z, s2, z2, hs, hz, g), e),
        e => regions(r, k, s, z, s2, z2, hs, hz, e), h)

def pins(xs: List<&2, H.Pin>, +k: Nat, +s: Nat, +z: Nat, +s2: Nat, +z2: Nat, +hs: {Nat.is_le(s, s2) == True{} : Bool}, +hz: {Nat.is_le(z2, z) == True{} : Bool}, h: {H.Pins.safe(xs, k, s, z) == True{} : Bool}) -> {H.Pins.safe(xs, k, s2, z2) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{H.Pin{+o, +a, +n, _}, +rest}:
      and.i(H.Backing.safe(Some{H.Backing{Some{o}, 0n, a, n}}, k, s, z), H.Pins.safe(rest, k, s, z), H.Backing.safe(Some{H.Backing{Some{o}, 0n, a, n}}, k, s2, z2), H.Pins.safe(rest, k, s2, z2),
        e => backing(Some{H.Backing{Some{o}, 0n, a, n}}, k, s, z, s2, z2, hs, hz, e), e => pins(rest, k, s, z, s2, z2, hs, hz, e), h)

def port(p: Maybe<&2, H.Port>, +k: Nat, +s: Nat, +z: Nat, +s2: Nat, +z2: Nat, +hs: {Nat.is_le(s, s2) == True{} : Bool}, +hz: {Nat.is_le(z2, z) == True{} : Bool}, h: {H.Port.safe(p, k, s, z) == True{} : Bool}) -> {H.Port.safe(p, k, s2, z2) == True{} : Bool}:
  match p:
    case Some{H.Port.running{+xs}}:
      pins(xs, k, s, z, s2, z2, hs, hz, h)
    case Some{H.Port.idle{_}}:
      {==}
    case None{}:
      {==}

def ports(t: H.Ports(), +k: Nat, +s: Nat, +z: Nat, +s2: Nat, +z2: Nat, +hs: {Nat.is_le(s, s2) == True{} : Bool}, +hz: {Nat.is_le(z2, z) == True{} : Bool}, h: {H.Ports.safe(t, k, s, z) == True{} : Bool}) -> {H.Ports.safe(t, k, s2, z2) == True{} : Bool}:
  match t:
    case Tr.Tree.none{}:
      {==}
    case Tr.Tree.node{+b, +l, +r}:
      and.i(H.Port.safe(b, k, s, z) && H.Ports.safe(l, k, s, z), H.Ports.safe(r, k, s, z), H.Port.safe(b, k, s2, z2) && H.Ports.safe(l, k, s2, z2), H.Ports.safe(r, k, s2, z2),
        e => and.i(H.Port.safe(b, k, s, z), H.Ports.safe(l, k, s, z), H.Port.safe(b, k, s2, z2), H.Ports.safe(l, k, s2, z2), g => port(b, k, s, z, s2, z2, hs, hz, g), g => ports(l, k, s, z, s2, z2, hs, hz, g), e),
        e => ports(r, k, s, z, s2, z2, hs, hz, e), h)

def none.fits(-G: Data, +i: Nat, +m: Nat, h: {Nat.is_le(Nat.add(i, 1n+m), 0n) == True{} : Bool}) -> G:
  K.ff(G, (%K.add.succ(i, m) : {Nat.is_le(_, 0n) == True{} : Bool}; h))

# LEMMA: the m bytes from a + i are in the n bytes from a, so they are as safe
def part(+live: H.Live, +a: Nat, n: Nat, +i: Nat, m: Nat, +hi: {Nat.is_le(Nat.add(i, m), n) == True{} : Bool}, h: {H.Live.safe(live, a, n) == True{} : Bool}) -> {H.Live.safe(live, Nat.add(a, i), m) == True{} : Bool}:
  match live n m:
    case H.Live{_, _, _} _ 0n:
      {==}
    case H.Live{+k, +t, +ps} 0n 1n++q:
      none.fits({H.Live.safe(H.Live{k, t, ps}, Nat.add(a, i), 1n+q) == True{} : Bool}, i, q, hi)
    case H.Live{+k, +t, +ps} 1n++p 1n++q:
      +hs = K.le.add(a, i)
      +hz: {Nat.is_le(Nat.add(Nat.add(a, i), 1n+q), Nat.add(a, 1n+p)) == True{} : Bool} =
        (%Equal.sym(Nat, Nat.add(Nat.add(a, i), 1n+q), Nat.add(a, Nat.add(i, 1n+q)), K.add.assoc(a, i, 1n+q)) : {Nat.is_le(_, Nat.add(a, 1n+p)) == True{} : Bool}; K.le.mono(a, Nat.add(i, 1n+q), 1n+p, hi))
      and.i(H.Regions.safe(t, k, a, Nat.add(a, 1n+p)), H.Ports.safe(ps, k, a, Nat.add(a, 1n+p)), H.Regions.safe(t, k, Nat.add(a, i), Nat.add(Nat.add(a, i), 1n+q)), H.Ports.safe(ps, k, Nat.add(a, i), Nat.add(Nat.add(a, i), 1n+q)),
        e => regions(t, k, a, Nat.add(a, 1n+p), Nat.add(a, i), Nat.add(Nat.add(a, i), 1n+q), hs, hz, e), e => ports(ps, k, a, Nat.add(a, 1n+p), Nat.add(a, i), Nat.add(Nat.add(a, i), 1n+q), hs, hz, e), h)

# two bytes, one safe to write and one not, are two bytes
def apart.of(b: Bool, +live: H.Live, +j: Nat, +t: Nat, +hj: {H.Live.safe(live, j, 1n) == False{} : Bool}, +ht: {H.Live.safe(live, t, 1n) == True{} : Bool}, +e: {Nat.is_eq(j, t) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Equal.trans(Bool, True{}, H.Live.safe(live, t, 1n), False{}, Equal.sym(Bool, H.Live.safe(live, t, 1n), True{}, ht), (%K.eq.nat(j, t, e) : {H.Live.safe(live, _, 1n) == False{} : Bool}; hj))

def apart(+live: H.Live, +j: Nat, +t: Nat, +hj: {H.Live.safe(live, j, 1n) == False{} : Bool}, +ht: {H.Live.safe(live, t, 1n) == True{} : Bool}) -> {Nat.is_eq(j, t) == False{} : Bool}:
  apart.of(Nat.is_eq(j, t), live, j, t, hj, ht, {==})
