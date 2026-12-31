# A guard that forbids nothing
# ============================
#
# The premise of raw_loop.bend is a function, which a proof can use once. LEMMA free.of: one use of it, at a place past each range,
# is enough. LEMMA live.safe: then every access is safe, and this fact can be used many times.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../host.bend as H
import ./safe.bend as Sa

# past the start of each range
def back.top(b: Maybe<&2, H.Backing>) -> Nat:
  match b:
    case Some{H.Backing{_, _, a, _}}: 1n+a
    case None{}: 0n

def regions.top(t: H.Regions()) -> Nat:
  match t:
    case Tr.Tree.none{}: 0n
    case Tr.Tree.node{b, l, r}: Nat.add(back.top(b), Nat.add(regions.top(l), regions.top(r)))

def pins.top(xs: List<&2, H.Pin>) -> Nat:
  match xs:
    case Nil{}: 0n
    case Con{H.Pin{_, a, _, _}, rest}: Nat.add(1n+a, pins.top(rest))

def port.top(p: Maybe<&2, H.Port>) -> Nat:
  match p:
    case Some{H.Port.running{pins}}: pins.top(pins)
    case Some{H.Port.idle{_}}: 0n
    case None{}: 0n

def ports.top(ps: H.Ports()) -> Nat:
  match ps:
    case Tr.Tree.none{}: 0n
    case Tr.Tree.node{p, l, r}: Nat.add(port.top(p), Nat.add(ports.top(l), ports.top(r)))

def past(t: H.Regions(), ps: H.Ports()) -> Nat:
  1n+Nat.add(regions.top(t), ports.top(ps))

def Free(k: Nat, +t: H.Regions(), +ps: H.Ports()) -> Data:
  {H.Live.safe(H.Live{k, t, ps}, 0n, past(t, ps)) == True{} : Bool}

# Sums
# ----

def le.one(+a: Nat, +b: Nat, +z: Nat, h: {Nat.is_le(Nat.add(a, b), z) == True{} : Bool}) -> {Nat.is_le(a, z) == True{} : Bool}:
  K.le.trans(a, Nat.add(a, b), z, K.le.add(a, b), h)

def le.two(+a: Nat, +b: Nat, +z: Nat, h: {Nat.is_le(Nat.add(a, b), z) == True{} : Bool}) -> {Nat.is_le(b, z) == True{} : Bool}:
  K.le.trans(b, Nat.add(a, b), z, K.le.right(a, b), h)

# Each range
# ----------

def or.only(a: Bool, -c: Bool, -d: Bool, -x: Bool, -y: Bool, ec: {c == False{} : Bool}, ed: {d == False{} : Bool}, h: {(a || False{} || c || d) == True{} : Bool}) -> {(a || False{} || x || y) == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: K.ff({(False{} || False{} || x || y) == True{} : Bool}, (%ed : {(False{} || False{} || False{} || _) == True{} : Bool}; %ec : {(False{} || False{} || _ || d) == True{} : Bool}; h))

def back.all(b: Maybe<&2, H.Backing>, +k: Nat, +z: Nat, le: {Nat.is_le(back.top(b), z) == True{} : Bool}, h: {H.Backing.safe(b, k, 0n, z) == True{} : Bool}, +s: Nat, +e: Nat) -> {H.Backing.safe(b, k, s, e) == True{} : Bool}:
  match b:
    case None{}: {==}
    case Some{H.Backing{None{}, _, _, _}}: {==}
    case Some{H.Backing{Some{+o}, _, +a, 0n}}:
      %Equal.sym(Bool, (Bool.not(Nat.is_eq(k, o)) || True{}), True{}, K.or.t(Bool.not(Nat.is_eq(k, o)))) : {(_ || Nat.is_le(e, a) || Nat.is_le(Nat.add(a, 0n), s)) == True{} : Bool}
      {==}
    case Some{H.Backing{Some{+o}, _, +a, 1n+(+m)}}:
      or.only(Bool.not(Nat.is_eq(k, o)), Nat.is_le(z, a), Nat.is_le(Nat.add(a, 1n+m), 0n), Nat.is_le(e, a), Nat.is_le(Nat.add(a, 1n+m), s), Sa.le.no(1n+a, z, le),
        (%Equal.sym(Nat, Nat.add(a, 1n+m), 1n+Nat.add(a, m), K.add.succ(a, m)) : {Nat.is_le(_, 0n) == False{} : Bool}; {==}), h)

def regions.all(t: H.Regions(), +k: Nat, +z: Nat, +le: {Nat.is_le(regions.top(t), z) == True{} : Bool}, +h: {H.Regions.safe(t, k, 0n, z) == True{} : Bool}, +s: Nat, +e: Nat) -> {H.Regions.safe(t, k, s, e) == True{} : Bool}:
  match t:
    case Tr.Tree.none{}: {==}
    case Tr.Tree.node{+b, +l, +r}:
      +x = H.Backing.safe(b, k, 0n, z)
      +y = H.Regions.safe(l, k, 0n, z)
      +w = H.Regions.safe(r, k, 0n, z)
      +xy = K.and.l((x && y), w, h)
      +lr = le.two(back.top(b), Nat.add(regions.top(l), regions.top(r)), z, le)
      K.and.i((H.Backing.safe(b, k, s, e) && H.Regions.safe(l, k, s, e)), H.Regions.safe(r, k, s, e),
        K.and.i(H.Backing.safe(b, k, s, e), H.Regions.safe(l, k, s, e),
          back.all(b, k, z, le.one(back.top(b), Nat.add(regions.top(l), regions.top(r)), z, le), K.and.l(x, y, xy), s, e),
          regions.all(l, k, z, le.one(regions.top(l), regions.top(r), z, lr), K.and.r(x, y, xy), s, e)),
        regions.all(r, k, z, le.two(regions.top(l), regions.top(r), z, lr), K.and.r((x && y), w, h), s, e))

def pins.all(xs: List<&2, H.Pin>, +k: Nat, +z: Nat, +le: {Nat.is_le(pins.top(xs), z) == True{} : Bool}, +h: {H.Pins.safe(xs, k, 0n, z) == True{} : Bool}, +s: Nat, +e: Nat) -> {H.Pins.safe(xs, k, s, e) == True{} : Bool}:
  match xs:
    case Nil{}: {==}
    case Con{H.Pin{+o, +a, +n, _}, +rest}:
      K.and.i(H.Backing.safe(Some{H.Backing{Some{o}, 0n, a, n}}, k, s, e), H.Pins.safe(rest, k, s, e),
        back.all(Some{H.Backing{Some{o}, 0n, a, n}}, k, z, le.one(1n+a, pins.top(rest), z, le), K.and.l(H.Backing.safe(Some{H.Backing{Some{o}, 0n, a, n}}, k, 0n, z), H.Pins.safe(rest, k, 0n, z), h), s, e),
        pins.all(rest, k, z, le.two(1n+a, pins.top(rest), z, le), K.and.r(H.Backing.safe(Some{H.Backing{Some{o}, 0n, a, n}}, k, 0n, z), H.Pins.safe(rest, k, 0n, z), h), s, e))

def port.all(p: Maybe<&2, H.Port>, +k: Nat, +z: Nat, le: {Nat.is_le(port.top(p), z) == True{} : Bool}, h: {H.Port.safe(p, k, 0n, z) == True{} : Bool}, +s: Nat, +e: Nat) -> {H.Port.safe(p, k, s, e) == True{} : Bool}:
  match p:
    case None{}: {==}
    case Some{H.Port.idle{_}}: {==}
    case Some{H.Port.running{+pins}}: pins.all(pins, k, z, le, h, s, e)

def ports.all(t: H.Ports(), +k: Nat, +z: Nat, +le: {Nat.is_le(ports.top(t), z) == True{} : Bool}, +h: {H.Ports.safe(t, k, 0n, z) == True{} : Bool}, +s: Nat, +e: Nat) -> {H.Ports.safe(t, k, s, e) == True{} : Bool}:
  match t:
    case Tr.Tree.none{}: {==}
    case Tr.Tree.node{+b, +l, +r}:
      +x = H.Port.safe(b, k, 0n, z)
      +y = H.Ports.safe(l, k, 0n, z)
      +w = H.Ports.safe(r, k, 0n, z)
      +xy = K.and.l((x && y), w, h)
      +lr = le.two(port.top(b), Nat.add(ports.top(l), ports.top(r)), z, le)
      K.and.i((H.Port.safe(b, k, s, e) && H.Ports.safe(l, k, s, e)), H.Ports.safe(r, k, s, e),
        K.and.i(H.Port.safe(b, k, s, e), H.Ports.safe(l, k, s, e),
          port.all(b, k, z, le.one(port.top(b), Nat.add(ports.top(l), ports.top(r)), z, le), K.and.l(x, y, xy), s, e),
          ports.all(l, k, z, le.one(ports.top(l), ports.top(r), z, lr), K.and.r(x, y, xy), s, e)),
        ports.all(r, k, z, le.two(ports.top(l), ports.top(r), z, lr), K.and.r((x && y), w, h), s, e))

# LEMMA
def free.of(+k: Nat, +t: H.Regions(), +ps: H.Ports(), h: @+a: Nat -> @+n: Nat -> {H.Live.safe(H.Live{k, t, ps}, a, n) == True{} : Bool}) -> Free(k, t, ps):
  h(0n)(past(t, ps))

# LEMMA
def live.safe(+k: Nat, +t: H.Regions(), +ps: H.Ports(), +h: Free(k, t, ps), +a: Nat, n: Nat) -> {H.Live.safe(H.Live{k, t, ps}, a, n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+(+m):
      +z = past(t, ps)
      +e = Nat.add(a, 1n+m)
      +le = K.le.succ(Nat.add(regions.top(t), ports.top(ps)), Nat.add(regions.top(t), ports.top(ps)), K.le.refl(Nat.add(regions.top(t), ports.top(ps))))
      K.and.i(H.Regions.safe(t, k, a, e), H.Ports.safe(ps, k, a, e),
        regions.all(t, k, z, le.one(regions.top(t), ports.top(ps), z, le), K.and.l(H.Regions.safe(t, k, 0n, z), H.Ports.safe(ps, k, 0n, z), h), a, e),
        ports.all(ps, k, z, le.two(regions.top(t), ports.top(ps), z, le), K.and.r(H.Regions.safe(t, k, 0n, z), H.Ports.safe(ps, k, 0n, z), h), a, e))

def none.safe(-k: Nat, -a: Nat, n: Nat) -> {H.Live.safe(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, a, n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+_: {==}

# LEMMA: such a guard says the same as the one of a machine without ranges
def live.same(+k: Nat, +t: H.Regions(), +ps: H.Ports(), +h: Free(k, t, ps), +a: Nat, +n: Nat) -> {H.Live.safe(H.Live{k, t, ps}, a, n) == H.Live.safe(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, a, n) : Bool}:
  Equal.trans(Bool, H.Live.safe(H.Live{k, t, ps}, a, n), True{}, H.Live.safe(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, a, n), live.safe(k, t, ps, h, a, n),
    Equal.sym(Bool, H.Live.safe(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, a, n), True{}, none.safe(k, a, n)))
