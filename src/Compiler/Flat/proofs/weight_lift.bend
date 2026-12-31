# flat: a term behind the arguments that wait for it
# ==================================================
#
# The law lift of weight_spec.bend. The code makes a frame that applies the value to the
# arguments, and then runs as with none. When the first two of them are one pair, it takes
# the pair apart before.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../../Shared/proofs/lin.bend as Li
import ./bytes.bend as By
import ../../../Shared/proofs/nums.bend as Nu
import ./weight_place.bend as Pc
import ./weight_low.bend as Lo
import ./weight_spec.bend as Ws

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

# No argument waits
# -----------------

def pot.none(raw: Bool, s: List<&2, Bool>, z: Pc.Size) -> {Nat.is_le(Pc.Low.pot(raw, s, z), Pc.Pot(Nil{}, None{}, False{}, s, z)) == True{} : Bool}:
  match raw:
    case False{}:
      Lo.pot.up(s, z)
    case True{}:
      +z = z
      K.le.refl(Pc.Bare(s, Pc.Size.pick(z, Nu.n264(), Nu.n320(), Nu.n280()), Pc.Size.pick(z, Nu.n170(), Nu.n192(), Nu.n238())))

def pot.tree(s: List<&2, Bool>, z: Pc.Size, -m: List<&2, Word(8n)>) -> {Nat.is_le(Pc.Low.pot(False{}, s, z), Pc.Pot(Nil{}, Some{m}, False{}, s, z)) == True{} : Bool}:
  match s:
    case Nil{}:
      match z:
        case Pc.Size.small{}:
          {==}
        case Pc.Size.mid{}:
          {==}
        case Pc.Size.large{}:
          {==}
    case Con{head, tail}:
      match z:
        case Pc.Size.small{}:
          {==}
        case Pc.Size.mid{}:
          {==}
        case Pc.Size.large{}:
          {==}

def state.calm(k: Nat, late: Bool, z: Pc.Size, h: {late == False{} : Bool}, g: {Nat.is_le(k, 6n) == True{} : Bool}) -> Pc.State(k, late, z):
  %Equal.sym(Bool, late, False{}, h) :
    Pc.State(k, _, z)
  g

def none.at(+z: Pc.Size, +raw: Bool, +s: List<&2, Bool>, +c: Cd.Code, +w: Nat, +e: By.Know, +k: Nat, +late: Bool, h: K.P2(Pc.Is.env(s, e, z), Pc.State(k, late, z)), own: Pc.Low(raw, s, c, w, z)) ->
  {Nat.is_le(Nat.add(Nu.n320(), Nat.add(0n, Nat.add(Pc.Cost(c, z, [e], k, late), Pc.Charge(s)))), Nat.add(w, Pc.Pot(Nil{}, None{}, False{}, s, z))) == True{} : Bool}:
  (he, hk) = h
  Lo.up.le(Nat.add(Nu.n320(), Nat.add(Pc.Cost(c, z, [e], k, late), Pc.Charge(s))), w, Pc.Low.pot(raw, s, z), w, Pc.Pot(Nil{}, None{}, False{}, s, z), own(e, k, late, he, hk), K.le.refl(w), pot.none(raw, s, z))

# the three lists of a code that is in the case tree of a def
def Lists(+s: List<&2, Bool>, +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, +late: Bool, +z: Pc.Size) -> Data:
  K.P2(K.P2(Pc.Is.env(s, e, z), Pc.Is.list(p, z)), K.P2(K.P2({Nat.is_le(By.Price(a, Pc.Size.r(z)), 8n) == True{} : Bool}, {Nat.is_le(k, 6n) == True{} : Bool}), {late == False{} : Bool}))

def tree.at(+z: Pc.Size, +m: List<&2, Word(8n)>, +s: List<&2, Bool>, +c: Cd.Code, +w: Nat, +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, +late: Bool, h: Lists(s, e, p, a, k, late, z), low: Pc.Low(False{}, s, c, w, z)) ->
  {Nat.is_le(Nat.add(Nu.n320(), Nat.add(0n, Nat.add(Pc.Cost(Cd.Code.cut{[Nv.Atom.e()], c}, z, [e, p, a], k, late), Pc.Charge(s)))), Nat.add(w, Pc.Pot(Nil{}, Some{m}, False{}, s, z))) == True{} : Bool}:
  (h1, h2) = h
  (he, _) = h1
  (h3, hl) = h2
  (_, hk) = h3
  Lo.up.le(Nat.add(Nu.n320(), Nat.add(Pc.Cost(c, z, [e], k, late), Pc.Charge(s))), w, Pc.Low.pot(False{}, s, z), w, Pc.Pot(Nil{}, Some{m}, False{}, s, z), low(e, k, late, he, state.calm(k, late, z, hl, hk)), K.le.refl(w), pot.tree(s, z, m))

# An argument waits
# -----------------

def Leaf(+t: Nv.Pend, +rest: List<&2, Nv.Pend>, +me: Pc.Me(), +c: Cd.Code) -> Cd.Code:
  Nv.Pend.leaf(Con{t, rest}, me, c)

# x: the bytes of the code of the term itself, which has the environment list only
def Own(+s: List<&2, Bool>, +c: Cd.Code, +w: Nat, +e: By.Know, +z: Pc.Size) -> Data:
  {Nat.is_le(Nat.add(Nu.n320(), Nat.add(Pc.Cost(c, z, [e], 1n+Pc.Size.r(z), True{}), Pc.Charge(s))), Nat.add(w, Pc.Low.pot(False{}, s, z))) == True{} : Bool}

# Lift the same leaf estimate through either argument frame. Only the
# frame overhead depends on the argument. The environment charge is
# carried unchanged, so it never enters the instruction count.
def leaf.bound(+body: Nat, +frame: Nat, +charge: Nat, +w: Nat, +pot: Nat, +extra: Nat, +budget: Nat,
    own: Le(Nat.add(Nu.n320(), Nat.add(body, charge)), Nat.add(w, pot)),
    cost: Le(frame, Nat.add(extra, body)),
    fits: Le(Nat.add(pot, extra), budget)) ->
  Le(Nat.add(Nu.n320(), Nat.add(frame, charge)), Nat.add(w, budget)):
  Li.lin([body, frame, charge, w, pot, extra, budget],
    [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}},
     Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{0n}}},
     Li.Hy{1n, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}, Li.Ex.v{6n}}],
    Li.Ex.add{Li.Ex.k{Nu.n320()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}},
    Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{6n}},
    {==}, (own, (cost, (fits, {==}))))

# Without an indexed load a frame has a fixed cost on either side of
# the saved continuation. Both frame shapes have this form.
def frame.cost(+before: Nat, +after: Nat, +body: Nat, +k: Nat, +extra: Nat,
    hk: Le(k, 6n),
    fits: Le(Nat.add(before, Nat.add(6n, after)), extra)) ->
  Le(Nat.add(before, Nat.add(k, Nat.add(after, body))), Nat.add(extra, body)):
  Li.lin([before, after, body, k, extra],
    [Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{6n}},
     Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{1n}}}, Li.Ex.v{4n}}],
    Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}},
    Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{2n}},
    {==}, (hk, (fits, {==})))

def arg.extra(z: Pc.Size) -> Nat:
  Pc.Size.pick(z, Nu.n82(), Nu.n90(), Nu.n111())

def arg.fits(s: List<&2, Bool>, z: Pc.Size, +t: Bool, +rest: List<&2, Nv.Pend>, +me: Pc.Me()) ->
  Le(Nat.add(Pc.Low.pot(False{}, s, z), arg.extra(z)), Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, False{}, s, z)):
  match s z:
    case Nil{} Pc.Size.small{}:
      {==}
    case Con{_, _} Pc.Size.small{}:
      {==}
    case Nil{} Pc.Size.mid{}:
      {==}
    case Con{_, _} Pc.Size.mid{}:
      {==}
    case Nil{} Pc.Size.large{}:
      {==}
    case Con{_, _} Pc.Size.large{}:
      {==}

def arg.cost(p: By.Know, z: Pc.Size, late: Bool, +t: Bool, +rest: List<&2, Nv.Pend>, +me: Pc.Me(), +c: Cd.Code, +e: By.Know, +a: By.Know, +k: Nat,
    hp: Pc.Is.list(p, z), hk: Le(k, 6n), hl: {late == False{} : Bool}) ->
  Le(Pc.Cost(Leaf(Nv.Pend.arg{t}, rest, me, c), z, [e, p, a], k, late), Nat.add(arg.extra(z), Pc.Cost(c, z, [e], 1n+Pc.Size.r(z), True{}))):
  match p z late:
    case By.Know.at{+x} Pc.Size.small{} False{}:
      Li.lin([Pc.Cost(c, Pc.Size.small{}, [e], 2n, True{}), k, x],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.k{7n}}],
        Li.Ex.add{Li.Ex.k{Nu.n35()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.k{Nu.n27()}, Li.Ex.v{0n}}}}},
        Li.Ex.add{Li.Ex.k{Nu.n82()}, Li.Ex.v{0n}}, {==}, (hk, (hp, {==})))
    case By.Know.nil{} Pc.Size.small{} False{}:
      frame.cost(Nu.n35(), Nu.n29(), Pc.Cost(c, Pc.Size.small{}, [e], 2n, True{}), k, Nu.n82(), hk, {==})
    case By.Know.list{+u1, +u2} Pc.Size.small{} False{}:
      frame.cost(Nu.n35(), Nu.n36(), Pc.Cost(c, Pc.Size.small{}, [e], 2n, True{}), k, Nu.n82(), hk, {==})
    case By.Know.at{+x} Pc.Size.mid{} False{}:
      Li.lin([Pc.Cost(c, Pc.Size.mid{}, [e], 3n, True{}), k, x],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.k{7n}}],
        Li.Ex.add{Li.Ex.k{Nu.n41()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{9n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.k{Nu.n27()}, Li.Ex.v{0n}}}}},
        Li.Ex.add{Li.Ex.k{Nu.n90()}, Li.Ex.v{0n}}, {==}, (hk, (hp, {==})))
    case By.Know.nil{} Pc.Size.mid{} False{}:
      frame.cost(Nu.n41(), Nu.n29(), Pc.Cost(c, Pc.Size.mid{}, [e], 3n, True{}), k, Nu.n90(), hk, {==})
    case By.Know.list{+u1, +u2} Pc.Size.mid{} False{}:
      frame.cost(Nu.n41(), Nu.n39(), Pc.Cost(c, Pc.Size.mid{}, [e], 3n, True{}), k, Nu.n90(), hk, {==})
    case By.Know.at{+x} Pc.Size.large{} False{}:
      Li.lin([Pc.Cost(c, Pc.Size.large{}, [e], 6n, True{}), k, x],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{6n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.k{7n}}],
        Li.Ex.add{Li.Ex.k{Nu.n57()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{14n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.k{Nu.n27()}, Li.Ex.v{0n}}}}},
        Li.Ex.add{Li.Ex.k{Nu.n111()}, Li.Ex.v{0n}}, {==}, (hk, (hp, {==})))
    case By.Know.nil{} Pc.Size.large{} False{}:
      frame.cost(Nu.n57(), Nu.n29(), Pc.Cost(c, Pc.Size.large{}, [e], 6n, True{}), k, Nu.n111(), hk, {==})
    case By.Know.list{+u1, +u2} Pc.Size.large{} False{}:
      frame.cost(Nu.n57(), Nu.n47(), Pc.Cost(c, Pc.Size.large{}, [e], 6n, True{}), k, Nu.n111(), hk, {==})
    case +p0 +z0 True{}:
      K.ft(Le(Pc.Cost(Leaf(Nv.Pend.arg{t}, rest, me, c), z0, [e, p0, a], k, True{}), Nat.add(arg.extra(z0), Pc.Cost(c, z0, [e], 1n+Pc.Size.r(z0), True{}))), hl)
    case By.Know.lab{} +z0 False{}:
      K.ff(Le(Pc.Cost(Leaf(Nv.Pend.arg{t}, rest, me, c), z0, [e, By.Know.lab{}, a], k, False{}), Nat.add(arg.extra(z0), Pc.Cost(c, z0, [e], 1n+Pc.Size.r(z0), True{}))), hp)
    case By.Know.imm{} +z0 False{}:
      K.ff(Le(Pc.Cost(Leaf(Nv.Pend.arg{t}, rest, me, c), z0, [e, By.Know.imm{}, a], k, False{}), Nat.add(arg.extra(z0), Pc.Cost(c, z0, [e], 1n+Pc.Size.r(z0), True{}))), hp)

def arg(p: By.Know, s: List<&2, Bool>, z: Pc.Size, late: Bool, +t: Bool, +rest: List<&2, Nv.Pend>, +me: Pc.Me(), +c: Cd.Code, +w: Nat, +e: By.Know, +a: By.Know, +k: Nat, own: Own(s, c, w, e, z), hp: Pc.Is.list(p, z), hk: {Nat.is_le(k, 6n) == True{} : Bool}, hl: {late == False{} : Bool}) ->
  {Nat.is_le(Nat.add(Nu.n320(), Nat.add(0n, Nat.add(Pc.Cost(Leaf(Nv.Pend.arg{t}, rest, me, c), z, [e, p, a], k, late), Pc.Charge(s)))), Nat.add(w, Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, False{}, s, z))) == True{} : Bool}:
  +s0 = s
  +z0 = z
  +p0 = p
  +late0 = late
  leaf.bound(Pc.Cost(c, z0, [e], 1n+Pc.Size.r(z0), True{}), Pc.Cost(Leaf(Nv.Pend.arg{t}, rest, me, c), z0, [e, p0, a], k, late0), Pc.Charge(s0), w,
    Pc.Low.pot(False{}, s0, z0), arg.extra(z0), Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, False{}, s0, z0),
    own, arg.cost(p0, z0, late0, t, rest, me, c, e, a, k, hp, hk, hl), arg.fits(s0, z0, t, rest, me))

def two.extra(z: Pc.Size) -> Nat:
  Pc.Size.pick(z, Nu.n241(), Nu.n278(), Nu.n386())

def two.fits(s: List<&2, Bool>, z: Pc.Size, +t: Bool, +rest: List<&2, Nv.Pend>, +me: Pc.Me()) ->
  Le(Nat.add(Pc.Low.pot(False{}, s, z), two.extra(z)), Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, False{}, s, z)):
  match s z:
    case Nil{} Pc.Size.small{}:
      {==}
    case Con{_, _} Pc.Size.small{}:
      {==}
    case Nil{} Pc.Size.mid{}:
      {==}
    case Con{_, _} Pc.Size.mid{}:
      {==}
    case Nil{} Pc.Size.large{}:
      {==}
    case Con{_, _} Pc.Size.large{}:
      {==}

def two.cost(p: By.Know, z: Pc.Size, late: Bool, +t: Bool, +rest: List<&2, Nv.Pend>, +me: Pc.Me(), +c: Cd.Code, +e: By.Know, +a: By.Know, +k: Nat,
    hp: Pc.Is.list(p, z), hk: Le(k, 6n), hl: {late == False{} : Bool}) ->
  Le(Pc.Cost(Leaf(Nv.Pend.two{t}, rest, me, c), z, [e, p, a], k, late), Nat.add(two.extra(z), Pc.Cost(c, z, [e], 1n+Pc.Size.r(z), True{}))):
  match p z late:
    case By.Know.at{+x} Pc.Size.small{} False{}:
      Li.lin([Pc.Cost(c, Pc.Size.small{}, [e], 2n, True{}), k, x],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{6n}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{7n}}],
        Li.Ex.add{Li.Ex.k{Nu.n16()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.k{Nu.n167()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{Nu.n36()}, Li.Ex.v{0n}}}}}},
        Li.Ex.add{Li.Ex.k{Nu.n241()}, Li.Ex.v{0n}}, {==}, (hk, (hp, {==})))
    case By.Know.nil{} Pc.Size.small{} False{}:
      frame.cost(Nu.n199(), Nu.n36(), Pc.Cost(c, Pc.Size.small{}, [e], 2n, True{}), k, Nu.n241(), hk, {==})
    case By.Know.list{+u1, +u2} Pc.Size.small{} False{}:
      (p1, p2) = hp
      Li.lin([Pc.Cost(c, Pc.Size.small{}, [e], 2n, True{}), k, By.Price(u1, 1n), By.Price(u2, 1n)],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{6n}}, Li.Hy{3n, Li.Ex.v{2n}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{8n}}],
        Li.Ex.add{Li.Ex.k{Nu.n64()}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.k{14n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{Nu.n81()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{Nu.n36()}, Li.Ex.v{0n}}}}}}}},
        Li.Ex.add{Li.Ex.k{Nu.n241()}, Li.Ex.v{0n}}, {==}, (hk, (p1, (Lo.list.price(u2, Pc.Size.small{}, p2), {==}))))
    case By.Know.at{+x} Pc.Size.mid{} False{}:
      Li.lin([Pc.Cost(c, Pc.Size.mid{}, [e], 3n, True{}), k, x],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{6n}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{7n}}],
        Li.Ex.add{Li.Ex.k{Nu.n20()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.k{Nu.n197()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{Nu.n39()}, Li.Ex.v{0n}}}}}},
        Li.Ex.add{Li.Ex.k{Nu.n278()}, Li.Ex.v{0n}}, {==}, (hk, (hp, {==})))
    case By.Know.nil{} Pc.Size.mid{} False{}:
      frame.cost(Nu.n233(), Nu.n39(), Pc.Cost(c, Pc.Size.mid{}, [e], 3n, True{}), k, Nu.n278(), hk, {==})
    case By.Know.list{+u1, +u2} Pc.Size.mid{} False{}:
      (p1, p2) = hp
      Li.lin([Pc.Cost(c, Pc.Size.mid{}, [e], 3n, True{}), k, By.Price(u1, 2n), By.Price(u2, 2n)],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{6n}}, Li.Hy{3n, Li.Ex.v{2n}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{8n}}],
        Li.Ex.add{Li.Ex.k{Nu.n70()}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.k{Nu.n17()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{Nu.n98()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{Nu.n39()}, Li.Ex.v{0n}}}}}}}},
        Li.Ex.add{Li.Ex.k{Nu.n278()}, Li.Ex.v{0n}}, {==}, (hk, (p1, (Lo.list.price(u2, Pc.Size.mid{}, p2), {==}))))
    case By.Know.at{+x} Pc.Size.large{} False{}:
      Li.lin([Pc.Cost(c, Pc.Size.large{}, [e], 6n, True{}), k, x],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{6n}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.k{7n}}],
        Li.Ex.add{Li.Ex.k{Nu.n32()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.k{Nu.n285()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.v{0n}}}}}},
        Li.Ex.add{Li.Ex.k{Nu.n386()}, Li.Ex.v{0n}}, {==}, (hk, (hp, {==})))
    case By.Know.nil{} Pc.Size.large{} False{}:
      frame.cost(Nu.n333(), Nu.n47(), Pc.Cost(c, Pc.Size.large{}, [e], 6n, True{}), k, Nu.n386(), hk, {==})
    case By.Know.list{+u1, +u2} Pc.Size.large{} False{}:
      (p1, p2) = hp
      Li.lin([Pc.Cost(c, Pc.Size.large{}, [e], 6n, True{}), k, By.Price(u1, 5n), By.Price(u2, 5n)],
        [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{6n}}, Li.Hy{3n, Li.Ex.v{2n}, Li.Ex.k{10n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.k{8n}}],
        Li.Ex.add{Li.Ex.k{Nu.n88()}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.k{Nu.n26()}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{Nu.n147()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{Nu.n47()}, Li.Ex.v{0n}}}}}}}},
        Li.Ex.add{Li.Ex.k{Nu.n386()}, Li.Ex.v{0n}}, {==}, (hk, (p1, (Lo.list.price(u2, Pc.Size.large{}, p2), {==}))))
    case +p0 +z0 True{}:
      K.ft(Le(Pc.Cost(Leaf(Nv.Pend.two{t}, rest, me, c), z0, [e, p0, a], k, True{}), Nat.add(two.extra(z0), Pc.Cost(c, z0, [e], 1n+Pc.Size.r(z0), True{}))), hl)
    case By.Know.lab{} +z0 False{}:
      K.ff(Le(Pc.Cost(Leaf(Nv.Pend.two{t}, rest, me, c), z0, [e, By.Know.lab{}, a], k, False{}), Nat.add(two.extra(z0), Pc.Cost(c, z0, [e], 1n+Pc.Size.r(z0), True{}))), hp)
    case By.Know.imm{} +z0 False{}:
      K.ff(Le(Pc.Cost(Leaf(Nv.Pend.two{t}, rest, me, c), z0, [e, By.Know.imm{}, a], k, False{}), Nat.add(two.extra(z0), Pc.Cost(c, z0, [e], 1n+Pc.Size.r(z0), True{}))), hp)

def two(p: By.Know, s: List<&2, Bool>, z: Pc.Size, late: Bool, +t: Bool, +rest: List<&2, Nv.Pend>, +me: Pc.Me(), +c: Cd.Code, +w: Nat, +e: By.Know, +a: By.Know, +k: Nat, own: Own(s, c, w, e, z), hp: Pc.Is.list(p, z), hk: {Nat.is_le(k, 6n) == True{} : Bool}, hl: {late == False{} : Bool}) ->
  {Nat.is_le(Nat.add(Nu.n320(), Nat.add(0n, Nat.add(Pc.Cost(Leaf(Nv.Pend.two{t}, rest, me, c), z, [e, p, a], k, late), Pc.Charge(s)))), Nat.add(w, Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, False{}, s, z))) == True{} : Bool}:
  +s0 = s
  +z0 = z
  +p0 = p
  +late0 = late
  leaf.bound(Pc.Cost(c, z0, [e], 1n+Pc.Size.r(z0), True{}), Pc.Cost(Leaf(Nv.Pend.two{t}, rest, me, c), z0, [e, p0, a], k, late0), Pc.Charge(s0), w,
    Pc.Low.pot(False{}, s0, z0), two.extra(z0), Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, False{}, s0, z0),
    own, two.cost(p0, z0, late0, t, rest, me, c, e, a, k, hp, hk, hl), two.fits(s0, z0, t, rest, me))

def state.new(z: Pc.Size) -> Pc.State(1n+Pc.Size.r(z), True{}, z):
  K.le.refl(Pc.Size.pick(z, 1n, 2n, 5n))

def arg.at(+z: Pc.Size, +t: Bool, +rest: List<&2, Nv.Pend>, +me: Pc.Me(), +s: List<&2, Bool>, +c: Cd.Code, +w: Nat, +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, +late: Bool, h: Lists(s, e, p, a, k, late, z), low: Pc.Low(False{}, s, c, w, z)) ->
  {Nat.is_le(Nat.add(Nu.n320(), Nat.add(0n, Nat.add(Pc.Cost(Leaf(Nv.Pend.arg{t}, rest, me, c), z, [e, p, a], k, late), Pc.Charge(s)))), Nat.add(w, Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, False{}, s, z))) == True{} : Bool}:
  (h1, h2) = h
  (he, hp) = h1
  (h3, hl) = h2
  (_, hk) = h3
  arg(p, s, z, late, t, rest, me, c, w, e, a, k, low(e, 1n+Pc.Size.r(z), True{}, he, state.new(z)), hp, hk, hl)

def two.at(+z: Pc.Size, +t: Bool, +rest: List<&2, Nv.Pend>, +me: Pc.Me(), +s: List<&2, Bool>, +c: Cd.Code, +w: Nat, +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, +late: Bool, h: Lists(s, e, p, a, k, late, z), low: Pc.Low(False{}, s, c, w, z)) ->
  {Nat.is_le(Nat.add(Nu.n320(), Nat.add(0n, Nat.add(Pc.Cost(Leaf(Nv.Pend.two{t}, rest, me, c), z, [e, p, a], k, late), Pc.Charge(s)))), Nat.add(w, Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, False{}, s, z))) == True{} : Bool}:
  (h1, h2) = h
  (he, hp) = h1
  (h3, hl) = h2
  (_, hk) = h3
  two(p, s, z, late, t, rest, me, c, w, e, a, k, low(e, 1n+Pc.Size.r(z), True{}, he, state.new(z)), hp, hk, hl)

# the code of a leaf is the same as a raw one
def leaf(raw: Bool, -ds: List<&2, Nv.Pend>, -me: Pc.Me(), -s: List<&2, Bool>, -c: Cd.Code, -w: Nat, -z: Pc.Size, h: Pc.Claim(ds, me, False{}, 0n, s, c, w, z)) -> Pc.Claim(ds, me, False{}, 0n, s, Pc.Out.of(raw, Nv.Out.value(s, c)), w, z):
  match raw:
    case False{}:
      h
    case True{}:
      h

def Ws.lift(z, ds, me, raw, o, w, pends, own, low):
  match ds me o:
    case Nil{} None{} +o0:
      +e => +p => +a => +k => +late => h => none.at(z, raw, Pc.Out.needs(o0), Pc.Out.of(raw, o0), w, e, k, late, h, own)
    case Nil{} Some{+m} Nv.Out{+s, +c, _, _, _}:
      leaf(raw, Nil{}, Some{m}, s, Cd.Code.cut{[Nv.Atom.e()], c}, w, z, +e => +p => +a => +k => +late => h => tree.at(z, m, s, c, w, e, p, a, k, late, h, low))
    case Con{Nv.Pend.arg{+t}, +rest} +me0 Nv.Out{+s, +c, _, _, _}:
      leaf(raw, Con{Nv.Pend.arg{t}, rest}, me0, s, Leaf(Nv.Pend.arg{t}, rest, me0, c), w, z, +e => +p => +a => +k => +late => h => arg.at(z, t, rest, me0, s, c, w, e, p, a, k, late, h, low))
    case Con{Nv.Pend.two{+t}, +rest} +me0 Nv.Out{+s, +c, _, _, _}:
      leaf(raw, Con{Nv.Pend.two{t}, rest}, me0, s, Leaf(Nv.Pend.two{t}, rest, me0, c), w, z, +e => +p => +a => +k => +late => h => two.at(z, t, rest, me0, s, c, w, e, p, a, k, late, h, low))
    case Con{Nv.Pend.field{+t}, +rest} +me0 +o0:
      K.ff(Pc.Claim(Con{Nv.Pend.field{t}, rest}, me0, False{}, 0n, Pc.Out.needs(Nv.Out.leaf(Con{Nv.Pend.field{t}, rest}, me0, o0)), Pc.Out.of(raw, Nv.Out.leaf(Con{Nv.Pend.field{t}, rest}, me0, o0)), w, z), pends)
    case Con{Nv.Pend.fields{+n, +t}, +rest} +me0 +o0:
      K.ff(Pc.Claim(Con{Nv.Pend.fields{n, t}, rest}, me0, False{}, 0n, Pc.Out.needs(Nv.Out.leaf(Con{Nv.Pend.fields{n, t}, rest}, me0, o0)), Pc.Out.of(raw, Nv.Out.leaf(Con{Nv.Pend.fields{n, t}, rest}, me0, o0)), w, z), pends)
