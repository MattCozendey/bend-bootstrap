# flat: a term behind the arguments that wait for it
# ==================================================
#
# The law lift of weight_spec.bend. The code makes a frame that applies the value to the
# arguments, and then runs as with none. When the first two of them are one pair, it takes
# the pair apart before.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../../Shared/proofs/lin.bend as L
import ./bytes.bend as By
import ./weight_nums.bend as Nu
import ./weight_place.bend as Pc
import ./weight_low.bend as Lo
import ./weight_spec.bend as Ws

# No argument waits
# -----------------

def pot.none(raw: Bool, s: List<&2, Bool>, z: Pc.Size) -> {Nat.is_le(Pc.Low.pot(raw, s, z), Pc.Pot(Nil{}, None{}, False{}, s, z)) == True{} : Bool}:
  match raw:
    case False{}:
      Lo.pot.up(s, z)
    case True{}:
      +z = z
      K.le.refl(Pc.Bare(s, Pc.Size.pick(z, 264n, 320n, 280n), Pc.Size.pick(z, 170n, 192n, 238n)))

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
  {Nat.is_le(Nat.add(320n, Nat.add(0n, Nat.add(Pc.Cost(c, z, [e], k, late), Pc.Charge(s)))), Nat.add(w, Pc.Pot(Nil{}, None{}, False{}, s, z))) == True{} : Bool}:
  (he, hk) = h
  Lo.up.le(Nat.add(320n, Nat.add(Pc.Cost(c, z, [e], k, late), Pc.Charge(s))), w, Pc.Low.pot(raw, s, z), w, Pc.Pot(Nil{}, None{}, False{}, s, z), own(e, k, late, he, hk), K.le.refl(w), pot.none(raw, s, z))

# the three lists of a code that is in the case tree of a def
def Lists(+s: List<&2, Bool>, +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, +late: Bool, +z: Pc.Size) -> Data:
  K.P2(K.P2(Pc.Is.env(s, e, z), Pc.Is.list(p, z)), K.P2(K.P2({Nat.is_le(By.Price(a, Pc.Size.r(z)), 8n) == True{} : Bool}, {Nat.is_le(k, 6n) == True{} : Bool}), {late == False{} : Bool}))

def tree.at(+z: Pc.Size, +m: List<&2, Word(8n)>, +s: List<&2, Bool>, +c: Cd.Code, +w: Nat, +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, +late: Bool, h: Lists(s, e, p, a, k, late, z), low: Pc.Low(False{}, s, c, w, z)) ->
  {Nat.is_le(Nat.add(320n, Nat.add(0n, Nat.add(Pc.Cost(Cd.Code.cut{[Nv.Atom.e()], c}, z, [e, p, a], k, late), Pc.Charge(s)))), Nat.add(w, Pc.Pot(Nil{}, Some{m}, False{}, s, z))) == True{} : Bool}:
  (h1, h2) = h
  (he, _) = h1
  (h3, hl) = h2
  (_, hk) = h3
  Lo.up.le(Nat.add(320n, Nat.add(Pc.Cost(c, z, [e], k, late), Pc.Charge(s))), w, Pc.Low.pot(False{}, s, z), w, Pc.Pot(Nil{}, Some{m}, False{}, s, z), low(e, k, late, he, state.calm(k, late, z, hl, hk)), K.le.refl(w), pot.tree(s, z, m))

# An argument waits
# -----------------

def Leaf(+t: Nv.Pend, +rest: List<&2, Nv.Pend>, +me: Pc.Me(), +c: Cd.Code) -> Cd.Code:
  Nv.Pend.leaf(Con{t, rest}, me, c)

# x: the bytes of the code of the term itself, which has the environment list only
def Own(+s: List<&2, Bool>, +c: Cd.Code, +w: Nat, +e: By.Know, +z: Pc.Size) -> Data:
  {Nat.is_le(Nat.add(320n, Nat.add(Pc.Cost(c, z, [e], 1n+Pc.Size.r(z), True{}), Pc.Charge(s))), Nat.add(w, Pc.Low.pot(False{}, s, z))) == True{} : Bool}

def arg(p: By.Know, s: List<&2, Bool>, z: Pc.Size, late: Bool, +t: Bool, +rest: List<&2, Nv.Pend>, +me: Pc.Me(), +c: Cd.Code, +w: Nat, +e: By.Know, +a: By.Know, +k: Nat, own: Own(s, c, w, e, z), hp: Pc.Is.list(p, z), hk: {Nat.is_le(k, 6n) == True{} : Bool}, hl: {late == False{} : Bool}) ->
  {Nat.is_le(Nat.add(320n, Nat.add(0n, Nat.add(Pc.Cost(Leaf(Nv.Pend.arg{t}, rest, me, c), z, [e, p, a], k, late), Pc.Charge(s)))), Nat.add(w, Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, False{}, s, z))) == True{} : Bool}:
  match p s z late:
    case By.Know.at{+x} Nil{} Pc.Size.small{} False{}:
      L.le([Pc.Cost(c, Pc.Size.small{}, [e], 2n, True{}), w, k, x], [L.F{L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.V{1n}, L.C{Nu.n160()}}}, L.F{L.V{2n}, L.C{6n}}, L.F{L.V{3n}, L.C{7n}}], L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.P{L.C{Nu.n35()}, L.P{L.V{2n}, L.P{L.P{L.C{7n}, L.P{L.V{3n}, L.C{0n}}}, L.P{L.C{Nu.n27()}, L.V{0n}}}}}, L.C{0n}}}}, L.P{L.V{1n}, L.C{Nu.n246()}}, (own, (hk, (hp, {==}))))
    case By.Know.nil{} Nil{} Pc.Size.small{} False{}:
      L.le([Pc.Cost(c, Pc.Size.small{}, [e], 2n, True{}), w, k], [L.F{L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.V{1n}, L.C{Nu.n160()}}}, L.F{L.V{2n}, L.C{6n}}], L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.P{L.C{Nu.n35()}, L.P{L.V{2n}, L.P{L.C{0n}, L.P{L.C{29n}, L.V{0n}}}}}, L.C{0n}}}}, L.P{L.V{1n}, L.C{Nu.n246()}}, (own, (hk, {==})))
    case By.Know.list{+u1, +u2} Nil{} Pc.Size.small{} False{}:
      L.le([Pc.Cost(c, Pc.Size.small{}, [e], 2n, True{}), w, k], [L.F{L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.V{1n}, L.C{Nu.n160()}}}, L.F{L.V{2n}, L.C{6n}}], L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.P{L.C{Nu.n35()}, L.P{L.V{2n}, L.P{L.C{9n}, L.P{L.C{Nu.n27()}, L.V{0n}}}}}, L.C{0n}}}}, L.P{L.V{1n}, L.C{Nu.n246()}}, (own, (hk, {==})))
    case By.Know.at{+x} Con{+b, +rs} Pc.Size.small{} False{}:
      L.le([Pc.Cost(c, Pc.Size.small{}, [e], 2n, True{}), Pc.Len(rs), w, k, x], [L.F{L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.B{Nu.n256(), L.V{1n}}}}, L.P{L.V{2n}, L.C{25n}}}, L.F{L.V{3n}, L.C{6n}}, L.F{L.V{4n}, L.C{7n}}], L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.P{L.C{Nu.n35()}, L.P{L.V{3n}, L.P{L.P{L.C{7n}, L.P{L.V{4n}, L.C{0n}}}, L.P{L.C{Nu.n27()}, L.V{0n}}}}}, L.B{Nu.n256(), L.V{1n}}}}}, L.P{L.V{2n}, L.C{Nu.n246()}}, (own, (hk, (hp, {==}))))
    case By.Know.nil{} Con{+b, +rs} Pc.Size.small{} False{}:
      L.le([Pc.Cost(c, Pc.Size.small{}, [e], 2n, True{}), Pc.Len(rs), w, k], [L.F{L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.B{Nu.n256(), L.V{1n}}}}, L.P{L.V{2n}, L.C{25n}}}, L.F{L.V{3n}, L.C{6n}}], L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.P{L.C{Nu.n35()}, L.P{L.V{3n}, L.P{L.C{0n}, L.P{L.C{29n}, L.V{0n}}}}}, L.B{Nu.n256(), L.V{1n}}}}}, L.P{L.V{2n}, L.C{Nu.n246()}}, (own, (hk, {==})))
    case By.Know.list{+u1, +u2} Con{+b, +rs} Pc.Size.small{} False{}:
      L.le([Pc.Cost(c, Pc.Size.small{}, [e], 2n, True{}), Pc.Len(rs), w, k], [L.F{L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.B{Nu.n256(), L.V{1n}}}}, L.P{L.V{2n}, L.C{25n}}}, L.F{L.V{3n}, L.C{6n}}], L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.P{L.C{Nu.n35()}, L.P{L.V{3n}, L.P{L.C{9n}, L.P{L.C{Nu.n27()}, L.V{0n}}}}}, L.B{Nu.n256(), L.V{1n}}}}}, L.P{L.V{2n}, L.C{Nu.n246()}}, (own, (hk, {==})))
    case By.Know.at{+x} Nil{} Pc.Size.mid{} False{}:
      L.le([Pc.Cost(c, Pc.Size.mid{}, [e], 3n, True{}), w, k, x], [L.F{L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.V{1n}, L.C{Nu.n164()}}}, L.F{L.V{2n}, L.C{6n}}, L.F{L.V{3n}, L.C{7n}}], L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.P{L.C{Nu.n41()}, L.P{L.V{2n}, L.P{L.P{L.C{9n}, L.P{L.V{3n}, L.C{0n}}}, L.P{L.C{Nu.n27()}, L.V{0n}}}}}, L.C{0n}}}}, L.P{L.V{1n}, L.C{261n}}, (own, (hk, (hp, {==}))))
    case By.Know.nil{} Nil{} Pc.Size.mid{} False{}:
      L.le([Pc.Cost(c, Pc.Size.mid{}, [e], 3n, True{}), w, k], [L.F{L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.V{1n}, L.C{Nu.n164()}}}, L.F{L.V{2n}, L.C{6n}}], L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.P{L.C{Nu.n41()}, L.P{L.V{2n}, L.P{L.C{0n}, L.P{L.C{29n}, L.V{0n}}}}}, L.C{0n}}}}, L.P{L.V{1n}, L.C{261n}}, (own, (hk, {==})))
    case By.Know.list{+u1, +u2} Nil{} Pc.Size.mid{} False{}:
      L.le([Pc.Cost(c, Pc.Size.mid{}, [e], 3n, True{}), w, k], [L.F{L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.V{1n}, L.C{Nu.n164()}}}, L.F{L.V{2n}, L.C{6n}}], L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.P{L.C{Nu.n41()}, L.P{L.V{2n}, L.P{L.C{12n}, L.P{L.C{Nu.n27()}, L.V{0n}}}}}, L.C{0n}}}}, L.P{L.V{1n}, L.C{261n}}, (own, (hk, {==})))
    case By.Know.at{+x} Con{+b, +rs} Pc.Size.mid{} False{}:
      L.le([Pc.Cost(c, Pc.Size.mid{}, [e], 3n, True{}), Pc.Len(rs), w, k, x], [L.F{L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.B{Nu.n256(), L.V{1n}}}}, L.P{L.V{2n}, L.C{76n}}}, L.F{L.V{3n}, L.C{6n}}, L.F{L.V{4n}, L.C{7n}}], L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.P{L.C{Nu.n41()}, L.P{L.V{3n}, L.P{L.P{L.C{9n}, L.P{L.V{4n}, L.C{0n}}}, L.P{L.C{Nu.n27()}, L.V{0n}}}}}, L.B{Nu.n256(), L.V{1n}}}}}, L.P{L.V{2n}, L.C{261n}}, (own, (hk, (hp, {==}))))
    case By.Know.nil{} Con{+b, +rs} Pc.Size.mid{} False{}:
      L.le([Pc.Cost(c, Pc.Size.mid{}, [e], 3n, True{}), Pc.Len(rs), w, k], [L.F{L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.B{Nu.n256(), L.V{1n}}}}, L.P{L.V{2n}, L.C{76n}}}, L.F{L.V{3n}, L.C{6n}}], L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.P{L.C{Nu.n41()}, L.P{L.V{3n}, L.P{L.C{0n}, L.P{L.C{29n}, L.V{0n}}}}}, L.B{Nu.n256(), L.V{1n}}}}}, L.P{L.V{2n}, L.C{261n}}, (own, (hk, {==})))
    case By.Know.list{+u1, +u2} Con{+b, +rs} Pc.Size.mid{} False{}:
      L.le([Pc.Cost(c, Pc.Size.mid{}, [e], 3n, True{}), Pc.Len(rs), w, k], [L.F{L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.B{Nu.n256(), L.V{1n}}}}, L.P{L.V{2n}, L.C{76n}}}, L.F{L.V{3n}, L.C{6n}}], L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.P{L.C{Nu.n41()}, L.P{L.V{3n}, L.P{L.C{12n}, L.P{L.C{Nu.n27()}, L.V{0n}}}}}, L.B{Nu.n256(), L.V{1n}}}}}, L.P{L.V{2n}, L.C{261n}}, (own, (hk, {==})))
    case By.Know.at{+x} Nil{} Pc.Size.large{} False{}:
      L.le([Pc.Cost(c, Pc.Size.large{}, [e], 6n, True{}), w, k, x], [L.F{L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.V{1n}, L.C{Nu.n176()}}}, L.F{L.V{2n}, L.C{6n}}, L.F{L.V{3n}, L.C{7n}}], L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.P{L.C{Nu.n57()}, L.P{L.V{2n}, L.P{L.P{L.C{14n}, L.P{L.V{3n}, L.C{0n}}}, L.P{L.C{Nu.n27()}, L.V{0n}}}}}, L.C{0n}}}}, L.P{L.V{1n}, L.C{407n}}, (own, (hk, (hp, {==}))))
    case By.Know.nil{} Nil{} Pc.Size.large{} False{}:
      L.le([Pc.Cost(c, Pc.Size.large{}, [e], 6n, True{}), w, k], [L.F{L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.V{1n}, L.C{Nu.n176()}}}, L.F{L.V{2n}, L.C{6n}}], L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.P{L.C{Nu.n57()}, L.P{L.V{2n}, L.P{L.C{0n}, L.P{L.C{29n}, L.V{0n}}}}}, L.C{0n}}}}, L.P{L.V{1n}, L.C{407n}}, (own, (hk, {==})))
    case By.Know.list{+u1, +u2} Nil{} Pc.Size.large{} False{}:
      L.le([Pc.Cost(c, Pc.Size.large{}, [e], 6n, True{}), w, k], [L.F{L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.V{1n}, L.C{Nu.n176()}}}, L.F{L.V{2n}, L.C{6n}}], L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.P{L.C{Nu.n57()}, L.P{L.V{2n}, L.P{L.C{20n}, L.P{L.C{Nu.n27()}, L.V{0n}}}}}, L.C{0n}}}}, L.P{L.V{1n}, L.C{407n}}, (own, (hk, {==})))
    case By.Know.at{+x} Con{+b, +rs} Pc.Size.large{} False{}:
      L.le([Pc.Cost(c, Pc.Size.large{}, [e], 6n, True{}), Pc.Len(rs), w, k, x], [L.F{L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.B{Nu.n256(), L.V{1n}}}}, L.P{L.V{2n}, L.C{190n}}}, L.F{L.V{3n}, L.C{6n}}, L.F{L.V{4n}, L.C{7n}}], L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.P{L.C{Nu.n57()}, L.P{L.V{3n}, L.P{L.P{L.C{14n}, L.P{L.V{4n}, L.C{0n}}}, L.P{L.C{Nu.n27()}, L.V{0n}}}}}, L.B{Nu.n256(), L.V{1n}}}}}, L.P{L.V{2n}, L.C{407n}}, (own, (hk, (hp, {==}))))
    case By.Know.nil{} Con{+b, +rs} Pc.Size.large{} False{}:
      L.le([Pc.Cost(c, Pc.Size.large{}, [e], 6n, True{}), Pc.Len(rs), w, k], [L.F{L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.B{Nu.n256(), L.V{1n}}}}, L.P{L.V{2n}, L.C{190n}}}, L.F{L.V{3n}, L.C{6n}}], L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.P{L.C{Nu.n57()}, L.P{L.V{3n}, L.P{L.C{0n}, L.P{L.C{29n}, L.V{0n}}}}}, L.B{Nu.n256(), L.V{1n}}}}}, L.P{L.V{2n}, L.C{407n}}, (own, (hk, {==})))
    case By.Know.list{+u1, +u2} Con{+b, +rs} Pc.Size.large{} False{}:
      L.le([Pc.Cost(c, Pc.Size.large{}, [e], 6n, True{}), Pc.Len(rs), w, k], [L.F{L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.B{Nu.n256(), L.V{1n}}}}, L.P{L.V{2n}, L.C{190n}}}, L.F{L.V{3n}, L.C{6n}}], L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.P{L.C{Nu.n57()}, L.P{L.V{3n}, L.P{L.C{20n}, L.P{L.C{Nu.n27()}, L.V{0n}}}}}, L.B{Nu.n256(), L.V{1n}}}}}, L.P{L.V{2n}, L.C{407n}}, (own, (hk, {==})))
    case +p0 +s0 +z0 True{}:
      K.ft({Nat.is_le(Nat.add(320n, Nat.add(0n, Nat.add(Pc.Cost(Leaf(Nv.Pend.arg{t}, rest, me, c), z0, [e, p0, a], k, True{}), Pc.Charge(s0)))), Nat.add(w, Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, False{}, s0, z0))) == True{} : Bool}, hl)
    case By.Know.lab{} +s0 +z0 False{}:
      K.ff({Nat.is_le(Nat.add(320n, Nat.add(0n, Nat.add(Pc.Cost(Leaf(Nv.Pend.arg{t}, rest, me, c), z0, [e, By.Know.lab{}, a], k, False{}), Pc.Charge(s0)))), Nat.add(w, Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, False{}, s0, z0))) == True{} : Bool}, hp)
    case By.Know.imm{} +s0 +z0 False{}:
      K.ff({Nat.is_le(Nat.add(320n, Nat.add(0n, Nat.add(Pc.Cost(Leaf(Nv.Pend.arg{t}, rest, me, c), z0, [e, By.Know.imm{}, a], k, False{}), Pc.Charge(s0)))), Nat.add(w, Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, False{}, s0, z0))) == True{} : Bool}, hp)

def two(p: By.Know, s: List<&2, Bool>, z: Pc.Size, late: Bool, +t: Bool, +rest: List<&2, Nv.Pend>, +me: Pc.Me(), +c: Cd.Code, +w: Nat, +e: By.Know, +a: By.Know, +k: Nat, own: Own(s, c, w, e, z), hp: Pc.Is.list(p, z), hk: {Nat.is_le(k, 6n) == True{} : Bool}, hl: {late == False{} : Bool}) ->
  {Nat.is_le(Nat.add(320n, Nat.add(0n, Nat.add(Pc.Cost(Leaf(Nv.Pend.two{t}, rest, me, c), z, [e, p, a], k, late), Pc.Charge(s)))), Nat.add(w, Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, False{}, s, z))) == True{} : Bool}:
  match p s z late:
    case By.Know.at{+x} Nil{} Pc.Size.small{} False{}:
      L.le([Pc.Cost(c, Pc.Size.small{}, [e], 2n, True{}), w, k, x], [L.F{L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.V{1n}, L.C{Nu.n160()}}}, L.F{L.V{2n}, L.C{6n}}, L.W{2n, L.V{3n}, L.C{7n}}], L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.P{L.C{16n}, L.P{L.C{0n}, L.P{L.M{2n, L.V{3n}}, L.P{L.C{64n}, L.P{L.C{6n}, L.P{L.C{8n}, L.P{L.C{0n}, L.P{L.C{6n}, L.P{L.C{2n}, L.P{L.C{8n}, L.P{L.C{0n}, L.P{L.C{8n}, L.P{L.C{2n}, L.P{L.C{8n}, L.P{L.C{0n}, L.P{L.C{6n}, L.P{L.C{2n}, L.P{L.C{8n}, L.P{L.C{0n}, L.P{L.C{2n}, L.P{L.C{2n}, L.P{L.C{Nu.n35()}, L.P{L.V{2n}, L.P{L.C{9n}, L.P{L.C{Nu.n27()}, L.V{0n}}}}}}}}}}}}}}}}}}}}}}}}}}, L.C{0n}}}}, L.P{L.V{1n}, L.C{401n}}, (own, (hk, (hp, {==}))))
    case By.Know.nil{} Nil{} Pc.Size.small{} False{}:
      L.le([Pc.Cost(c, Pc.Size.small{}, [e], 2n, True{}), w, k], [L.F{L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.V{1n}, L.C{Nu.n160()}}}, L.F{L.V{2n}, L.C{6n}}], L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.P{L.C{16n}, L.P{L.C{0n}, L.P{L.C{16n}, L.P{L.C{64n}, L.P{L.C{6n}, L.P{L.C{8n}, L.P{L.C{0n}, L.P{L.C{6n}, L.P{L.C{2n}, L.P{L.C{8n}, L.P{L.C{0n}, L.P{L.C{8n}, L.P{L.C{2n}, L.P{L.C{8n}, L.P{L.C{0n}, L.P{L.C{6n}, L.P{L.C{2n}, L.P{L.C{8n}, L.P{L.C{0n}, L.P{L.C{2n}, L.P{L.C{2n}, L.P{L.C{Nu.n35()}, L.P{L.V{2n}, L.P{L.C{9n}, L.P{L.C{Nu.n27()}, L.V{0n}}}}}}}}}}}}}}}}}}}}}}}}}}, L.C{0n}}}}, L.P{L.V{1n}, L.C{401n}}, (own, (hk, {==})))
    case By.Know.list{+u1, +u2} Nil{} Pc.Size.small{} False{}:
      (p1, p2) = hp
      L.le([Pc.Cost(c, Pc.Size.small{}, [e], 2n, True{}), w, k, By.Price(u1, 1n), By.Price(u2, 1n)], [L.F{L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.V{1n}, L.C{Nu.n160()}}}, L.F{L.V{2n}, L.C{6n}}, L.W{3n, L.V{3n}, L.C{8n}}, L.F{L.V{4n}, L.C{8n}}], L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.P{L.C{64n}, L.P{L.M{3n, L.V{3n}}, L.P{L.C{8n}, L.P{L.C{0n}, L.P{L.C{6n}, L.P{L.V{4n}, L.P{L.C{8n}, L.P{L.C{0n}, L.P{L.C{8n}, L.P{L.C{2n}, L.P{L.C{8n}, L.P{L.C{0n}, L.P{L.C{6n}, L.P{L.C{2n}, L.P{L.C{8n}, L.P{L.C{0n}, L.P{L.C{2n}, L.P{L.C{2n}, L.P{L.C{Nu.n35()}, L.P{L.V{2n}, L.P{L.C{9n}, L.P{L.C{Nu.n27()}, L.V{0n}}}}}}}}}}}}}}}}}}}}}}}, L.C{0n}}}}, L.P{L.V{1n}, L.C{401n}}, (own, (hk, (p1, (Lo.list.price(u2, Pc.Size.small{}, p2), {==})))))
    case By.Know.at{+x} Con{+b, +rs} Pc.Size.small{} False{}:
      L.le([Pc.Cost(c, Pc.Size.small{}, [e], 2n, True{}), Pc.Len(rs), w, k, x], [L.F{L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.B{Nu.n256(), L.V{1n}}}}, L.P{L.V{2n}, L.C{25n}}}, L.F{L.V{3n}, L.C{6n}}, L.W{2n, L.V{4n}, L.C{7n}}], L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.P{L.C{16n}, L.P{L.C{0n}, L.P{L.M{2n, L.V{4n}}, L.P{L.C{64n}, L.P{L.C{6n}, L.P{L.C{8n}, L.P{L.C{0n}, L.P{L.C{6n}, L.P{L.C{2n}, L.P{L.C{8n}, L.P{L.C{0n}, L.P{L.C{8n}, L.P{L.C{2n}, L.P{L.C{8n}, L.P{L.C{0n}, L.P{L.C{6n}, L.P{L.C{2n}, L.P{L.C{8n}, L.P{L.C{0n}, L.P{L.C{2n}, L.P{L.C{2n}, L.P{L.C{Nu.n35()}, L.P{L.V{3n}, L.P{L.C{9n}, L.P{L.C{Nu.n27()}, L.V{0n}}}}}}}}}}}}}}}}}}}}}}}}}}, L.B{Nu.n256(), L.V{1n}}}}}, L.P{L.V{2n}, L.C{266n}}, (own, (hk, (hp, {==}))))
    case By.Know.nil{} Con{+b, +rs} Pc.Size.small{} False{}:
      L.le([Pc.Cost(c, Pc.Size.small{}, [e], 2n, True{}), Pc.Len(rs), w, k], [L.F{L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.B{Nu.n256(), L.V{1n}}}}, L.P{L.V{2n}, L.C{25n}}}, L.F{L.V{3n}, L.C{6n}}], L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.P{L.C{16n}, L.P{L.C{0n}, L.P{L.C{16n}, L.P{L.C{64n}, L.P{L.C{6n}, L.P{L.C{8n}, L.P{L.C{0n}, L.P{L.C{6n}, L.P{L.C{2n}, L.P{L.C{8n}, L.P{L.C{0n}, L.P{L.C{8n}, L.P{L.C{2n}, L.P{L.C{8n}, L.P{L.C{0n}, L.P{L.C{6n}, L.P{L.C{2n}, L.P{L.C{8n}, L.P{L.C{0n}, L.P{L.C{2n}, L.P{L.C{2n}, L.P{L.C{Nu.n35()}, L.P{L.V{3n}, L.P{L.C{9n}, L.P{L.C{Nu.n27()}, L.V{0n}}}}}}}}}}}}}}}}}}}}}}}}}}, L.B{Nu.n256(), L.V{1n}}}}}, L.P{L.V{2n}, L.C{266n}}, (own, (hk, {==})))
    case By.Know.list{+u1, +u2} Con{+b, +rs} Pc.Size.small{} False{}:
      (p1, p2) = hp
      L.le([Pc.Cost(c, Pc.Size.small{}, [e], 2n, True{}), Pc.Len(rs), w, k, By.Price(u1, 1n), By.Price(u2, 1n)], [L.F{L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.B{Nu.n256(), L.V{1n}}}}, L.P{L.V{2n}, L.C{25n}}}, L.F{L.V{3n}, L.C{6n}}, L.W{3n, L.V{4n}, L.C{8n}}, L.F{L.V{5n}, L.C{8n}}], L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.P{L.C{64n}, L.P{L.M{3n, L.V{4n}}, L.P{L.C{8n}, L.P{L.C{0n}, L.P{L.C{6n}, L.P{L.V{5n}, L.P{L.C{8n}, L.P{L.C{0n}, L.P{L.C{8n}, L.P{L.C{2n}, L.P{L.C{8n}, L.P{L.C{0n}, L.P{L.C{6n}, L.P{L.C{2n}, L.P{L.C{8n}, L.P{L.C{0n}, L.P{L.C{2n}, L.P{L.C{2n}, L.P{L.C{Nu.n35()}, L.P{L.V{3n}, L.P{L.C{9n}, L.P{L.C{Nu.n27()}, L.V{0n}}}}}}}}}}}}}}}}}}}}}}}, L.B{Nu.n256(), L.V{1n}}}}}, L.P{L.V{2n}, L.C{266n}}, (own, (hk, (p1, (Lo.list.price(u2, Pc.Size.small{}, p2), {==})))))
    case By.Know.at{+x} Nil{} Pc.Size.mid{} False{}:
      L.le([Pc.Cost(c, Pc.Size.mid{}, [e], 3n, True{}), w, k, x], [L.F{L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.V{1n}, L.C{Nu.n164()}}}, L.F{L.V{2n}, L.C{6n}}, L.W{2n, L.V{3n}, L.C{7n}}], L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.P{L.C{20n}, L.P{L.C{0n}, L.P{L.M{2n, L.V{3n}}, L.P{L.C{70n}, L.P{L.C{9n}, L.P{L.C{10n}, L.P{L.C{0n}, L.P{L.C{7n}, L.P{L.C{3n}, L.P{L.C{10n}, L.P{L.C{0n}, L.P{L.C{8n}, L.P{L.C{3n}, L.P{L.C{10n}, L.P{L.C{0n}, L.P{L.C{7n}, L.P{L.C{3n}, L.P{L.C{10n}, L.P{L.C{0n}, L.P{L.C{3n}, L.P{L.C{3n}, L.P{L.C{Nu.n41()}, L.P{L.V{2n}, L.P{L.C{12n}, L.P{L.C{Nu.n27()}, L.V{0n}}}}}}}}}}}}}}}}}}}}}}}}}}, L.C{0n}}}}, L.P{L.V{1n}, L.C{Nu.n442()}}, (own, (hk, (hp, {==}))))
    case By.Know.nil{} Nil{} Pc.Size.mid{} False{}:
      L.le([Pc.Cost(c, Pc.Size.mid{}, [e], 3n, True{}), w, k], [L.F{L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.V{1n}, L.C{Nu.n164()}}}, L.F{L.V{2n}, L.C{6n}}], L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.P{L.C{20n}, L.P{L.C{0n}, L.P{L.C{16n}, L.P{L.C{70n}, L.P{L.C{9n}, L.P{L.C{10n}, L.P{L.C{0n}, L.P{L.C{7n}, L.P{L.C{3n}, L.P{L.C{10n}, L.P{L.C{0n}, L.P{L.C{8n}, L.P{L.C{3n}, L.P{L.C{10n}, L.P{L.C{0n}, L.P{L.C{7n}, L.P{L.C{3n}, L.P{L.C{10n}, L.P{L.C{0n}, L.P{L.C{3n}, L.P{L.C{3n}, L.P{L.C{Nu.n41()}, L.P{L.V{2n}, L.P{L.C{12n}, L.P{L.C{Nu.n27()}, L.V{0n}}}}}}}}}}}}}}}}}}}}}}}}}}, L.C{0n}}}}, L.P{L.V{1n}, L.C{Nu.n442()}}, (own, (hk, {==})))
    case By.Know.list{+u1, +u2} Nil{} Pc.Size.mid{} False{}:
      (p1, p2) = hp
      L.le([Pc.Cost(c, Pc.Size.mid{}, [e], 3n, True{}), w, k, By.Price(u1, 2n), By.Price(u2, 2n)], [L.F{L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.V{1n}, L.C{Nu.n164()}}}, L.F{L.V{2n}, L.C{6n}}, L.W{3n, L.V{3n}, L.C{8n}}, L.F{L.V{4n}, L.C{8n}}], L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.P{L.C{70n}, L.P{L.M{3n, L.V{3n}}, L.P{L.C{10n}, L.P{L.C{0n}, L.P{L.C{7n}, L.P{L.V{4n}, L.P{L.C{10n}, L.P{L.C{0n}, L.P{L.C{7n}, L.P{L.C{3n}, L.P{L.C{10n}, L.P{L.C{0n}, L.P{L.C{8n}, L.P{L.C{3n}, L.P{L.C{10n}, L.P{L.C{0n}, L.P{L.C{3n}, L.P{L.C{3n}, L.P{L.C{Nu.n41()}, L.P{L.V{2n}, L.P{L.C{12n}, L.P{L.C{Nu.n27()}, L.V{0n}}}}}}}}}}}}}}}}}}}}}}}, L.C{0n}}}}, L.P{L.V{1n}, L.C{Nu.n442()}}, (own, (hk, (p1, (Lo.list.price(u2, Pc.Size.mid{}, p2), {==})))))
    case By.Know.at{+x} Con{+b, +rs} Pc.Size.mid{} False{}:
      L.le([Pc.Cost(c, Pc.Size.mid{}, [e], 3n, True{}), Pc.Len(rs), w, k, x], [L.F{L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.B{Nu.n256(), L.V{1n}}}}, L.P{L.V{2n}, L.C{76n}}}, L.F{L.V{3n}, L.C{6n}}, L.W{2n, L.V{4n}, L.C{7n}}], L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.P{L.C{20n}, L.P{L.C{0n}, L.P{L.M{2n, L.V{4n}}, L.P{L.C{70n}, L.P{L.C{9n}, L.P{L.C{10n}, L.P{L.C{0n}, L.P{L.C{7n}, L.P{L.C{3n}, L.P{L.C{10n}, L.P{L.C{0n}, L.P{L.C{8n}, L.P{L.C{3n}, L.P{L.C{10n}, L.P{L.C{0n}, L.P{L.C{7n}, L.P{L.C{3n}, L.P{L.C{10n}, L.P{L.C{0n}, L.P{L.C{3n}, L.P{L.C{3n}, L.P{L.C{Nu.n41()}, L.P{L.V{3n}, L.P{L.C{12n}, L.P{L.C{Nu.n27()}, L.V{0n}}}}}}}}}}}}}}}}}}}}}}}}}}, L.B{Nu.n256(), L.V{1n}}}}}, L.P{L.V{2n}, L.C{354n}}, (own, (hk, (hp, {==}))))
    case By.Know.nil{} Con{+b, +rs} Pc.Size.mid{} False{}:
      L.le([Pc.Cost(c, Pc.Size.mid{}, [e], 3n, True{}), Pc.Len(rs), w, k], [L.F{L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.B{Nu.n256(), L.V{1n}}}}, L.P{L.V{2n}, L.C{76n}}}, L.F{L.V{3n}, L.C{6n}}], L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.P{L.C{20n}, L.P{L.C{0n}, L.P{L.C{16n}, L.P{L.C{70n}, L.P{L.C{9n}, L.P{L.C{10n}, L.P{L.C{0n}, L.P{L.C{7n}, L.P{L.C{3n}, L.P{L.C{10n}, L.P{L.C{0n}, L.P{L.C{8n}, L.P{L.C{3n}, L.P{L.C{10n}, L.P{L.C{0n}, L.P{L.C{7n}, L.P{L.C{3n}, L.P{L.C{10n}, L.P{L.C{0n}, L.P{L.C{3n}, L.P{L.C{3n}, L.P{L.C{Nu.n41()}, L.P{L.V{3n}, L.P{L.C{12n}, L.P{L.C{Nu.n27()}, L.V{0n}}}}}}}}}}}}}}}}}}}}}}}}}}, L.B{Nu.n256(), L.V{1n}}}}}, L.P{L.V{2n}, L.C{354n}}, (own, (hk, {==})))
    case By.Know.list{+u1, +u2} Con{+b, +rs} Pc.Size.mid{} False{}:
      (p1, p2) = hp
      L.le([Pc.Cost(c, Pc.Size.mid{}, [e], 3n, True{}), Pc.Len(rs), w, k, By.Price(u1, 2n), By.Price(u2, 2n)], [L.F{L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.B{Nu.n256(), L.V{1n}}}}, L.P{L.V{2n}, L.C{76n}}}, L.F{L.V{3n}, L.C{6n}}, L.W{3n, L.V{4n}, L.C{8n}}, L.F{L.V{5n}, L.C{8n}}], L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.P{L.C{70n}, L.P{L.M{3n, L.V{4n}}, L.P{L.C{10n}, L.P{L.C{0n}, L.P{L.C{7n}, L.P{L.V{5n}, L.P{L.C{10n}, L.P{L.C{0n}, L.P{L.C{7n}, L.P{L.C{3n}, L.P{L.C{10n}, L.P{L.C{0n}, L.P{L.C{8n}, L.P{L.C{3n}, L.P{L.C{10n}, L.P{L.C{0n}, L.P{L.C{3n}, L.P{L.C{3n}, L.P{L.C{Nu.n41()}, L.P{L.V{3n}, L.P{L.C{12n}, L.P{L.C{Nu.n27()}, L.V{0n}}}}}}}}}}}}}}}}}}}}}}}, L.B{Nu.n256(), L.V{1n}}}}}, L.P{L.V{2n}, L.C{354n}}, (own, (hk, (p1, (Lo.list.price(u2, Pc.Size.mid{}, p2), {==})))))
    case By.Know.at{+x} Nil{} Pc.Size.large{} False{}:
      L.le([Pc.Cost(c, Pc.Size.large{}, [e], 6n, True{}), w, k, x], [L.F{L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.V{1n}, L.C{Nu.n176()}}}, L.F{L.V{2n}, L.C{6n}}, L.W{2n, L.V{3n}, L.C{7n}}], L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.P{L.C{Nu.n32()}, L.P{L.C{0n}, L.P{L.M{2n, L.V{3n}}, L.P{L.C{88n}, L.P{L.C{18n}, L.P{L.C{16n}, L.P{L.C{0n}, L.P{L.C{10n}, L.P{L.C{6n}, L.P{L.C{16n}, L.P{L.C{0n}, L.P{L.C{8n}, L.P{L.C{6n}, L.P{L.C{16n}, L.P{L.C{0n}, L.P{L.C{10n}, L.P{L.C{6n}, L.P{L.C{16n}, L.P{L.C{0n}, L.P{L.C{6n}, L.P{L.C{6n}, L.P{L.C{Nu.n57()}, L.P{L.V{2n}, L.P{L.C{20n}, L.P{L.C{Nu.n27()}, L.V{0n}}}}}}}}}}}}}}}}}}}}}}}}}}, L.C{0n}}}}, L.P{L.V{1n}, L.C{572n}}, (own, (hk, (hp, {==}))))
    case By.Know.nil{} Nil{} Pc.Size.large{} False{}:
      L.le([Pc.Cost(c, Pc.Size.large{}, [e], 6n, True{}), w, k], [L.F{L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.V{1n}, L.C{Nu.n176()}}}, L.F{L.V{2n}, L.C{6n}}], L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.P{L.C{Nu.n32()}, L.P{L.C{0n}, L.P{L.C{16n}, L.P{L.C{88n}, L.P{L.C{18n}, L.P{L.C{16n}, L.P{L.C{0n}, L.P{L.C{10n}, L.P{L.C{6n}, L.P{L.C{16n}, L.P{L.C{0n}, L.P{L.C{8n}, L.P{L.C{6n}, L.P{L.C{16n}, L.P{L.C{0n}, L.P{L.C{10n}, L.P{L.C{6n}, L.P{L.C{16n}, L.P{L.C{0n}, L.P{L.C{6n}, L.P{L.C{6n}, L.P{L.C{Nu.n57()}, L.P{L.V{2n}, L.P{L.C{20n}, L.P{L.C{Nu.n27()}, L.V{0n}}}}}}}}}}}}}}}}}}}}}}}}}}, L.C{0n}}}}, L.P{L.V{1n}, L.C{572n}}, (own, (hk, {==})))
    case By.Know.list{+u1, +u2} Nil{} Pc.Size.large{} False{}:
      (p1, p2) = hp
      L.le([Pc.Cost(c, Pc.Size.large{}, [e], 6n, True{}), w, k, By.Price(u1, 5n), By.Price(u2, 5n)], [L.F{L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.C{0n}}}, L.P{L.V{1n}, L.C{Nu.n176()}}}, L.F{L.V{2n}, L.C{6n}}, L.W{3n, L.V{3n}, L.C{10n}}, L.F{L.V{4n}, L.C{8n}}], L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.P{L.C{88n}, L.P{L.M{3n, L.V{3n}}, L.P{L.C{16n}, L.P{L.C{0n}, L.P{L.C{10n}, L.P{L.V{4n}, L.P{L.C{16n}, L.P{L.C{0n}, L.P{L.C{8n}, L.P{L.C{6n}, L.P{L.C{16n}, L.P{L.C{0n}, L.P{L.C{10n}, L.P{L.C{6n}, L.P{L.C{16n}, L.P{L.C{0n}, L.P{L.C{6n}, L.P{L.C{6n}, L.P{L.C{Nu.n57()}, L.P{L.V{2n}, L.P{L.C{20n}, L.P{L.C{Nu.n27()}, L.V{0n}}}}}}}}}}}}}}}}}}}}}}}, L.C{0n}}}}, L.P{L.V{1n}, L.C{572n}}, (own, (hk, (p1, (Lo.list.price(u2, Pc.Size.large{}, p2), {==})))))
    case By.Know.at{+x} Con{+b, +rs} Pc.Size.large{} False{}:
      L.le([Pc.Cost(c, Pc.Size.large{}, [e], 6n, True{}), Pc.Len(rs), w, k, x], [L.F{L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.B{Nu.n256(), L.V{1n}}}}, L.P{L.V{2n}, L.C{190n}}}, L.F{L.V{3n}, L.C{6n}}, L.W{2n, L.V{4n}, L.C{7n}}], L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.P{L.C{Nu.n32()}, L.P{L.C{0n}, L.P{L.M{2n, L.V{4n}}, L.P{L.C{88n}, L.P{L.C{18n}, L.P{L.C{16n}, L.P{L.C{0n}, L.P{L.C{10n}, L.P{L.C{6n}, L.P{L.C{16n}, L.P{L.C{0n}, L.P{L.C{8n}, L.P{L.C{6n}, L.P{L.C{16n}, L.P{L.C{0n}, L.P{L.C{10n}, L.P{L.C{6n}, L.P{L.C{16n}, L.P{L.C{0n}, L.P{L.C{6n}, L.P{L.C{6n}, L.P{L.C{Nu.n57()}, L.P{L.V{3n}, L.P{L.C{20n}, L.P{L.C{Nu.n27()}, L.V{0n}}}}}}}}}}}}}}}}}}}}}}}}}}, L.B{Nu.n256(), L.V{1n}}}}}, L.P{L.V{2n}, L.C{576n}}, (own, (hk, (hp, {==}))))
    case By.Know.nil{} Con{+b, +rs} Pc.Size.large{} False{}:
      L.le([Pc.Cost(c, Pc.Size.large{}, [e], 6n, True{}), Pc.Len(rs), w, k], [L.F{L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.B{Nu.n256(), L.V{1n}}}}, L.P{L.V{2n}, L.C{190n}}}, L.F{L.V{3n}, L.C{6n}}], L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.P{L.C{Nu.n32()}, L.P{L.C{0n}, L.P{L.C{16n}, L.P{L.C{88n}, L.P{L.C{18n}, L.P{L.C{16n}, L.P{L.C{0n}, L.P{L.C{10n}, L.P{L.C{6n}, L.P{L.C{16n}, L.P{L.C{0n}, L.P{L.C{8n}, L.P{L.C{6n}, L.P{L.C{16n}, L.P{L.C{0n}, L.P{L.C{10n}, L.P{L.C{6n}, L.P{L.C{16n}, L.P{L.C{0n}, L.P{L.C{6n}, L.P{L.C{6n}, L.P{L.C{Nu.n57()}, L.P{L.V{3n}, L.P{L.C{20n}, L.P{L.C{Nu.n27()}, L.V{0n}}}}}}}}}}}}}}}}}}}}}}}}}}, L.B{Nu.n256(), L.V{1n}}}}}, L.P{L.V{2n}, L.C{576n}}, (own, (hk, {==})))
    case By.Know.list{+u1, +u2} Con{+b, +rs} Pc.Size.large{} False{}:
      (p1, p2) = hp
      L.le([Pc.Cost(c, Pc.Size.large{}, [e], 6n, True{}), Pc.Len(rs), w, k, By.Price(u1, 5n), By.Price(u2, 5n)], [L.F{L.P{L.C{Nu.n320()}, L.P{L.V{0n}, L.B{Nu.n256(), L.V{1n}}}}, L.P{L.V{2n}, L.C{190n}}}, L.F{L.V{3n}, L.C{6n}}, L.W{3n, L.V{4n}, L.C{10n}}, L.F{L.V{5n}, L.C{8n}}], L.P{L.C{Nu.n320()}, L.P{L.C{0n}, L.P{L.P{L.C{88n}, L.P{L.M{3n, L.V{4n}}, L.P{L.C{16n}, L.P{L.C{0n}, L.P{L.C{10n}, L.P{L.V{5n}, L.P{L.C{16n}, L.P{L.C{0n}, L.P{L.C{8n}, L.P{L.C{6n}, L.P{L.C{16n}, L.P{L.C{0n}, L.P{L.C{10n}, L.P{L.C{6n}, L.P{L.C{16n}, L.P{L.C{0n}, L.P{L.C{6n}, L.P{L.C{6n}, L.P{L.C{Nu.n57()}, L.P{L.V{3n}, L.P{L.C{20n}, L.P{L.C{Nu.n27()}, L.V{0n}}}}}}}}}}}}}}}}}}}}}}}, L.B{Nu.n256(), L.V{1n}}}}}, L.P{L.V{2n}, L.C{576n}}, (own, (hk, (p1, (Lo.list.price(u2, Pc.Size.large{}, p2), {==})))))
    case +p0 +s0 +z0 True{}:
      K.ft({Nat.is_le(Nat.add(320n, Nat.add(0n, Nat.add(Pc.Cost(Leaf(Nv.Pend.two{t}, rest, me, c), z0, [e, p0, a], k, True{}), Pc.Charge(s0)))), Nat.add(w, Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, False{}, s0, z0))) == True{} : Bool}, hl)
    case By.Know.lab{} +s0 +z0 False{}:
      K.ff({Nat.is_le(Nat.add(320n, Nat.add(0n, Nat.add(Pc.Cost(Leaf(Nv.Pend.two{t}, rest, me, c), z0, [e, By.Know.lab{}, a], k, False{}), Pc.Charge(s0)))), Nat.add(w, Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, False{}, s0, z0))) == True{} : Bool}, hp)
    case By.Know.imm{} +s0 +z0 False{}:
      K.ff({Nat.is_le(Nat.add(320n, Nat.add(0n, Nat.add(Pc.Cost(Leaf(Nv.Pend.two{t}, rest, me, c), z0, [e, By.Know.imm{}, a], k, False{}), Pc.Charge(s0)))), Nat.add(w, Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, False{}, s0, z0))) == True{} : Bool}, hp)

def state.new(z: Pc.Size) -> Pc.State(1n+Pc.Size.r(z), True{}, z):
  K.le.refl(Pc.Size.pick(z, 1n, 2n, 5n))

def arg.at(+z: Pc.Size, +t: Bool, +rest: List<&2, Nv.Pend>, +me: Pc.Me(), +s: List<&2, Bool>, +c: Cd.Code, +w: Nat, +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, +late: Bool, h: Lists(s, e, p, a, k, late, z), low: Pc.Low(False{}, s, c, w, z)) ->
  {Nat.is_le(Nat.add(320n, Nat.add(0n, Nat.add(Pc.Cost(Leaf(Nv.Pend.arg{t}, rest, me, c), z, [e, p, a], k, late), Pc.Charge(s)))), Nat.add(w, Pc.Pot(Con{Nv.Pend.arg{t}, rest}, me, False{}, s, z))) == True{} : Bool}:
  (h1, h2) = h
  (he, hp) = h1
  (h3, hl) = h2
  (_, hk) = h3
  arg(p, s, z, late, t, rest, me, c, w, e, a, k, low(e, 1n+Pc.Size.r(z), True{}, he, state.new(z)), hp, hk, hl)

def two.at(+z: Pc.Size, +t: Bool, +rest: List<&2, Nv.Pend>, +me: Pc.Me(), +s: List<&2, Bool>, +c: Cd.Code, +w: Nat, +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, +late: Bool, h: Lists(s, e, p, a, k, late, z), low: Pc.Low(False{}, s, c, w, z)) ->
  {Nat.is_le(Nat.add(320n, Nat.add(0n, Nat.add(Pc.Cost(Leaf(Nv.Pend.two{t}, rest, me, c), z, [e, p, a], k, late), Pc.Charge(s)))), Nat.add(w, Pc.Pot(Con{Nv.Pend.two{t}, rest}, me, False{}, s, z))) == True{} : Bool}:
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
