# A lane that ends writes only its own words of control
# =====================================================
#
# Near of ./lanes_still.bend and Took say which words of the slices the end of a lane may change. Here each of them belongs to this lane in the deal of ../../Machine/proofs/control.bend. The parity of the lanes that are there is
# read by all, and it stays. The words behind the slices stay too (./lanes_null_counts.bend).
#
#   LEMMA word   a word of control is as before, or the lane owns it

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/control.bend as C
import ../../Machine/proofs/control_own.bend as Co
import ../../Machine/proofs/flow_rest.bend as Fr
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/banks_text.bend as Bn
import ../../Machine/proofs/banks_steps_text.bend as X
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/floats/numbers.bend as Fn
import ./lanes_still.bend as Q
import ./lanes_still_state.bend as As
import ./lanes_patch.bend as Pt
import ./lanes_null_counts.bend as Nc

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Nats() -> Data:
  List<&2, Nat>

def Who() -> Data:
  Maybe<&2, Nat>

# The words of a list
# -------------------

def Every(xs: Nats(), -G: @+n: Nat -> Data) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+x, rest}:
      Gc.And(G(x), Every(rest, G))

def every(xs: Nats(), +q: Nat, -G: @+n: Nat -> Data, h: Yes(Q.Has(xs, q)), all: Every(xs, G)) -> G(q):
  match xs h all:
    case Nil{} h _:
      K.ff(G(q), h)
    case Con{+x, +rest} h Tuple{a, +r}:
      Bo.or.case(Nat.is_eq(q, x), Q.Has(rest, q), G(q), h, e => (%Equal.sym(Nat, q, x, K.eq.nat(q, x, e)) : G(_); a), g => every(rest, q, G, g, r))

# The links
# ---------

# the parity of the lanes from 2^c on
def Away(+l: Nat, +q: Nat) -> Data:
  Gc.And({l == 0n : Nat}, Hp.Ex(Nat, c => Gc.And({q == Nat.add(90n, c) : Nat}, Gc.Le(1n+c, 6n))))

def Own(+l: Nat, +b: Bool, +w: U32) -> @+q: Nat -> Data:
  +q => Gc.Alt(Co.Has(C.Links(l, b, w), q, 1n+l), Away(l, q))

def L0() -> Nats():
  [48n, 89n, 90n, 91n, 92n, 93n, 94n, 95n]

def L1() -> Nats():
  [50n, 52n, 82n, 107n, 109n, 110n, 111n, 112n, 113n]

def L2() -> Nats():
  [51n, 53n, 83n, 108n, 114n, 115n, 116n, 117n, 118n]

def all.zero(l: Nat, +r: Bool, +w: U32) -> Every(L0(), Own(l, Bool.not(r), w)):
  match l r:
    case 0n True{}:
      (Inl{{==}}, (Inl{{==}}, (Inr{({==}, (0n, ({==}, {==})))}, (Inr{({==}, (1n, ({==}, {==})))}, (Inr{({==}, (2n, ({==}, {==})))}, (Inr{({==}, (3n, ({==}, {==})))}, (Inr{({==}, (4n, ({==}, {==})))}, (Inr{({==}, (5n, ({==}, {==})))}, Unit{}))))))))
    case 0n False{}:
      (Inl{{==}}, (Inl{{==}}, (Inr{({==}, (0n, ({==}, {==})))}, (Inr{({==}, (1n, ({==}, {==})))}, (Inr{({==}, (2n, ({==}, {==})))}, (Inr{({==}, (3n, ({==}, {==})))}, (Inr{({==}, (4n, ({==}, {==})))}, (Inr{({==}, (5n, ({==}, {==})))}, Unit{}))))))))
    case 1n++p True{}:
      (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, Unit{}))))))))
    case 1n++p False{}:
      (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, Unit{}))))))))

def all.one(l: Nat, +w: U32) -> Every(L1(), Own(l, True{}, w)):
  match l:
    case 0n:
      (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, Unit{})))))))))
    case 1n++p:
      (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, Unit{})))))))))

def all.two(l: Nat, +w: U32) -> Every(L2(), Own(l, False{}, w)):
  match l:
    case 0n:
      (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, Unit{})))))))))
    case 1n++p:
      (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, Unit{})))))))))

def bank(r: Bool, +l: Nat, +w: U32, +q: Nat, h: Yes(Bool.and(Q.Has(L1(), q), Bool.not(r)) || Bool.and(Q.Has(L2(), q), r))) -> Own(l, Bool.not(r), w)(q):
  match r:
    case False{}:
      Bo.or.case(Bool.and(Q.Has(L1(), q), True{}), Bool.and(Q.Has(L2(), q), False{}), Own(l, True{}, w)(q), h, a => every(L1(), q, Own(l, True{}, w), K.and.l(Q.Has(L1(), q), True{}, a), all.one(l, w)), a => K.ff(Own(l, True{}, w)(q), K.and.r(Q.Has(L2(), q), False{}, a)))
    case True{}:
      Bo.or.case(Bool.and(Q.Has(L1(), q), False{}), Bool.and(Q.Has(L2(), q), True{}), Own(l, False{}, w)(q), h, a => K.ff(Own(l, False{}, w)(q), K.and.r(Q.Has(L1(), q), False{}, a)), a => every(L2(), q, Own(l, False{}, w), K.and.l(Q.Has(L2(), q), True{}, a), all.two(l, w)))

def link(+l: Nat, +r: Bool, +w: U32, +q: Nat, h: Yes(Q.Is.link(r, q))) -> Own(l, Bool.not(r), w)(q):
  Bo.or.case(Q.Has(L0(), q), Bool.and(Q.Has(L1(), q), Bool.not(r)) || Bool.and(Q.Has(L2(), q), r), Own(l, Bool.not(r), w)(q), h, a => every(L0(), q, Own(l, Bool.not(r), w), a, all.zero(l, r, w)), a => bank(r, l, w, q, a))

# A slice
# -------

def Own.slice(+l: Nat, +two: Nat, +b: Bool, +w: U32, +p: Nat) -> Data:
  Gc.Alt(Co.Has(C.Slice(l, two, b, w), p, 1n+l), Gc.And({l == 0n : Nat}, Hp.Ex(Nat, c => Gc.And({p == Nat.add(Sl.Slice.links(two), Nat.add(90n, c)) : Nat}, Gc.Le(1n+c, 6n)))))

def Reg(+l: Nat, +two: Nat) -> @+p: Nat -> Data:
  +p => Co.Has(C.Regs(l, two), p, 1n+l)

def host(+l: Nat, +two: Nat, +b: Bool, +w: U32, +p: Nat, h: Yes(Q.Is.host(p))) -> Own.slice(l, two, b, w, p):
  Inl{C.within(C.Regs(l, two), C.Links(l, b, w), p, 1n+l, every([0n, 3n, 4n, 5n, 13n, 14n, 15n], p, Reg(l, two), h,
    (Co.reg(l, 0n, two, {==}, {==}), (Co.reg(l, 3n, two, {==}, {==}), (Co.reg(l, 4n, two, {==}, {==}), (Co.reg(l, 5n, two, {==}, {==}), (Co.reg(l, 13n, two, {==}, {==}), (Co.reg(l, 14n, two, {==}, {==}), (Co.reg(l, 15n, two, {==}, {==}), Unit{})))))))))}

def behind(+l: Nat, +two: Nat, +b: Bool, +w: U32, +q: Nat, h: Own(l, b, w)(q)) -> Own.slice(l, two, b, w, Nat.add(Sl.Slice.links(two), q)):
  match h:
    case Inl{a}:
      Inl{Co.link.there(l, two, b, w, q, 1n+l, a)}
    case Inr{Tuple{z, Tuple{+c, Tuple{+e, k}}}}:
      Inr{(z, (c, (Equal.cong(Nat, Nat, x => Nat.add(Sl.Slice.links(two), x), q, Nat.add(90n, c), e), k)))}

def less.sub(p: Nat, a: Nat, h: {Nat.is_le(a, p) == False{} : Bool}) -> {Nat.sub(p, a) == 0n : Nat}:
  match p a h:
    case 0n 0n _:
      {==}
    case 0n 1n+_ _:
      {==}
    case 1n+p 0n h:
      K.ft({1n+p == 0n : Nat}, h)
    case 1n++p 1n++a h:
      less.sub(p, a, h)

def link.none(r: Bool, h: Yes(Q.Is.link(r, 0n)), -G: Data) -> G:
  match r:
    case True{}:
      K.ff(G, h)
    case False{}:
      K.ff(G, h)

def far.if(x: Bool, +l: Nat, +two: Nat, +r: Bool, +w: U32, +p: Nat, +e: {Nat.is_le(Sl.Slice.links(two), p) == x : Bool}, h: Yes(Q.Is.link(r, Nat.sub(p, Sl.Slice.links(two))))) -> Own.slice(l, two, Bool.not(r), w, p):
  match x:
    case True{}:
      +q = {Nat.sub(p, Sl.Slice.links(two)) : Nat}
      %K.le.sub(Sl.Slice.links(two), p, e) : Own.slice(l, two, Bool.not(r), w, _)
      behind(l, two, Bool.not(r), w, q, link(l, r, w, q, h))
    case False{}:
      link.none(r, (%less.sub(p, Sl.Slice.links(two), e) : Yes(Q.Is.link(r, _)); h), Own.slice(l, two, Bool.not(r), w, p))

def loose(+l: Nat, +two: Nat, +r: Bool, +w: U32, +p: Nat, h: Yes(Q.Is.loose(r, Sl.Slice.links(two), p))) -> Own.slice(l, two, Bool.not(r), w, p):
  Bo.or.case(Q.Is.host(p), Q.Is.link(r, Nat.sub(p, Sl.Slice.links(two))), Own.slice(l, two, Bool.not(r), w, p), h, a => host(l, two, Bool.not(r), w, p, a), a => far.if(Nat.is_le(Sl.Slice.links(two), p), l, two, r, w, p, {==}, a))

# The parities
# ------------

def pow(c: Nat, h: Gc.Le(1n+c, 6n)) -> {U32.to_nat(U32.shln(1, c)) == Bn.Pow(c) : Nat}:
  match c h:
    case 0n _:
      {==}
    case 1n _:
      {==}
    case 2n _:
      {==}
    case 3n _:
      {==}
    case 4n _:
      {==}
    case 5n _:
      {==}
    case 6n+(+c) h:
      K.ff({U32.to_nat(U32.shln(1, 6n+c)) == Bn.Pow(6n+c) : Nat}, h)

def not.le(w: Nat, a: Nat, h: Yes(Nat.is_lt(a, w))) -> {Nat.is_le(w, a) == False{} : Bool}:
  match w a h:
    case 0n +a h:
      K.lt.zero({Nat.is_le(0n, a) == False{} : Bool}, a, h)
    case 1n++w 0n _:
      {==}
    case 1n++w 1n++a h:
      not.le(w, a, h)

def wide(+c: Nat, +w: Nat, +hc: Gc.Le(1n+c, 6n), +fw: Yes(Nu.fits(Nm.n32(), w)), +h: Yes(U32.is_lt(U32.shln(1, c), Gr.U(w)))) -> {Nat.is_le(w, Bn.Pow(c)) == False{} : Bool}:
  not.le(w, Bn.Pow(c), (%pow(c, hc) : Yes(Nat.is_lt(_, w)); (%Fn.to(w, fw) : Yes(Nat.is_lt(U32.to_nat(U32.shln(1, c)), _)); No.lt.nat(U32.shln(1, c), Gr.U(w), h))))

def Turned(+w: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +two: Nat, +c: Nat) -> Data:
  Bn.Turned(Nat.is_le(w, Bn.Pow(c)), yb, z, two, 0n, Nat.add(90n, c))

def class.if(x: Bool, +k: Nat, +c: Nat, +w: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +two: Nat, +e: {Nat.is_eq(c, k) == x : Bool}, +h: Yes(Nat.is_lt(c, 1n+k)), +a: Turned(w, yb, z, two, k), next: Yes(Nat.is_lt(c, k)) -> Turned(w, yb, z, two, c)) -> Turned(w, yb, z, two, c):
  match x:
    case True{}:
      %Equal.sym(Nat, c, k, K.eq.nat(c, k, e)) : Turned(w, yb, z, two, _)
      a
    case False{}:
      next(K.lt.before(c, k, h, e))

def class(k: Nat, +c: Nat, +w: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +two: Nat, +h: Yes(Nat.is_lt(c, k)), t: X.Classes.turned(k, yb, z, two, 0n, w)) -> Turned(w, yb, z, two, c):
  match k h t:
    case 0n h _:
      K.lt.zero(Turned(w, yb, z, two, c), c, h)
    case 1n++p +h Tuple{+a, t}:
      class.if(Nat.is_eq(c, p), p, c, w, yb, z, two, {==}, h, a, g => class(p, c, w, yb, z, two, g, t))

# THE RESULT FOR A WORD n of control
def Kept(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +n: Nat) -> Data:
  Gc.Alt({Me.Read(z, 0, Gr.U(n)) == Me.Read(yb, 0, Gr.U(n)) : Mu()}, Co.Has(C.Control(two, b, Gr.U(w)), n, 1n+l))

def away.if(x: Bool, +two: Nat, +b: Bool, +w: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +c: Nat, +hc: Gc.Le(1n+c, 6n), +fw: Yes(Nu.fits(Nm.n32(), w)), +e: {U32.is_lt(U32.shln(1, c), Gr.U(w)) == x : Bool}, +t: Turned(w, yb, z, two, c)) -> Kept(0n, two, b, w, yb, z, Nat.add(Sl.Slice.links(two), Nat.add(90n, c))):
  match x:
    case True{}:
      Inl{(%wide(c, w, hc, fw, e) : Bn.Turned(_, yb, z, two, 0n, Nat.add(90n, c)); t)}
    case False{}:
      Inr{Co.there(0n, two, b, Gr.U(w), Nat.add(Sl.Slice.links(two), Nat.add(90n, c)), 1n, {==}, Co.link.there(0n, two, b, Gr.U(w), Nat.add(90n, c), 1n,
        (%e : Co.Has(C.Links(0n, b, Gr.U(w)), Nat.add(90n, c), Bool.pick(Nat, _, 0n, 1n)); Fr.parity(b, c, Gr.U(w), K.le.lt(c, 6n, hc)))))}

def own(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +p: Nat, +hl: Gc.Le(1n+l, 64n), +fw: Yes(Nu.fits(Nm.n32(), w)), +t: X.Classes.turned(6n, yb, z, two, l, w), h: Own.slice(l, two, b, Gr.U(w), p)) -> Kept(l, two, b, w, yb, z, Nat.add(Nat.mul(l, Sl.Slice.size(two)), p)):
  match h:
    case Inl{a}:
      Inr{Co.there(l, two, b, Gr.U(w), p, 1n+l, K.le.lt(l, 64n, hl), a)}
    case Inr{Tuple{+ez, Tuple{+c, Tuple{+e, +hc}}}}:
      %Equal.sym(Nat, l, 0n, ez) : Kept(_, two, b, w, yb, z, Nat.add(Nat.mul(_, Sl.Slice.size(two)), p))
      %Equal.sym(Nat, p, Nat.add(Sl.Slice.links(two), Nat.add(90n, c)), e) : Kept(0n, two, b, w, yb, z, _)
      away.if(U32.is_lt(U32.shln(1, c), Gr.U(w)), two, b, w, yb, z, c, hc, fw, {==}, class(6n, c, w, yb, z, two, K.le.lt(c, 6n, hc), (%ez : X.Classes.turned(6n, yb, z, two, _, w); t)))

# All slices
# ----------

def at(+m: Nat, +p: Nat, +two: Nat) -> {U32.add(Sw.At(m, two), Gr.U(p)) == Gr.U(Nat.add(Nat.mul(m, Sl.Slice.size(two)), p)) : U32}:
  Equal.sym(U32, Gr.U(Nat.add(Nat.mul(m, Sl.Slice.size(two)), p)), U32.add(Sw.At(m, two), Gr.U(p)), Gr.nat(Nat.mul(m, Sl.Slice.size(two)), p))

def raw(+m: Nat, +l: Nat, +two: Nat, +r: Bool, +w: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +p: Nat, +hl: Gc.Le(1n+l, 64n), +fw: Yes(Nu.fits(Nm.n32(), w)), +t: X.Classes.turned(6n, yb, z, two, l, w), h: Q.Raw.word(Nat.is_eq(m, l), r, Sl.Slice.links(two), Sw.At(m, two), yb, z, p)) -> Kept(l, two, Bool.not(r), w, yb, z, Nat.add(Nat.mul(m, Sl.Slice.size(two)), p)):
  match h:
    case Inr{e}:
      Inl{(%at(m, p, two) : {Me.Read(z, 0, _) == Me.Read(yb, 0, _) : Mu()}; e)}
    case Inl{+a}:
      %Equal.sym(Nat, m, l, K.eq.nat(m, l, K.and.l(Nat.is_eq(m, l), Q.Is.loose(r, Sl.Slice.links(two), p), a))) : Kept(l, two, Bool.not(r), w, yb, z, Nat.add(Nat.mul(_, Sl.Slice.size(two)), p))
      own(l, two, Bool.not(r), w, yb, z, p, hl, fw, t, loose(l, two, r, Gr.U(w), p, K.and.r(Nat.is_eq(m, l), Q.Is.loose(r, Sl.Slice.links(two), p), a)))

def one(+m: Nat, +l: Nat, +two: Nat, +r: Bool, +w: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +p: Nat, +hp: Yes(Nat.is_lt(p, Sl.Slice.size(two))), +hl: Gc.Le(1n+l, 64n), +fw: Yes(Nu.fits(Nm.n32(), w)), +t: X.Classes.turned(6n, yb, z, two, l, w), h: Q.One.sim(m, l, r, two, yb, z)) -> Kept(l, two, Bool.not(r), w, yb, z, Nat.add(Nat.mul(m, Sl.Slice.size(two)), p)):
  match h:
    case Tuple{a, _}:
      raw(m, l, two, r, w, yb, z, p, hl, fw, t, Q.raws(Sl.Slice.size(two), p, Nat.is_eq(m, l), r, Sl.Slice.links(two), Sw.At(m, two), yb, z, hp, a))

def take(x: Nat, n: Nat, +k: Nat, +h: Yes(Nat.is_lt(n, Nat.add(x, k))), +g: Gc.Le(x, n)) -> Yes(Nat.is_lt(Nat.sub(n, x), k)):
  match x n:
    case 0n +n:
      %Equal.sym(Nat, Nat.sub(n, 0n), n, K.sub.zero(n)) : Yes(Nat.is_lt(_, k))
      h
    case 1n++x 0n:
      K.ff(Yes(Nat.is_lt(Nat.sub(0n, 1n+x), k)), g)
    case 1n++x 1n++n:
      take(x, n, k, h, g)

def slice.if(x: Bool, +m: Nat, +l: Nat, +two: Nat, +r: Bool, +w: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +n: Nat, +e: {Nat.is_lt(n, Nat.mul(m, Sl.Slice.size(two))) == x : Bool}, +h: Yes(Nat.is_lt(n, Nat.mul(1n+m, Sl.Slice.size(two)))), +hl: Gc.Le(1n+l, 64n), +fw: Yes(Nu.fits(Nm.n32(), w)), +t: X.Classes.turned(6n, yb, z, two, l, w), a: Q.One.sim(m, l, r, two, yb, z),
  next: Yes(Nat.is_lt(n, Nat.mul(m, Sl.Slice.size(two)))) -> Kept(l, two, Bool.not(r), w, yb, z, n)) -> Kept(l, two, Bool.not(r), w, yb, z, n):
  match x:
    case True{}:
      next(e)
    case False{}:
      +b = {Nat.mul(m, Sl.Slice.size(two)) : Nat}
      +g = {K.lt.not(n, b, e) : Gc.Le(b, n)}
      %K.le.sub(b, n, g) : Kept(l, two, Bool.not(r), w, yb, z, _)
      one(m, l, two, r, w, yb, z, Nat.sub(n, b), take(b, n, Sl.Slice.size(two), (%K.add.comm(Sl.Slice.size(two), b) : Yes(Nat.is_lt(n, _)); h), g), hl, fw, t, a)

def slices(k: Nat, +l: Nat, +two: Nat, +r: Bool, +w: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +n: Nat, +h: Yes(Nat.is_lt(n, Nat.mul(k, Sl.Slice.size(two)))), +hl: Gc.Le(1n+l, 64n), +fw: Yes(Nu.fits(Nm.n32(), w)), +t: X.Classes.turned(6n, yb, z, two, l, w), s: Q.Slices.sim(k, l, r, two, yb, z)) -> Kept(l, two, Bool.not(r), w, yb, z, n):
  match k h s:
    case 0n h _:
      K.lt.zero(Kept(l, two, Bool.not(r), w, yb, z, n), n, h)
    case 1n++m +h Tuple{a, s}:
      slice.if(Nat.is_lt(n, Nat.mul(m, Sl.Slice.size(two))), m, l, two, r, w, yb, z, n, {==}, h, hl, fw, t, a, g => slices(m, l, two, r, w, yb, z, n, g, hl, fw, t, s))

# Behind the slices
# -----------------

def hit.if(x: Bool, +m: Nat, +k: Nat, +c: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +e: {Nat.is_eq(c, k) == x : Bool}, +h: Yes(Nat.is_lt(c, 1n+k)), +a: {Me.Read(z, 0, Gr.U(Nat.add(m, k))) == Me.Read(yb, 0, Gr.U(Nat.add(m, k))) : Mu()}, next: Yes(Nat.is_lt(c, k)) -> {Me.Read(z, 0, Gr.U(Nat.add(m, c))) == Me.Read(yb, 0, Gr.U(Nat.add(m, c))) : Mu()}) -> {Me.Read(z, 0, Gr.U(Nat.add(m, c))) == Me.Read(yb, 0, Gr.U(Nat.add(m, c))) : Mu()}:
  match x:
    case True{}:
      %Equal.sym(Nat, c, k, K.eq.nat(c, k, e)) : {Me.Read(z, 0, Gr.U(Nat.add(m, _))) == Me.Read(yb, 0, Gr.U(Nat.add(m, _))) : Mu()}
      a
    case False{}:
      next(K.lt.before(c, k, h, e))

def hit(k: Nat, +m: Nat, +c: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +h: Yes(Nat.is_lt(c, k)), t: Pt.Hits(Nc.Words(k, m), yb, z)) -> {Me.Read(z, 0, Gr.U(Nat.add(m, c))) == Me.Read(yb, 0, Gr.U(Nat.add(m, c))) : Mu()}:
  match k h t:
    case 0n h _:
      K.lt.zero({Me.Read(z, 0, Gr.U(Nat.add(m, c))) == Me.Read(yb, 0, Gr.U(Nat.add(m, c))) : Mu()}, c, h)
    case 1n++p +h Tuple{+a, t}:
      hit.if(Nat.is_eq(c, p), m, p, c, yb, z, {==}, h, a, g => hit(p, m, c, yb, z, g, t))

def word.if(x: Bool, +l: Nat, +two: Nat, +r: Bool, +w: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +n: Nat, +e: {Nat.is_lt(n, Nat.mul(64n, Sl.Slice.size(two))) == x : Bool}, +h: Yes(Nat.is_lt(n, Nat.add(Nat.mul(64n, Sl.Slice.size(two)), 64n))), +hl: Gc.Le(1n+l, 64n), +fw: Yes(Nu.fits(Nm.n32(), w)), +t: X.Classes.turned(6n, yb, z, two, l, w), +s: Q.Slices.sim(64n, l, r, two, yb, z), +c: Pt.Hits(Nc.Counts(two), yb, z)) -> Kept(l, two, Bool.not(r), w, yb, z, n):
  match x:
    case True{}:
      slices(64n, l, two, r, w, yb, z, n, e, hl, fw, t, s)
    case False{}:
      +b = {Nc.Base(two) : Nat}
      +g = {K.lt.not(n, b, e) : Gc.Le(b, n)}
      %K.le.sub(b, n, g) : Kept(l, two, Bool.not(r), w, yb, z, _)
      Inl{hit(64n, b, Nat.sub(n, b), yb, z, take(b, n, 64n, h, g), c)}

# LEMMA
def word(+l: Nat, +two: Nat, +r: Bool, +w: Nat, +yb: Mm.Buffers, +z: Mm.Buffers, +n: Nat, +h: Yes(Nat.is_lt(n, Nat.add(Nat.mul(64n, Sl.Slice.size(two)), 64n))), +hl: Gc.Le(1n+l, 64n), +fw: Yes(Nu.fits(Nm.n32(), w)), an: As.Ended(l, r, two, yb, z), tk: X.Took(yb, z, two, l, w), +c: Pt.Hits(Nc.Counts(two), yb, z)) -> Kept(l, two, Bool.not(r), w, yb, z, n):
  match an tk:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{s, _}}}} Tuple{_, t}:
      word.if(Nat.is_lt(n, Nat.mul(64n, Sl.Slice.size(two))), l, two, r, w, yb, z, n, {==}, h, hl, fw, t, s, c)
