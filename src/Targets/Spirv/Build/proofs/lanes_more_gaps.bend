# The words of Show are none of the frames of the lane
# ====================================================
#
# apart: the values of the jump go into the frames of the lane, from word 64 to its links. The words of Show in the slice are its registers and its links.

import Base
import ./lanes_shows_asked.bend as Ak
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/u32_group.bend as Gr
import ./lanes_holds.bend as H
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ./lanes_more_due.bend as Mdu
import ./lanes_more_keeps.bend as Mk
import ../../Model/shared/memory.bend as Mm
import ./lanes_more_zones.bend as Mz
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/num.bend as Nu
import ../../Machine/proofs/passes_count.bend as Pc
import ../../../../Shared/proofs/numop.bend as Q
import ./lanes_records_links.bend as Rl
import ./lanes_records.bend as Rs
import ./lanes_saved.bend as Saxx
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/stores.bend as St
import ./lanes_shows_swap.bend as Sx
import ./lanes_shows_tail.bend as Tax
import ../../Machine/proofs/turn_touches.bend as Ttx
import ../../Machine/proofs/zones.bend as Zo

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def under(a: Nat, b: Nat, h: Gc.Le(1n+b, a)) -> {Nat.is_le(a, b) == False{} : Bool}:
  match a b h:
    case 0n 0n h:
      K.ff({Nat.is_le(0n, 0n) == False{} : Bool}, h)
    case 0n 1n+(+b) h:
      K.ff({Nat.is_le(0n, 1n+b) == False{} : Bool}, h)
    case 1n+_ 0n _:
      {==}
    case 1n+a 1n+b h:
      under(a, b, h)

def Zs(+a: Nat, +ps: H.Spots()) -> Zo.Zones():
  Con{Zo.Zone{True{}, 0, 0n, 64n}, Con{Zo.Zone{True{}, 0, a, 128n}, Saxx.Spots(ps)}}

def Z(+two: Nat, +ps: H.Spots()) -> Zo.Zones():
  Zs(Sl.Slice.links(two), ps)

# one zone more
def more(+a: Nat, +n: Nat, +zs: Zo.Zones(), +x: U32) -> {Ttx.Writes(Con{Zo.Zone{True{}, 0, a, n}, zs}, 0, x) == Bool.or(Bool.and(Nat.is_le(a, U32.to_nat(x)), Nat.is_lt(U32.to_nat(x), Nat.add(a, n))), Ttx.Writes(zs, 0, x)) : Bool}:
  {==}

def more.no(+a: Nat, +n: Nat, +zs: Zo.Zones(), +x: U32, +e: {Bool.and(Nat.is_le(a, U32.to_nat(x)), Nat.is_lt(U32.to_nat(x), Nat.add(a, n))) == False{} : Bool}, +f: {Ttx.Writes(zs, 0, x) == False{} : Bool}) -> {Ttx.Writes(Con{Zo.Zone{True{}, 0, a, n}, zs}, 0, x) == False{} : Bool}:
  %Equal.sym(Bool, Ttx.Writes(Con{Zo.Zone{True{}, 0, a, n}, zs}, 0, x), Bool.or(Bool.and(Nat.is_le(a, U32.to_nat(x)), Nat.is_lt(U32.to_nat(x), Nat.add(a, n))), Ttx.Writes(zs, 0, x)), more(a, n, zs, x)) : {_ == False{} : Bool}
  %Equal.sym(Bool, Bool.and(Nat.is_le(a, U32.to_nat(x)), Nat.is_lt(U32.to_nat(x), Nat.add(a, n))), False{}, e) : {Bool.or(_, Ttx.Writes(zs, 0, x)) == False{} : Bool}
  f

def more.here(+a: Nat, +n: Nat, +zs: Zo.Zones(), +x: U32, +h: Yes(Bool.and(Nat.is_le(a, U32.to_nat(x)), Nat.is_lt(U32.to_nat(x), Nat.add(a, n))))) -> Yes(Ttx.Writes(Con{Zo.Zone{True{}, 0, a, n}, zs}, 0, x)):
  %Equal.sym(Bool, Ttx.Writes(Con{Zo.Zone{True{}, 0, a, n}, zs}, 0, x), Bool.or(Bool.and(Nat.is_le(a, U32.to_nat(x)), Nat.is_lt(U32.to_nat(x), Nat.add(a, n))), Ttx.Writes(zs, 0, x)), more(a, n, zs, x)) : Yes(_)
  %Equal.sym(Bool, Bool.and(Nat.is_le(a, U32.to_nat(x)), Nat.is_lt(U32.to_nat(x), Nat.add(a, n))), True{}, h) : Yes(Bool.or(_, Ttx.Writes(zs, 0, x)))
  {==}

def or.r(a: Bool, +b: Bool, h: Yes(b)) -> Yes(Bool.or(a, b)):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def more.there(+a: Nat, +n: Nat, +zs: Zo.Zones(), +x: U32, +h: Yes(Ttx.Writes(zs, 0, x))) -> Yes(Ttx.Writes(Con{Zo.Zone{True{}, 0, a, n}, zs}, 0, x)):
  %Equal.sym(Bool, Ttx.Writes(Con{Zo.Zone{True{}, 0, a, n}, zs}, 0, x), Bool.or(Bool.and(Nat.is_le(a, U32.to_nat(x)), Nat.is_lt(U32.to_nat(x), Nat.add(a, n))), Ttx.Writes(zs, 0, x)), more(a, n, zs, x)) : Yes(_)
  or.r(Bool.and(Nat.is_le(a, U32.to_nat(x)), Nat.is_lt(U32.to_nat(x), Nat.add(a, n))), Ttx.Writes(zs, 0, x), h)

def spots(ps: H.Spots(), +x: U32) -> {Ttx.Writes(Saxx.Spots(ps), 0, x) == False{} : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{Gc.Spot{_, _}, rest}:
      spots(rest, x)

def first(a: Bool, +b: Bool, e: {a == False{} : Bool}) -> {Bool.and(a, b) == False{} : Bool}:
  match a e:
    case False{} _:
      {==}
    case True{} e:
      K.ff({Bool.and(True{}, b) == False{} : Bool}, Equal.sym(Bool, True{}, False{}, e))

def second(a: Bool, +b: Bool, +e: {b == False{} : Bool}) -> {Bool.and(a, b) == False{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      e

# a word of the frames is not in them
def no(+two: Nat, +ps: H.Spots(), +x: U32, +lo: Gc.Le(64n, U32.to_nat(x)), +hi: Gc.Le(1n+U32.to_nat(x), Sl.Slice.links(two))) -> {Ttx.Writes(Z(two, ps), 0, x) == False{} : Bool}:
  +a = Sl.Slice.links(two)
  +n = U32.to_nat(x)
  more.no(0n, 64n, Con{Zo.Zone{True{}, 0, a, 128n}, Saxx.Spots(ps)}, x, second(Nat.is_le(0n, n), Nat.is_lt(n, Nat.add(0n, 64n)), Q.nle(64n, n, lo)), more.no(a, 128n, Saxx.Spots(ps), x, first(Nat.is_le(a, n), Nat.is_lt(n, Nat.add(a, 128n)), under(a, n, hi)), spots(ps, x)))

# the links are
def link.at(+two: Nat, +ps: H.Spots(), +x: U32, +k: Nat, +e: {U32.to_nat(x) == Nat.add(Sl.Slice.links(two), k) : Nat}, +lk: Gc.Le(1n+k, 128n)) -> Yes(Ttx.Writes(Z(two, ps), 0, x)):
  +a = Sl.Slice.links(two)
  more.there(0n, 64n, Con{Zo.Zone{True{}, 0, a, 128n}, Saxx.Spots(ps)}, x, more.here(a, 128n, Saxx.Spots(ps), x,
    (%Equal.sym(Nat, U32.to_nat(x), Nat.add(a, k), e) : Yes(Bool.and(Nat.is_le(a, _), Nat.is_lt(_, Nat.add(a, 128n)))); K.and.i(Nat.is_le(a, Nat.add(a, k)), Nat.is_lt(Nat.add(a, k), Nat.add(a, 128n)), K.le.add(a, k), K.le.lt(Nat.add(a, k), Nat.add(a, 128n),
      (%K.add.succ(a, k) : Gc.Le(_, Nat.add(a, 128n)); K.le.mono(a, 1n+k, 128n, lk)))))))

def link(+two: Nat, +ps: H.Spots(), +k: Nat, +f: Rl.Links(Sl.Slice.links(two)), +lk: Gc.Le(1n+k, 128n)) -> Yes(Ttx.Writes(Z(two, ps), 0, U32.add(0, U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(k))))):
  (+g, _) = f
  +a = Sl.Slice.links(two)
  +x = U32.add(Gr.U(a), Gr.U(k))
  %Equal.sym(U32, U32.add(0, x), x, Gr.zero.l(x)) : Yes(Ttx.Writes(Z(two, ps), 0, _))
  link.at(two, ps, x, k, (%Gr.nat(a, k) : {U32.to_nat(_) == Nat.add(a, k) : Nat}; Pc.to.u(Nat.add(a, k), Nu.fits.le(Nm.n32(), Nat.add(a, k), Nat.add(a, 128n), K.le.mono(a, k, 128n, K.le.trans(k, 1n+k, 128n, K.le.succ(k, k, K.le.refl(k)), lk)), g))), lk)

def low.of(n: Nat, +m: Nat, h: Yes(Nat.is_lt(n, m))) -> Yes(Bool.and(Nat.is_le(0n, n), Nat.is_lt(n, Nat.add(0n, m)))):
  match n:
    case 0n:
      h
    case 1n+_:
      h

def low(+two: Nat, +ps: H.Spots(), +x: U32, h: Yes(Nat.is_lt(U32.to_nat(x), 64n))) -> Yes(Ttx.Writes(Z(two, ps), 0, x)):
  more.here(0n, 64n, Con{Zo.Zone{True{}, 0, Sl.Slice.links(two), 128n}, Saxx.Spots(ps)}, x, low.of(U32.to_nat(x), 64n, h))

def has(+two: Nat, +ps: H.Spots(), +f: Rl.Links(Sl.Slice.links(two))) -> Mz.Has(Z(two, ps), 0, Gr.U(Sl.Slice.links(two))):
  (low(two, ps, 16, {==}), (low(two, ps, 18, {==}), (low(two, ps, 20, {==}), (low(two, ps, 22, {==}), (low(two, ps, 23, {==}), (low(two, ps, 24, {==}), (low(two, ps, 26, {==}), (low(two, ps, 27, {==}), (low(two, ps, 28, {==}), (low(two, ps, 32, {==}),
    (low(two, ps, 40, {==}), (low(two, ps, 42, {==}), (low(two, ps, 50, {==}), (low(two, ps, 56, {==}),
    (link(two, ps, 64n, f, {==}), (link(two, ps, 65n, f, {==}), (link(two, ps, 66n, f, {==}), (link(two, ps, 67n, f, {==}), (link(two, ps, 68n, f, {==}), (link(two, ps, 69n, f, {==}), (link(two, ps, 70n, f, {==}), (link(two, ps, 71n, f, {==}),
    (link(two, ps, 72n, f, {==}), (link(two, ps, 73n, f, {==}), (link(two, ps, 74n, f, {==}), (link(two, ps, 75n, f, {==}), (link(two, ps, 76n, f, {==}), (link(two, ps, 77n, f, {==}), (link(two, ps, 78n, f, {==}), (link(two, ps, 79n, f, {==}),
    (link(two, ps, 87n, f, {==}), (link(two, ps, 89n, f, {==}), Unit{}))))))))))))))))))))))))))))))))

def cells(es: Rs.Ones(), +a: Nat, +two: Nat, +ps: H.Spots(), h: Mz.All.cells(es, a, Saxx.Spots(ps))) -> Mz.All.cells(es, a, Z(two, ps)):
  match es h:
    case Nil{} _:
      Unit{}
    case Con{Rs.One{True{}, True{}, +x1, +x2, +x3, +x4, +x5}, +rest} Tuple{c, r}:
      (c, cells(rest, Rs.Next(Rs.One{True{}, True{}, x1, x2, x3, x4, x5}, a), two, ps, r))
    case Con{Rs.One{True{}, False{}, +x1, +x2, +x3, +x4, +x5}, +rest} Tuple{_, r}:
      (Unit{}, cells(rest, Rs.Next(Rs.One{True{}, False{}, x1, x2, x3, x4, x5}, a), two, ps, r))
    case Con{Rs.One{False{}, +x0, +x1, +x2, +x3, +x4, +x5}, +rest} Tuple{_, r}:
      (Unit{}, cells(rest, Rs.Next(Rs.One{False{}, x0, x1, x2, x3, x4, x5}, a), two, ps, r))

# a store in the zones is none of a word that is not
def far(q: Bool, +zs: Zo.Zones(), +i: U32, +x: U32, +e: {U32.is_eq(i, x) == q : Bool}, +h: Yes(Ttx.Writes(zs, 0, i)), +n: {Ttx.Writes(zs, 0, x) == False{} : Bool}) -> {q == False{} : Bool}:
  match q:
    case False{}:
      {==}
    case True{}:
      Equal.trans(Bool, True{}, Ttx.Writes(zs, 0, x), False{}, Equal.sym(Bool, Ttx.Writes(zs, 0, x), True{}, (%Q.eq.of(i, x, e) : Yes(Ttx.Writes(zs, 0, _)); h)), n)

def one(+zs: Zo.Zones(), +b: U32, +i: U32, +x: U32, +n: {Ttx.Writes(zs, 0, x) == False{} : Bool}, h: Mk.One(zs, 0, b, i)) -> Yes(Bool.not(St.Same(b, i, 0, x))):
  match h:
    case Inl{Tuple{+e, +w}}:
      %Equal.sym(U32, b, 0, e) : Yes(Bool.not(St.Same(_, i, 0, x)))
      %Equal.sym(Bool, U32.is_eq(i, x), False{}, far(U32.is_eq(i, x), zs, i, x, {==}, (%Gr.zero.l(i) : Yes(Ttx.Writes(zs, 0, _)); w), n)) : Yes(Bool.not(_))
      {==}
    case Inr{Tuple{+e, _}}:
      %Equal.sym(U32, b, 1, e) : Yes(Bool.not(St.Same(_, i, 0, x)))
      {==}

def not(cs: St.Stores(), +zs: Zo.Zones(), +x: U32, +n: {Ttx.Writes(zs, 0, x) == False{} : Bool}, h: Mk.Ins(cs, zs, 0)) -> {St.Not(cs, 0, x) == True{} : Bool}:
  match cs h:
    case Nil{} _:
      {==}
    case Con{St.Store{+b, +i, _}, +rest} Tuple{a, r}:
      K.and.i(Bool.not(St.Same(b, i, 0, x)), St.Not(rest, 0, x), one(zs, b, i, x, n, a), not(rest, zs, x, n, r))

# the word k of the values
def spot(+cs: St.Stores(), +two: Nat, +ps: H.Spots(), +f: Rl.Links(Sl.Slice.links(two)), +h: Mk.Ins(cs, Z(two, ps), 0), +i: Nat, +k: Nat, +n: Nat, +lo: Gc.Le(64n, i), +lk: Gc.Le(1n+k, n), +hi: Gc.Le(Nat.add(n, i), Sl.Slice.links(two))) -> {St.Not(cs, 0, U32.add(Gr.U(i), Gr.U(k))) == True{} : Bool}:
  (+g, _) = f
  +a = Sl.Slice.links(two)
  +up = {Li.le([i, k, n, a], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{0n}}, Li.E.v{3n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.v{3n}, (lk, (hi, Unit{})), {==}) : Gc.Le(1n+Nat.add(i, k), a)}
  +e = {Pc.to.u(Nat.add(i, k), Nu.fits.le(Nm.n32(), Nat.add(i, k), Nat.add(a, 128n), K.le.trans(Nat.add(i, k), 1n+Nat.add(i, k), Nat.add(a, 128n), K.le.succ(Nat.add(i, k), Nat.add(i, k), K.le.refl(Nat.add(i, k))), K.le.trans(1n+Nat.add(i, k), a, Nat.add(a, 128n), up, K.le.add(a, 128n))), g)) : {U32.to_nat(Gr.U(Nat.add(i, k))) == Nat.add(i, k) : Nat}}
  %Gr.nat(i, k) : {St.Not(cs, 0, _) == True{} : Bool}
  not(cs, Z(two, ps), Gr.U(Nat.add(i, k)), no(two, ps, Gr.U(Nat.add(i, k)), (%Equal.sym(Nat, U32.to_nat(Gr.U(Nat.add(i, k))), Nat.add(i, k), e) : Gc.Le(64n, _); K.le.trans(64n, i, Nat.add(i, k), lo, K.le.add(i, k))), (%Equal.sym(Nat, U32.to_nat(Gr.U(Nat.add(i, k))), Nat.add(i, k), e) : Gc.Le(1n+_, a); up)), h)

def spot.first(+cs: St.Stores(), +i: Nat, h: {St.Not(cs, 0, U32.add(Gr.U(i), Gr.U(0n))) == True{} : Bool}) -> {St.Not(cs, 0, Gr.U(i)) == True{} : Bool}:
  %Gr.zero(Gr.U(i)) : {St.Not(cs, 0, _) == True{} : Bool}
  h

def gives(g: Tax.Gave, +cs: St.Stores(), +two: Nat, +ps: H.Spots(), +f: Rl.Links(Sl.Slice.links(two)), +h: Mk.Ins(cs, Z(two, ps), 0), +i: Nat, +lo: Gc.Le(64n, i), w: Tax.Within(g, i, Sl.Slice.links(two))) -> Sx.Apart(Tax.Gives(g, Gr.U(i)), cs):
  match g w:
    case Tax.Gave.none{} _:
      Unit{}
    case Tax.Gave.one{_, _} +w:
      (spot(cs, two, ps, f, h, i, 1n, 2n, lo, {==}, w), (spot.first(cs, i, spot(cs, two, ps, f, h, i, 0n, 2n, lo, {==}, w)), Unit{}))
    case Tax.Gave.two{_, _, _, _} +w:
      (spot(cs, two, ps, f, h, i, 3n, 4n, lo, {==}, w), (spot(cs, two, ps, f, h, i, 2n, 4n, lo, {==}, w), (spot(cs, two, ps, f, h, i, 1n, 4n, lo, {==}, w), (spot.first(cs, i, spot(cs, two, ps, f, h, i, 0n, 4n, lo, {==}, w)), Unit{}))))

# LEMMA
def apart(+gg: Tax.Gave, +i: Nat, +es: Rs.Ones(), +two: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +hp: Nat, +ps: H.Spots(), +f: Rl.Links(Sl.Slice.links(two)), +ln: Gc.Le(List.length(&2, Rs.One, es), 8n), +c: Mz.All.cells(es, hp, Saxx.Spots(ps)), +lo: Gc.Le(64n, i), +w: Tax.Within(gg, i, Sl.Slice.links(two))) ->
  Sx.Apart(Tax.Gives(gg, Gr.U(i)), Mdu.Hs(es, two, vs, v, hp)):
  +p = Mdu.P(es, hp)
  gives(gg, Mdu.Hs(es, two, vs, v, hp), two, ps, f, Mz.shown(es, Ak.Limit(v), Mdu.Q(two, vs, v, p), Mdu.Gq(two, vs, v, p), Mdu.Tq(two, vs, v, p), Mdu.Far.me(vs), Mdu.B3(two, v), Mdu.B0(two, v), Gr.U(Sl.Slice.links(two)), hp, Mdu.Tp(v), Mdu.St0(v), Mdu.Lm(v), Mdu.Nb(two, vs, v), Nil{}, ln, Z(two, ps), 0, has(two, ps, f), cells(es, hp, two, ps, c), Unit{}), i, lo, w)
