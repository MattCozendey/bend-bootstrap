import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/sums.bend as U
import ../store.bend as S
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store_bits.bend as B
import ./store_keep.bend as Kp
import ./store_rows.bend as R
import ./rows_bits.bend as Rb
import ./rows_base.bend as Rs

import ./store_grow.bend as Gr
import ../../../Shared/proofs/u32.bend as U321
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/half.bend as Ha
import ../../../Shared/proofs/lin.bend as L
import ../../../Shared/proofs/arith.bend as A1
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/proofs/numop.bend as Q

# A term is made
# ==============

# Small facts
# -----------
def full_small(p: Bool, q: Bool) -> K.Yes(Bool.or(Bool.not(Bool.and(p, q)), p)):
  match p q:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} _:
      {==}

# a step less than some steps
def dead_nz(-l: U32, -b: Bool, nz: K.No(U32.is_zero(l))) -> K.Yes(Bool.or(Bool.not(U32.is_zero(l)), b)):
  %Equal.sym(Bool, U32.is_zero(l), False{}, nz) : K.Yes(Bool.or(Bool.not(_), b))
  {==}

def pred_le(+l: U32, nz: K.No(U32.is_zero(l))) -> K.Yes(Nat.is_le(U32.to_nat(U32.sub(l, 1)), U32.to_nat(l))):
  %Equal.sym(Nat, U32.to_nat(l), 1n+U32.to_nat(U32.sub(l, 1)), Gr.pred(l, nz)) : K.Yes(Nat.is_le(U32.to_nat(U32.sub(l, 1)), _))
  K.le.succ(U32.to_nat(U32.sub(l, 1)), U32.to_nat(U32.sub(l, 1)), K.le.refl(U32.to_nat(U32.sub(l, 1))))

# whether a def is checked
type Knows<-b: Bool> is Data:
  Knows{x: Bool, e: {x == b : Bool}}

def knows(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>) -> Knows<St.Ctx.checks(c)>:
  match ok:
    case St.Ok{_, _, _, _, _, _, _, _, _, _, _, _, _, St.Based.read{e, _, _, _, _, _, _, _, _, _}, _}:
      Knows{False{}, Equal.sym(Bool, St.Ctx.checks(c), False{}, e)}
    case St.Ok{no, _, _, _, _, _, _, _, _, _, _, _, _, St.Based.check{e, _, _, _, _, _, _, _, _, _, _}, _}:
      Knows{True{}, Equal.sym(Bool, St.Ctx.checks(c), True{}, e)}

# A new row
# ---------

# while a def is checked its rows come after those that stay; else there is none, and no first one
def Mode(k: Bool, +M: Nat, +w: Mg.Rows) -> Bool:
  Bool.pick(Bool, k, Nat.is_le(1n+St.Nb(w), M), Bool.and(Nat.is_eq(M, 0n), Nat.is_eq(St.Nc(w), 0n)))

def mode_of(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ml: St.Based<c, w, m>) -> K.Yes(Mode(St.Ctx.checks(c), St.Mark(m), w)):
  match ml:
    case St.Based.read{+e, _, _, _, _, _, _, mz, nc, _}:
      %Equal.sym(Bool, St.Ctx.checks(c), False{}, e) : K.Yes(Mode(_, St.Mark(m), w))
      %Equal.sym(Nat, St.Mark(m), 0n, mz) : K.Yes(Bool.and(Nat.is_eq(_, 0n), Nat.is_eq(St.Nc(w), 0n)))
      %Equal.sym(Nat, St.Nc(w), 0n, nc) : K.Yes(Bool.and(Nat.is_eq(0n, 0n), Nat.is_eq(_, 0n)))
      {==}
    case St.Based.check{+e, _, _, tm, _, _, _, _, _, _, _}:
      %Equal.sym(Bool, St.Ctx.checks(c), True{}, e) : K.Yes(Mode(_, St.Mark(m), w))
      tm

# the place n of the row that comes after the rows w, its number with new, and what holds after it
type Next<-k: Bool, -M: Nat, -w: Mg.Rows, -n: U32, -new: U32, -left: U32, -d: Nat, -m: U32, -a: U32, -b: U32, -c: U32> is Data:
  Next{
    ei: {U32.or(n, new) == St.Place(M, Mg.Ref.is_new(U32.or(n, new)), w) : U32},
    ea: {S.Ref.at(U32.or(n, new)) == U.U(St.PlaceN(M, Mg.Ref.is_new(U32.or(n, new)), w)) : U32},
    nz: K.No(U32.is_zero(S.Ref.at(U32.or(n, new)))),
    ep: {n == U.U(St.PlaceN(M, Mg.Ref.is_new(U32.or(n, new)), w)) : U32},
    nn: {Mg.Ref.is_new(U32.or(n, new)) == k : Bool},
    hb: K.Yes(Nat.is_lt(St.Nb(w), P.Pow(d))), hc: K.Yes(Nat.is_le(Nat.add(St.Nc(w), M), P.Pow(d))),
    hp: K.Yes(Nat.is_lt(St.PlaceN(M, Mg.Ref.is_new(U32.or(n, new)), w), P.Pow(d))),
    wb: K.Yes(Nat.is_lt(St.Nb(w), St.PlaceN(M, Mg.Ref.is_new(U32.or(n, new)), w))),
    wc: K.Yes(Bool.or(Nat.is_lt(St.PlaceN(M, Mg.Ref.is_new(U32.or(n, new)), w), M), Nat.is_le(Nat.add(St.Nc(w), M), St.PlaceN(M, Mg.Ref.is_new(U32.or(n, new)), w)))),
    en: {U32.inc(n) == U.U(St.Next(k, M, Con{Mg.Ent{U32.or(n, new), m, a, b, c}, w})) : U32},
    ro: K.Yes(Nat.is_le(Nat.add(St.Next(k, M, Con{Mg.Ent{U32.or(n, new), m, a, b, c}, w}), U32.to_nat(U32.sub(left, 1))), P.Pow(d))),
    md: K.Yes(Mode(k, M, Con{Mg.Ent{U32.or(n, new), m, a, b, c}, w})),
    nb: {St.Nb(Con{Mg.Ent{U32.or(n, new), m, a, b, c}, w}) == Bool.pick(Nat, k, St.Nb(w), 1n+St.Nb(w)) : Nat}}

# the room for a row more
def room_one(+q: Nat, +left: U32, +z: Nat, nz: K.No(U32.is_zero(left)), h: K.Yes(Nat.is_le(Nat.add(q, U32.to_nat(left)), z))) -> K.Yes(Nat.is_le(Nat.add(1n+q, U32.to_nat(U32.sub(left, 1))), z)):
  %K.add.succ(q, U32.to_nat(U32.sub(left, 1))) : K.Yes(Nat.is_le(_, z))
  %Gr.pred(left, nz) : K.Yes(Nat.is_le(Nat.add(q, _), z))
  h

def room_lt(+q: Nat, +left: U32, +z: Nat, nz: K.No(U32.is_zero(left)), h: K.Yes(Nat.is_le(Nat.add(q, U32.to_nat(left)), z))) -> K.Yes(Nat.is_lt(q, z)):
  K.le.lt(q, z, K.le.trans(1n+q, Nat.add(1n+q, U32.to_nat(U32.sub(left, 1))), z, K.le.add(1n+q, U32.to_nat(U32.sub(left, 1))), room_one(q, left, z, nz, h)))

def eq_zero(+x: Nat, h: K.Yes(Nat.is_eq(x, 0n))) -> {x == 0n : Nat}:
  K.eq.nat(x, 0n, h)

def knows_b(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ml: St.Based<c, w, m>) -> Knows<St.Ctx.checks(c)>:
  match ml:
    case St.Based.read{e, _, _, _, _, _, _, _, _, _}:
      Knows{False{}, Equal.sym(Bool, St.Ctx.checks(c), False{}, e)}
    case St.Based.check{e, _, _, _, _, _, _, _, _, _, _}:
      Knows{True{}, Equal.sym(Bool, St.Ctx.checks(c), True{}, e)}

def next_ok(
  -c: St.Ctx, -w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32, +v: St.World,
  ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}>, +nz: K.No(U32.is_zero(left)), -m: U32, -a: U32, -b: U32, -c3: U32
) -> Next<St.Ctx.checks(c), U32.to_nat(St.World.mark(v)), w, n, new, left, St.Ctx.d(c), m, a, b, c3>:
  match ok:
    case St.Ok{_, _, +d, St.Room{+hd, +eh}, _, St.Rows.Held{+u, +eu, _}, en, ro, _, _, nw, _, _, +ml, _}:
      -t3 = St.Ctx.checks(c)
      +t1 = St.World.mark(v)
      %eu : Next<t3, U32.to_nat(t1), _, n, new, left, St.Ctx.d(c), m, a, b, c3>
      %eh : Next<t3, U32.to_nat(t1), u, n, new, left, _, m, a, b, c3>
      {\{Knows: +x => +e => (%e : Next<_, U32.to_nat(t1), u, n, new, left, d, m, a, b, c3>; By.bool(x, k => @en2: {n == U.U(St.Next(k, U32.to_nat(t1), u)) : U32} -> @nw2: {new == B.New(k) : U32} -> @ro2: K.Yes(Nat.is_le(Nat.add(St.Next(k, U32.to_nat(t1), u), U32.to_nat(left)), P.Pow(d))) -> @md2: K.Yes(Mode(k, U32.to_nat(t1), u)) -> Next<k, U32.to_nat(t1), u, n, new, left, d, m, a, b, c3>, en2 => nw2 => +ro2 => +md2 => (%Equal.sym(U32, n, U.U(Nat.add(St.Nc(u), U32.to_nat(t1))), en2) : Next<True{}, U32.to_nat(t1), u, _, new, left, d, m, a, b, c3>; %Equal.sym(U32, new, 2147483648, nw2) : Next<True{}, U32.to_nat(t1), u, U.U(Nat.add(St.Nc(u), U32.to_nat(t1))), _, left, d, m, a, b, c3>; (+q = Nat.add(St.Nc(u), U32.to_nat(t1)); +hq = room_lt(q, left, P.Pow(d), nz, ro2); +sh = B.shape24(U.U(q), Kp.place_fits(d, hd, q, hq), B.bits(U.U(q))); +o = U32.or(U.U(q), 2147483648); -t4 = Mg.Ref.is_new(o); +nn = Rb.new_c(U.U(q), sh); +mq = L.le.up(St.Nc(u), U32.to_nat(t1)); +bq = K.lt.le.lt(St.Nb(u), U32.to_nat(t1), q, K.le.lt(St.Nb(u), U32.to_nat(t1), md2), mq); Next{ (%Equal.sym(Bool, t4, True{}, nn) : {o == St.Place(U32.to_nat(t1), _, u) : U32}; {==}), (%Equal.sym(Bool, t4, True{}, nn) : {S.Ref.at(o) == U.U(St.PlaceN(U32.to_nat(t1), _, u)) : U32}; Rb.at_c(U.U(q), sh)), (%Equal.sym(U32, S.Ref.at(o), U.U(q), Rb.at_c(U.U(q), sh)) : K.No(U32.is_zero(_)); By.nat(q, q2 => @fq: K.Yes(N.fits(32n, q2)) -> @h: K.Yes(Nat.is_lt(0n, q2)) -> K.No(U32.is_zero(U.U(q2))), fq => h => K.ff(K.No(U32.is_zero(U.U(0n))), h), p => fq => h => U321.succ.zero(p, fq))(P.fits_below(q, P.Pow(d), hq, Kp.pow_fits(d, hd)))(K.lt.le.lt(0n, U32.to_nat(t1), q, K.le.lt(0n, U32.to_nat(t1), K.le.trans(1n, 1n+St.Nb(u), U32.to_nat(t1), K.le.both(0n, St.Nb(u), K.le.of_zero(St.Nb(u))), md2)), mq))), (%Equal.sym(Bool, t4, True{}, nn) : {U.U(q) == U.U(St.PlaceN(U32.to_nat(t1), _, u)) : U32}; {==}), nn, K.lt.le.lt(St.Nb(u), q, P.Pow(d), bq, K.lt.weak(q, P.Pow(d), hq)), K.lt.weak(q, P.Pow(d), hq), (%Equal.sym(Bool, t4, True{}, nn) : K.Yes(Nat.is_lt(St.PlaceN(U32.to_nat(t1), _, u), P.Pow(d))); hq), (%Equal.sym(Bool, t4, True{}, nn) : K.Yes(Nat.is_lt(St.Nb(u), St.PlaceN(U32.to_nat(t1), _, u))); bq), (%Equal.sym(Bool, t4, True{}, nn) : K.Yes(Bool.or(Nat.is_lt(St.PlaceN(U32.to_nat(t1), _, u), U32.to_nat(t1)), Nat.is_le(q, St.PlaceN(U32.to_nat(t1), _, u)))); %Equal.sym(Bool, Nat.is_le(q, q), True{}, K.le.refl(q)) : K.Yes(Bool.or(Nat.is_lt(q, U32.to_nat(t1)), _)); K.or.t(Nat.is_lt(q, U32.to_nat(t1)))), (%Equal.sym(Bool, t4, True{}, nn) : {U32.inc(U.U(q)) == U.U(Nat.add(Bool.pick(Nat, _, 1n+St.Nc(u), St.Nc(u)), U32.to_nat(t1))) : U32}; {==}), (%Equal.sym(Bool, t4, True{}, nn) : K.Yes(Nat.is_le(Nat.add(Nat.add(Bool.pick(Nat, _, 1n+St.Nc(u), St.Nc(u)), U32.to_nat(t1)), U32.to_nat(U32.sub(left, 1))), P.Pow(d))); room_one(q, left, P.Pow(d), nz, ro2)), (%Equal.sym(Bool, t4, True{}, nn) : K.Yes(Nat.is_le(1n+Bool.pick(Nat, _, St.Nb(u), 1n+St.Nb(u)), U32.to_nat(t1))); md2), (%Equal.sym(Bool, t4, True{}, nn) : {Bool.pick(Nat, _, St.Nb(u), 1n+St.Nb(u)) == St.Nb(u) : Nat}; {==})})), en2 => nw2 => +ro2 => +md2 => (%Equal.sym(U32, n, U.U(1n+St.Nb(u)), en2) : Next<False{}, U32.to_nat(t1), u, _, new, left, d, m, a, b, c3>; %Equal.sym(U32, new, 0, nw2) : Next<False{}, U32.to_nat(t1), u, U.U(1n+St.Nb(u)), _, left, d, m, a, b, c3>; (+q3 : Nat = 1n+St.Nb(u); +hq2 = room_lt(q3, left, P.Pow(d), nz, ro2); +sh2 = B.shape24(U.U(q3), Kp.place_fits(d, hd, q3, hq2), B.bits(U.U(q3))); +o2 = U32.or(U.U(q3), 0); -t2 = Mg.Ref.is_new(o2); +ez = Ha.u32.or.zero(U.U(q3)); +nn2 = Equal.trans(Bool, t2, Mg.Ref.is_new(U.U(q3)), False{}, Equal.cong(U32, Bool, Mg.Ref.is_new, o2, U.U(q3), ez), Rb.new_b(U.U(q3), sh2)); +em = eq_zero(U32.to_nat(t1), K.and.l(Nat.is_eq(U32.to_nat(t1), 0n), Nat.is_eq(St.Nc(u), 0n), md2)); +ec = eq_zero(St.Nc(u), K.and.r(Nat.is_eq(U32.to_nat(t1), 0n), Nat.is_eq(St.Nc(u), 0n), md2)); Next{ (%Equal.sym(Bool, t2, False{}, nn2) : {o2 == St.Place(U32.to_nat(t1), _, u) : U32}; ez), (%Equal.sym(Bool, t2, False{}, nn2) : {S.Ref.at(o2) == U.U(St.PlaceN(U32.to_nat(t1), _, u)) : U32}; %Equal.sym(U32, o2, U.U(q3), ez) : {S.Ref.at(_) == U.U(q3) : U32}; Rb.at_b(U.U(q3), sh2)), (%Equal.sym(U32, o2, U.U(q3), ez) : K.No(U32.is_zero(S.Ref.at(_))); %Equal.sym(U32, S.Ref.at(U.U(q3)), U.U(q3), Rb.at_b(U.U(q3), sh2)) : K.No(U32.is_zero(_)); U321.succ.zero(St.Nb(u), P.fits_below(q3, P.Pow(d), hq2, Kp.pow_fits(d, hd)))), (%Equal.sym(Bool, t2, False{}, nn2) : {U.U(q3) == U.U(St.PlaceN(U32.to_nat(t1), _, u)) : U32}; {==}), nn2, K.lt.pred(St.Nb(u), P.Pow(d), hq2), (%Equal.sym(Nat, U32.to_nat(t1), 0n, em) : K.Yes(Nat.is_le(Nat.add(St.Nc(u), _), P.Pow(d))); %Equal.sym(Nat, St.Nc(u), 0n, ec) : K.Yes(Nat.is_le(Nat.add(_, 0n), P.Pow(d))); K.le.of_zero(P.Pow(d))), (%Equal.sym(Bool, t2, False{}, nn2) : K.Yes(Nat.is_lt(St.PlaceN(U32.to_nat(t1), _, u), P.Pow(d))); hq2), (%Equal.sym(Bool, t2, False{}, nn2) : K.Yes(Nat.is_lt(St.Nb(u), St.PlaceN(U32.to_nat(t1), _, u))); A1.lt.next(St.Nb(u))), (%Equal.sym(Bool, t2, False{}, nn2) : K.Yes(Bool.or(Nat.is_lt(St.PlaceN(U32.to_nat(t1), _, u), U32.to_nat(t1)), Nat.is_le(Nat.add(St.Nc(u), U32.to_nat(t1)), St.PlaceN(U32.to_nat(t1), _, u)))); %Equal.sym(Nat, U32.to_nat(t1), 0n, em) : K.Yes(Bool.or(Nat.is_lt(q3, _), Nat.is_le(Nat.add(St.Nc(u), _), q3))); %Equal.sym(Nat, St.Nc(u), 0n, ec) : K.Yes(Bool.or(Nat.is_lt(q3, 0n), Nat.is_le(Nat.add(_, 0n), q3))); {==}), (%Equal.sym(Bool, t2, False{}, nn2) : {U32.inc(U.U(q3)) == U.U(1n+Bool.pick(Nat, _, St.Nb(u), 1n+St.Nb(u))) : U32}; {==}), (%Equal.sym(Bool, t2, False{}, nn2) : K.Yes(Nat.is_le(Nat.add(1n+Bool.pick(Nat, _, St.Nb(u), 1n+St.Nb(u)), U32.to_nat(U32.sub(left, 1))), P.Pow(d))); room_one(q3, left, P.Pow(d), nz, ro2)), (%Equal.sym(Bool, t2, False{}, nn2) : K.Yes(Bool.and(Nat.is_eq(U32.to_nat(t1), 0n), Nat.is_eq(Bool.pick(Nat, _, 1n+St.Nc(u), St.Nc(u)), 0n))); md2), (%Equal.sym(Bool, t2, False{}, nn2) : {Bool.pick(Nat, _, St.Nb(u), 1n+St.Nb(u)) == 1n+St.Nb(u) : Nat}; {==})})))((%Equal.sym(Bool, x, t3, e) : {n == U.U(St.Next(_, U32.to_nat(t1), u)) : U32}; (%Equal.sym(Mg.Rows, u, w, eu) : {n == U.U(St.Next(t3, U32.to_nat(t1), _)) : U32}; en)))((%Equal.sym(Bool, x, t3, e) : {new == Bool.pick(U32, _, 2147483648, 0) : U32}; nw))((%Equal.sym(Bool, x, t3, e) : K.Yes(Nat.is_le(Nat.add(St.Next(_, U32.to_nat(t1), u), U32.to_nat(left)), P.Pow(d))); (%Equal.sym(Mg.Rows, u, w, eu) : K.Yes(Nat.is_le(Nat.add(St.Next(t3, U32.to_nat(t1), _), U32.to_nat(left)), P.Pow(d))); ro)))((%Equal.sym(Bool, x, t3, e) : K.Yes(Mode(_, U32.to_nat(t1), u)); (%Equal.sym(Mg.Rows, u, w, eu) : K.Yes(Mode(t3, U32.to_nat(t1), _)); mode_of(c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, ml))))); \{}} : @kn2: Knows<t3> -> Next<t3, U32.to_nat(t1), u, n, new, left, d, m, a, b, c3>}(knows_b(c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, ml))

# a row of the book has parts and a chain of the book
def old4(+a: U32, +b: U32, +c: U32, +f: U32, h: K.No(Mg.is_new.of2(a, b, c)), g: K.No(Mg.Ref.is_new(f))) -> K.No(Mg.Ref.is_new(U32.or(a, U32.or(b, U32.or(c, f))))):
  -t3 = Mg.Ref.is_new(U32.or(b, c))
  +t2 = Mg.Ref.is_new(b)
  +t1 = Mg.Ref.is_new(a)
  +h1 : K.No(Bool.or(t1, t3)) = (%Rs.new_or(a, U32.or(b, c)) : K.No(_); h)
  +h2 : K.No(Mg.or.is_new(b, c)) = (%Rs.new_or(b, c) : K.No(_); K.or.r(t1, t3, h1))
  %Equal.sym(Bool, Mg.Ref.is_new(U32.or(a, U32.or(b, U32.or(c, f)))), Bool.or(t1, Mg.is_new.of2(b, c, f)), Rs.new_or(a, U32.or(b, U32.or(c, f)))) : K.No(_)
  %Equal.sym(Bool, Mg.is_new.of2(b, c, f), Bool.or(t2, Mg.Ref.is_new(U32.or(c, f))), Rs.new_or(b, U32.or(c, f))) : K.No(Bool.or(t1, _))
  %Equal.sym(Bool, Mg.Ref.is_new(U32.or(c, f)), Mg.or.is_new(c, f), Rs.new_or(c, f)) : K.No(Bool.or(t1, Bool.or(t2, _)))
  %Equal.sym(Bool, t1, False{}, K.or.l(t1, t3, h1)) : K.No(Bool.or(_, Bool.or(t2, Mg.or.is_new(c, f))))
  %Equal.sym(Bool, t2, False{}, K.or.l(t2, Mg.Ref.is_new(c), h2)) : K.No(Bool.or(_, Mg.or.is_new(c, f)))
  %Equal.sym(Bool, Mg.Ref.is_new(c), False{}, K.or.r(t2, Mg.Ref.is_new(c), h2)) : K.No(Bool.or(_, Mg.Ref.is_new(f)))
  g

def num_old(-w: Mg.Rows, +f: U32, n: St.Num<False{}, w, f>) -> K.No(Mg.Ref.is_new(f)):
  match n:
    case St.Num.none{e}:
      %Equal.sym(U32, f, 0, Q.eq.of(f, 0, e)) : K.No(Mg.Ref.is_new(_))
      {==}
    case St.Num.some{_, _, _, _, _, _, _, _, _, ol}:
      K.not.t(Mg.Ref.is_new(f), ol)

def based_row(
  -c: St.Ctx, +w: Mg.Rows, -rows: Ar.Tree<S.Row>, -heads: Ar.Tree<S.Head>, -mask: U32, -weak: Ar.Tree<S.Weak>, -n: U32, -g: U32, -new: U32, -left: U32, +v: St.World,
  +o: U32, +m: U32, +a: U32, +b: U32, +c3: U32, -rows2: Ar.Tree<S.Row>, -heads2: Ar.Tree<S.Head>, -n2: U32, -left2: U32, fr2: P.Full(S.Row, St.Ctx.d(c), rows2),
  md: K.Yes(Mode(St.Ctx.checks(c), U32.to_nat(St.World.mark(v)), Con{Mg.Ent{o, m, a, b, c3}, w})),
  nb: {St.Nb(Con{Mg.Ent{o, m, a, b, c3}, w}) == Bool.pick(Nat, St.Ctx.checks(c), St.Nb(w), 1n+St.Nb(w)) : Nat},
  p: St.Based<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}>
) -> St.Based<c, Con{Mg.Ent{o, m, a, b, c3}, w}, St.M{rows2, heads2, mask, weak, n2, g, new, left2, v}>:
  match p:
    case St.Based.read{+e, _, eg, zw, zs, zb, uc, mz, _, ze}:
      -t1 = Nat.is_eq(St.Nc(Con{Mg.Ent{o, m, a, b, c3}, w}), 0n)
      +md2 : K.Yes(Bool.and(Nat.is_eq(U32.to_nat(St.World.mark(v)), 0n), t1)) = (%e : K.Yes(Mode(_, U32.to_nat(St.World.mark(v)), Con{Mg.Ent{o, m, a, b, c3}, w})); md)
      St.Based.read{e, fr2, eg, zw, zs, zb, uc, mz, eq_zero(St.Nc(Con{Mg.Ent{o, m, a, b, c3}, w}), K.and.r(Nat.is_eq(U32.to_nat(St.World.mark(v)), 0n), t1, md2)), ze}
    case St.Based.check{+e, _, et, _, b0, ob, dn, fd, fn, ln, de}:
      -t2: Mg.Ent = Mg.Ent{o, m, a, b, c3}
      +nb2 : {St.Nb(Con{t2, w}) == St.Nb(w) : Nat} = (%e : {St.Nb(Con{t2, w}) == Bool.pick(Nat, _, St.Nb(w), 1n+St.Nb(w)) : Nat}; nb)
      St.Based.check{e, fr2,
        (%Equal.sym(Nat, St.Nb(Con{t2, w}), St.Nb(w), nb2) : {St.World.top(v) == U.U(1n+_) : U32}; et),
        (%e : K.Yes(Mode(_, U32.to_nat(St.World.mark(v)), Con{t2, w})); md), b0, ob, dn, fd, fn, ln, de}

# the state with the row at n, and the number t of it in the finder
def row_ok(
  -c: St.Ctx, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32, +v: St.World,
  ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}>, +nz: K.No(U32.is_zero(left)), +h: U32, +first: U32, +nf: St.Num<St.Ctx.checks(c), w, first>,
  +m: U32, +a: U32, +b: U32, +c3: U32, +op: K.Yes(St.Parts.ok(St.Ctx.checks(c), m, a, b, c3)), +t: U32, nt: St.Num<St.Ctx.checks(c), Con{Mg.Ent{U32.or(n, new), m, a, b, c3}, w}, t>,
  nx: Next<St.Ctx.checks(c), U32.to_nat(St.World.mark(v)), w, n, new, left, St.Ctx.d(c), m, a, b, c3>
) -> St.Ok<c, Con{Mg.Ent{U32.or(n, new), m, a, b, c3}, w}, St.M{P.With(S.Row, rows, n, S.Row{m, a, b, c3, first}), P.With(S.Head, heads, h, S.Head{g, t}), mask, weak, U32.inc(n), g, new, U32.sub(left, 1), v}>:
  match ok nx:
    case St.Ok{no, +x0, +d, St.Room{+hd, +eh}, +fr, +rk, _, _, hs, ws, nw, gb, mk, +ml, wk} Next{+ei, +ea, +nz2, +ep, +nn, +hb, +hc, +hp, +wb, +wc, +en2, +ro2, +md, +nb}:
      -t2 = Mg.Ref.is_new(U32.or(a, U32.or(b, U32.or(c3, first))))
      -t1 = St.Ctx.checks(c)
      +M0 = U32.to_nat(St.World.mark(v))
      +o = U32.or(n, new)
      +t4 = Mg.Ref.is_new(o)
      +e1 = {Mg.Ent{o, m, a, b, c3} : Mg.Ent}
      +w2 = {Con{Mg.Ent{o, m, a, b, c3}, w} : Mg.Rows}
      +y = {S.Row{m, a, b, c3, first} : S.Row}
      -t3 = P.With(S.Row, rows, n, y)
      +pl = St.PlaceN(M0, t4, w)
      +hf = Kp.pow_fits(d, hd)
      +x = {Mg.Ext.more{e1, w, Mg.Ext.same{{==}}, {==}} : Mg.Ext<w, Con{Mg.Ent{U32.or(n, new), m, a, b, c3}, w}>}
      +fr2 = P.with_full(S.Row, d, rows, n, y, fr)
      +dd = dead_nz(left, U32.is_zero(U32.sub(left, 1)), nz)
      +m1 = {St.M{rows, heads, mask, weak, n, g, new, left, v} : St.M}
      +m2 = {St.M{P.With(S.Row, rows, n, S.Row{m, a, b, c3, first}), P.With(S.Head, heads, h, S.Head{g, t}), mask, weak, U32.inc(n), g, new, U32.sub(left, 1), v} : St.M}
      St.Ok{
        no, Mg.Ext.more{e1, w, x0, {==}}, d, St.Room{hd, eh}, fr2,
        St.Rows.Held{w2, {==}, St.Row.Ok{o, m, a, b, c3, first, {==}, ei, ea, nz2,
          (%ep : {P.At(S.Row, t3, _) == y : S.Row}; P.with_same(S.Row, rows, n, y)),
          op, {\{Knows: +x3 => +e => By.bool(x3, x2 => @nn2: {t4 == x2 : Bool} -> @op2: K.Yes(St.Parts.ok(x2, m, a, b, c3)) -> @nf2: St.Num<x2, w, first> -> K.Yes(St.Stays(o, a, b, c3, first)), nn2 => op2 => nf2 => (%Equal.sym(Bool, t4, True{}, nn2) : K.Yes(Bool.or(_, Bool.not(t2))); {==}), nn2 => op2 => nf2 => (%Equal.sym(Bool, t4, False{}, nn2) : K.Yes(Bool.or(_, Bool.not(t2))); %Equal.sym(Bool, t2, False{}, old4(a, b, c3, first, K.not.t(Mg.is_new.of2(a, b, c3), K.and.l(Bool.not(Mg.is_new.of2(a, b, c3)), Bool.or(Bool.not(U32.is_eq(U32.shrn(m, 27n), 24)), S.Ref.is_closed(b)), op2)), num_old(w, first, nf2))) : K.Yes(Bool.or(False{}, Bool.not(_))); {==}))((%Equal.sym(Bool, x3, t1, e) : {t4 == _ : Bool}; nn))((%Equal.sym(Bool, x3, t1, e) : K.Yes(St.Parts.ok(_, m, a, b, c3)); op))((%Equal.sym(Bool, x3, t1, e) : St.Num<_, w, first>; nf)); \{}} : @kn2: Knows<t1> -> K.Yes(St.Stays(o, a, b, c3, first))}(knows_b(c, w, m1, ml)), Kp.num_up(t1, w, w2, x, first, nf),
          Kp.rows_up(t1, M0, w, w, w2, x, t3,
            (%Equal.sym(U32, n, U.U(pl), ep) : St.Rows.Ok(t1, M0, w, w, P.With(S.Row, rows, _, y));
             R.write_ok(t1, M0, w, w, rows, d, fr, hf,
               (%Equal.sym(Nat, d, St.Ctx.d(c), eh) : K.Yes(Nat.is_lt(St.Nb(w), P.Pow(_))); hb),
               (%Equal.sym(Nat, d, St.Ctx.d(c), eh) : K.Yes(Nat.is_le(Nat.add(St.Nc(w), M0), P.Pow(_))); hc), pl,
               (%Equal.sym(Nat, d, St.Ctx.d(c), eh) : K.Yes(Nat.is_lt(pl, P.Pow(_))); hp), y,
               St.rows_ok(t1, M0, w, rows, rk), R.Write.new{wb, wc})))}},
        en2, (%Equal.sym(Nat, d, St.Ctx.d(c), eh) : K.Yes(Nat.is_le(Nat.add(St.Next(t1, M0, w2), U32.to_nat(U32.sub(left, 1))), P.Pow(_))); ro2),
        P.with_all(S.Head, z => St.HeadOk<t1, w2, g, z>, heads, h, S.Head{g, t}, Kp.heads_up(t1, w, w2, x, g, g, Kp.Stamp.same{{==}}, heads, hs), St.HeadOk.now{t, {==}, nt}),
        Kp.weaks_up(St.Ctx.N(c), St.Ctx.ds(c), w, w2, x, g, g, Kp.Stamp.same{{==}}, m1, m2, dd, weak, ws), nw, Gr.small_same(m1, m2, {==}, {==}, gb), mk,
        based_row(c, w, rows, heads, mask, weak, n, g, new, left, v, o, m, a, b, c3, t3, P.With(S.Head, heads, h, S.Head{g, t}), U32.inc(n), U32.sub(left, 1),
          (%eh : P.Full(S.Row, _, t3); fr2), md, nb, ml),
        Kp.world_up(t1, St.Ctx.N(c), St.Ctx.ds(c), w, w2, x, m1, m2, Kp.Stamp.same{{==}}, dd, v, wk)}
