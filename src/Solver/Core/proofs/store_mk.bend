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

# A term is made
# ==============

# Small facts
# -----------

def or_true(b: Bool) -> {Bool.or(b, True{}) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def and_l(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def and_r(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      Ar.no({b == True{} : Bool}, h)

def full_small(p: Bool, q: Bool) -> {Bool.or(Bool.not(Bool.and(p, q)), p) == True{} : Bool}:
  match p q:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} _:
      {==}

# a step less than some steps
def dead_nz(-l: U32, -b: Bool, nz: {U32.is_zero(l) == False{} : Bool}) -> {Bool.or(Bool.not(U32.is_zero(l)), b) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_zero(l), False{}, nz) : {Bool.or(Bool.not(_), b) == True{} : Bool}
  {==}

def pred_le(+l: U32, nz: {U32.is_zero(l) == False{} : Bool}) -> {Nat.is_le(U32.to_nat(U32.sub(l, 1)), U32.to_nat(l)) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat(l), 1n+U32.to_nat(U32.sub(l, 1)), Gr.pred(l, nz)) : {Nat.is_le(U32.to_nat(U32.sub(l, 1)), _) == True{} : Bool}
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

def mode_of(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ml: St.Based<c, w, m>) -> {Mode(St.Ctx.checks(c), St.Mark(m), w) == True{} : Bool}:
  match ml:
    case St.Based.read{+e, _, _, _, _, _, _, mz, nc, _}:
      %Equal.sym(Bool, St.Ctx.checks(c), False{}, e) : {Mode(_, St.Mark(m), w) == True{} : Bool}
      %Equal.sym(Nat, St.Mark(m), 0n, mz) : {Bool.and(Nat.is_eq(_, 0n), Nat.is_eq(St.Nc(w), 0n)) == True{} : Bool}
      %Equal.sym(Nat, St.Nc(w), 0n, nc) : {Bool.and(Nat.is_eq(0n, 0n), Nat.is_eq(_, 0n)) == True{} : Bool}
      {==}
    case St.Based.check{+e, _, _, tm, _, _, _, _, _, _, _}:
      %Equal.sym(Bool, St.Ctx.checks(c), True{}, e) : {Mode(_, St.Mark(m), w) == True{} : Bool}
      tm

# the place n of the row that comes after the rows w, its number with new, and what holds after it
type Next<-k: Bool, -M: Nat, -w: Mg.Rows, -n: U32, -new: U32, -left: U32, -d: Nat, -m: U32, -a: U32, -b: U32, -c: U32> is Data:
  Next{
    ei: {U32.or(n, new) == St.Place(M, Mg.Ref.is_new(U32.or(n, new)), w) : U32},
    ea: {S.Ref.at(U32.or(n, new)) == U.U(St.PlaceN(M, Mg.Ref.is_new(U32.or(n, new)), w)) : U32},
    nz: {U32.is_zero(S.Ref.at(U32.or(n, new))) == False{} : Bool},
    ep: {n == U.U(St.PlaceN(M, Mg.Ref.is_new(U32.or(n, new)), w)) : U32},
    nn: {Mg.Ref.is_new(U32.or(n, new)) == k : Bool},
    hb: {Nat.is_lt(St.Nb(w), P.Pow(d)) == True{} : Bool}, hc: {Nat.is_le(Nat.add(St.Nc(w), M), P.Pow(d)) == True{} : Bool},
    hp: {Nat.is_lt(St.PlaceN(M, Mg.Ref.is_new(U32.or(n, new)), w), P.Pow(d)) == True{} : Bool},
    wb: {Nat.is_lt(St.Nb(w), St.PlaceN(M, Mg.Ref.is_new(U32.or(n, new)), w)) == True{} : Bool},
    wc: {Bool.or(Nat.is_lt(St.PlaceN(M, Mg.Ref.is_new(U32.or(n, new)), w), M), Nat.is_le(Nat.add(St.Nc(w), M), St.PlaceN(M, Mg.Ref.is_new(U32.or(n, new)), w))) == True{} : Bool},
    en: {U32.inc(n) == U.U(St.Next(k, M, Con{Mg.Ent{U32.or(n, new), m, a, b, c}, w})) : U32},
    ro: {Nat.is_le(Nat.add(St.Next(k, M, Con{Mg.Ent{U32.or(n, new), m, a, b, c}, w}), U32.to_nat(U32.sub(left, 1))), P.Pow(d)) == True{} : Bool},
    md: {Mode(k, M, Con{Mg.Ent{U32.or(n, new), m, a, b, c}, w}) == True{} : Bool},
    nb: {St.Nb(Con{Mg.Ent{U32.or(n, new), m, a, b, c}, w}) == Bool.pick(Nat, k, St.Nb(w), 1n+St.Nb(w)) : Nat}}

# the room for a row more
def room_one(+q: Nat, +left: U32, +z: Nat, nz: {U32.is_zero(left) == False{} : Bool}, h: {Nat.is_le(Nat.add(q, U32.to_nat(left)), z) == True{} : Bool}) -> {Nat.is_le(Nat.add(1n+q, U32.to_nat(U32.sub(left, 1))), z) == True{} : Bool}:
  %K.add.succ(q, U32.to_nat(U32.sub(left, 1))) : {Nat.is_le(_, z) == True{} : Bool}
  %Gr.pred(left, nz) : {Nat.is_le(Nat.add(q, _), z) == True{} : Bool}
  h

def room_lt(+q: Nat, +left: U32, +z: Nat, nz: {U32.is_zero(left) == False{} : Bool}, h: {Nat.is_le(Nat.add(q, U32.to_nat(left)), z) == True{} : Bool}) -> {Nat.is_lt(q, z) == True{} : Bool}:
  Gr.len_lt(q, U32.to_nat(U32.sub(left, 1)), z, room_one(q, left, z, nz, h))

def eq_zero(+x: Nat, h: {Nat.is_eq(x, 0n) == True{} : Bool}) -> {x == 0n : Nat}:
  K.eq.nat(x, 0n, h)

def knows_b(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ml: St.Based<c, w, m>) -> Knows<St.Ctx.checks(c)>:
  match ml:
    case St.Based.read{e, _, _, _, _, _, _, _, _, _}:
      Knows{False{}, Equal.sym(Bool, St.Ctx.checks(c), False{}, e)}
    case St.Based.check{e, _, _, _, _, _, _, _, _, _, _}:
      Knows{True{}, Equal.sym(Bool, St.Ctx.checks(c), True{}, e)}

def next_ok(
  -c: St.Ctx, -w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32, +v: St.World,
  ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}>, +nz: {U32.is_zero(left) == False{} : Bool}, -m: U32, -a: U32, -b: U32, -c3: U32
) -> Next<St.Ctx.checks(c), U32.to_nat(St.World.mark(v)), w, n, new, left, St.Ctx.d(c), m, a, b, c3>:
  match ok:
    case St.Ok{_, _, +d, St.Room{+hd, +eh}, _, St.Rows.Held{+u, +eu, _}, en, ro, _, _, nw, _, _, +ml, _}:
      %eu : Next<St.Ctx.checks(c), U32.to_nat(St.World.mark(v)), _, n, new, left, St.Ctx.d(c), m, a, b, c3>
      %eh : Next<St.Ctx.checks(c), U32.to_nat(St.World.mark(v)), u, n, new, left, _, m, a, b, c3>
      {\{Knows: +x => +e => (%e : Next<_, U32.to_nat(St.World.mark(v)), u, n, new, left, d, m, a, b, c3>; By.bool(x, k => @en2: {n == U.U(St.Next(k, U32.to_nat(St.World.mark(v)), u)) : U32} -> @nw2: {new == B.New(k) : U32} -> @ro2: {Nat.is_le(Nat.add(St.Next(k, U32.to_nat(St.World.mark(v)), u), U32.to_nat(left)), P.Pow(d)) == True{} : Bool} -> @md2: {Mode(k, U32.to_nat(St.World.mark(v)), u) == True{} : Bool} -> Next<k, U32.to_nat(St.World.mark(v)), u, n, new, left, d, m, a, b, c3>, en2 => nw2 => +ro2 => +md2 => (%Equal.sym(U32, n, U.U(Nat.add(St.Nc(u), U32.to_nat(St.World.mark(v)))), en2) : Next<True{}, U32.to_nat(St.World.mark(v)), u, _, new, left, d, m, a, b, c3>; %Equal.sym(U32, new, 2147483648, nw2) : Next<True{}, U32.to_nat(St.World.mark(v)), u, U.U(Nat.add(St.Nc(u), U32.to_nat(St.World.mark(v)))), _, left, d, m, a, b, c3>; (+q = Nat.add(St.Nc(u), U32.to_nat(St.World.mark(v))); +hq = room_lt(q, left, P.Pow(d), nz, ro2); +sh = B.shape24(U.U(q), Kp.place_fits(d, hd, q, hq), B.bits(U.U(q))); +o = U32.or(U.U(q), 2147483648); +nn = Rb.new_c(U.U(q), sh); +mq = R.le_add(St.Nc(u), U32.to_nat(St.World.mark(v))); +bq = R.lt_le_lt(St.Nb(u), U32.to_nat(St.World.mark(v)), q, K.le.lt(St.Nb(u), U32.to_nat(St.World.mark(v)), md2), mq); Next{ (%Equal.sym(Bool, Mg.Ref.is_new(o), True{}, nn) : {o == St.Place(U32.to_nat(St.World.mark(v)), _, u) : U32}; {==}), (%Equal.sym(Bool, Mg.Ref.is_new(o), True{}, nn) : {S.Ref.at(o) == U.U(St.PlaceN(U32.to_nat(St.World.mark(v)), _, u)) : U32}; Rb.at_c(U.U(q), sh)), (%Equal.sym(U32, S.Ref.at(o), U.U(q), Rb.at_c(U.U(q), sh)) : {U32.is_zero(_) == False{} : Bool}; By.nat(q, q2 => @fq: {N.fits(32n, q2) == True{} : Bool} -> @h: {Nat.is_lt(0n, q2) == True{} : Bool} -> {U32.is_zero(U.U(q2)) == False{} : Bool}, fq => h => K.ff({U32.is_zero(U.U(0n)) == False{} : Bool}, h), p => fq => h => U321.succ.zero(p, fq))(P.fits_below(q, P.Pow(d), hq, Kp.pow_fits(d, hd)))(R.lt_le_lt(0n, U32.to_nat(St.World.mark(v)), q, K.le.lt(0n, U32.to_nat(St.World.mark(v)), K.le.trans(1n, 1n+St.Nb(u), U32.to_nat(St.World.mark(v)), K.le.both(0n, St.Nb(u), K.le.of_zero(St.Nb(u))), md2)), mq))), (%Equal.sym(Bool, Mg.Ref.is_new(o), True{}, nn) : {U.U(q) == U.U(St.PlaceN(U32.to_nat(St.World.mark(v)), _, u)) : U32}; {==}), nn, R.lt_le_lt(St.Nb(u), q, P.Pow(d), bq, K.lt.weak(q, P.Pow(d), hq)), K.lt.weak(q, P.Pow(d), hq), (%Equal.sym(Bool, Mg.Ref.is_new(o), True{}, nn) : {Nat.is_lt(St.PlaceN(U32.to_nat(St.World.mark(v)), _, u), P.Pow(d)) == True{} : Bool}; hq), (%Equal.sym(Bool, Mg.Ref.is_new(o), True{}, nn) : {Nat.is_lt(St.Nb(u), St.PlaceN(U32.to_nat(St.World.mark(v)), _, u)) == True{} : Bool}; bq), (%Equal.sym(Bool, Mg.Ref.is_new(o), True{}, nn) : {Bool.or(Nat.is_lt(St.PlaceN(U32.to_nat(St.World.mark(v)), _, u), U32.to_nat(St.World.mark(v))), Nat.is_le(q, St.PlaceN(U32.to_nat(St.World.mark(v)), _, u))) == True{} : Bool}; %Equal.sym(Bool, Nat.is_le(q, q), True{}, K.le.refl(q)) : {Bool.or(Nat.is_lt(q, U32.to_nat(St.World.mark(v))), _) == True{} : Bool}; or_true(Nat.is_lt(q, U32.to_nat(St.World.mark(v))))), (%Equal.sym(Bool, Mg.Ref.is_new(o), True{}, nn) : {U32.inc(U.U(q)) == U.U(Nat.add(Bool.pick(Nat, _, 1n+St.Nc(u), St.Nc(u)), U32.to_nat(St.World.mark(v)))) : U32}; {==}), (%Equal.sym(Bool, Mg.Ref.is_new(o), True{}, nn) : {Nat.is_le(Nat.add(Nat.add(Bool.pick(Nat, _, 1n+St.Nc(u), St.Nc(u)), U32.to_nat(St.World.mark(v))), U32.to_nat(U32.sub(left, 1))), P.Pow(d)) == True{} : Bool}; room_one(q, left, P.Pow(d), nz, ro2)), (%Equal.sym(Bool, Mg.Ref.is_new(o), True{}, nn) : {Nat.is_le(1n+Bool.pick(Nat, _, St.Nb(u), 1n+St.Nb(u)), U32.to_nat(St.World.mark(v))) == True{} : Bool}; md2), (%Equal.sym(Bool, Mg.Ref.is_new(o), True{}, nn) : {Bool.pick(Nat, _, St.Nb(u), 1n+St.Nb(u)) == St.Nb(u) : Nat}; {==})})), en2 => nw2 => +ro2 => +md2 => (%Equal.sym(U32, n, U.U(1n+St.Nb(u)), en2) : Next<False{}, U32.to_nat(St.World.mark(v)), u, _, new, left, d, m, a, b, c3>; %Equal.sym(U32, new, 0, nw2) : Next<False{}, U32.to_nat(St.World.mark(v)), u, U.U(1n+St.Nb(u)), _, left, d, m, a, b, c3>; (+q3 : Nat = 1n+St.Nb(u); +hq2 = room_lt(q3, left, P.Pow(d), nz, ro2); +sh2 = B.shape24(U.U(q3), Kp.place_fits(d, hd, q3, hq2), B.bits(U.U(q3))); +o2 = U32.or(U.U(q3), 0); +ez = Rb.or_zero(U.U(q3)); +nn2 = Equal.trans(Bool, Mg.Ref.is_new(o2), Mg.Ref.is_new(U.U(q3)), False{}, Equal.cong(U32, Bool, Mg.Ref.is_new, o2, U.U(q3), ez), Rb.new_b(U.U(q3), sh2)); +em = eq_zero(U32.to_nat(St.World.mark(v)), and_l(Nat.is_eq(U32.to_nat(St.World.mark(v)), 0n), Nat.is_eq(St.Nc(u), 0n), md2)); +ec = eq_zero(St.Nc(u), and_r(Nat.is_eq(U32.to_nat(St.World.mark(v)), 0n), Nat.is_eq(St.Nc(u), 0n), md2)); Next{ (%Equal.sym(Bool, Mg.Ref.is_new(o2), False{}, nn2) : {o2 == St.Place(U32.to_nat(St.World.mark(v)), _, u) : U32}; ez), (%Equal.sym(Bool, Mg.Ref.is_new(o2), False{}, nn2) : {S.Ref.at(o2) == U.U(St.PlaceN(U32.to_nat(St.World.mark(v)), _, u)) : U32}; %Equal.sym(U32, o2, U.U(q3), ez) : {S.Ref.at(_) == U.U(q3) : U32}; Rb.at_b(U.U(q3), sh2)), (%Equal.sym(U32, o2, U.U(q3), ez) : {U32.is_zero(S.Ref.at(_)) == False{} : Bool}; %Equal.sym(U32, S.Ref.at(U.U(q3)), U.U(q3), Rb.at_b(U.U(q3), sh2)) : {U32.is_zero(_) == False{} : Bool}; U321.succ.zero(St.Nb(u), P.fits_below(q3, P.Pow(d), hq2, Kp.pow_fits(d, hd)))), (%Equal.sym(Bool, Mg.Ref.is_new(o2), False{}, nn2) : {U.U(q3) == U.U(St.PlaceN(U32.to_nat(St.World.mark(v)), _, u)) : U32}; {==}), nn2, K.lt.pred(St.Nb(u), P.Pow(d), hq2), (%Equal.sym(Nat, U32.to_nat(St.World.mark(v)), 0n, em) : {Nat.is_le(Nat.add(St.Nc(u), _), P.Pow(d)) == True{} : Bool}; %Equal.sym(Nat, St.Nc(u), 0n, ec) : {Nat.is_le(Nat.add(_, 0n), P.Pow(d)) == True{} : Bool}; K.le.of_zero(P.Pow(d))), (%Equal.sym(Bool, Mg.Ref.is_new(o2), False{}, nn2) : {Nat.is_lt(St.PlaceN(U32.to_nat(St.World.mark(v)), _, u), P.Pow(d)) == True{} : Bool}; hq2), (%Equal.sym(Bool, Mg.Ref.is_new(o2), False{}, nn2) : {Nat.is_lt(St.Nb(u), St.PlaceN(U32.to_nat(St.World.mark(v)), _, u)) == True{} : Bool}; R.lt_self(St.Nb(u))), (%Equal.sym(Bool, Mg.Ref.is_new(o2), False{}, nn2) : {Bool.or(Nat.is_lt(St.PlaceN(U32.to_nat(St.World.mark(v)), _, u), U32.to_nat(St.World.mark(v))), Nat.is_le(Nat.add(St.Nc(u), U32.to_nat(St.World.mark(v))), St.PlaceN(U32.to_nat(St.World.mark(v)), _, u))) == True{} : Bool}; %Equal.sym(Nat, U32.to_nat(St.World.mark(v)), 0n, em) : {Bool.or(Nat.is_lt(q3, _), Nat.is_le(Nat.add(St.Nc(u), _), q3)) == True{} : Bool}; %Equal.sym(Nat, St.Nc(u), 0n, ec) : {Bool.or(Nat.is_lt(q3, 0n), Nat.is_le(Nat.add(_, 0n), q3)) == True{} : Bool}; {==}), (%Equal.sym(Bool, Mg.Ref.is_new(o2), False{}, nn2) : {U32.inc(U.U(q3)) == U.U(1n+Bool.pick(Nat, _, St.Nb(u), 1n+St.Nb(u))) : U32}; {==}), (%Equal.sym(Bool, Mg.Ref.is_new(o2), False{}, nn2) : {Nat.is_le(Nat.add(1n+Bool.pick(Nat, _, St.Nb(u), 1n+St.Nb(u)), U32.to_nat(U32.sub(left, 1))), P.Pow(d)) == True{} : Bool}; room_one(q3, left, P.Pow(d), nz, ro2)), (%Equal.sym(Bool, Mg.Ref.is_new(o2), False{}, nn2) : {Bool.and(Nat.is_eq(U32.to_nat(St.World.mark(v)), 0n), Nat.is_eq(Bool.pick(Nat, _, 1n+St.Nc(u), St.Nc(u)), 0n)) == True{} : Bool}; md2), (%Equal.sym(Bool, Mg.Ref.is_new(o2), False{}, nn2) : {Bool.pick(Nat, _, St.Nb(u), 1n+St.Nb(u)) == 1n+St.Nb(u) : Nat}; {==})})))((%Equal.sym(Bool, x, St.Ctx.checks(c), e) : {n == U.U(St.Next(_, U32.to_nat(St.World.mark(v)), u)) : U32}; (%Equal.sym(Mg.Rows, u, w, eu) : {n == U.U(St.Next(St.Ctx.checks(c), U32.to_nat(St.World.mark(v)), _)) : U32}; en)))((%Equal.sym(Bool, x, St.Ctx.checks(c), e) : {new == Bool.pick(U32, _, 2147483648, 0) : U32}; nw))((%Equal.sym(Bool, x, St.Ctx.checks(c), e) : {Nat.is_le(Nat.add(St.Next(_, U32.to_nat(St.World.mark(v)), u), U32.to_nat(left)), P.Pow(d)) == True{} : Bool}; (%Equal.sym(Mg.Rows, u, w, eu) : {Nat.is_le(Nat.add(St.Next(St.Ctx.checks(c), U32.to_nat(St.World.mark(v)), _), U32.to_nat(left)), P.Pow(d)) == True{} : Bool}; ro)))((%Equal.sym(Bool, x, St.Ctx.checks(c), e) : {Mode(_, U32.to_nat(St.World.mark(v)), u) == True{} : Bool}; (%Equal.sym(Mg.Rows, u, w, eu) : {Mode(St.Ctx.checks(c), U32.to_nat(St.World.mark(v)), _) == True{} : Bool}; mode_of(c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, ml))))); \{}} : @kn2: Knows<St.Ctx.checks(c)> -> Next<St.Ctx.checks(c), U32.to_nat(St.World.mark(v)), u, n, new, left, d, m, a, b, c3>}(knows_b(c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, ml))

# a row of the book has parts and a chain of the book
def old4(+a: U32, +b: U32, +c: U32, +f: U32, h: {Mg.Ref.is_new(U32.or(a, U32.or(b, c))) == False{} : Bool}, g: {Mg.Ref.is_new(f) == False{} : Bool}) -> {Mg.Ref.is_new(U32.or(a, U32.or(b, U32.or(c, f)))) == False{} : Bool}:
  +h1 : {Bool.or(Mg.Ref.is_new(a), Mg.Ref.is_new(U32.or(b, c))) == False{} : Bool} = (%Rs.new_or(a, U32.or(b, c)) : {_ == False{} : Bool}; h)
  +h2 : {Bool.or(Mg.Ref.is_new(b), Mg.Ref.is_new(c)) == False{} : Bool} = (%Rs.new_or(b, c) : {_ == False{} : Bool}; Rs.or_r(Mg.Ref.is_new(a), Mg.Ref.is_new(U32.or(b, c)), h1))
  %Equal.sym(Bool, Mg.Ref.is_new(U32.or(a, U32.or(b, U32.or(c, f)))), Bool.or(Mg.Ref.is_new(a), Mg.Ref.is_new(U32.or(b, U32.or(c, f)))), Rs.new_or(a, U32.or(b, U32.or(c, f)))) : {_ == False{} : Bool}
  %Equal.sym(Bool, Mg.Ref.is_new(U32.or(b, U32.or(c, f))), Bool.or(Mg.Ref.is_new(b), Mg.Ref.is_new(U32.or(c, f))), Rs.new_or(b, U32.or(c, f))) : {Bool.or(Mg.Ref.is_new(a), _) == False{} : Bool}
  %Equal.sym(Bool, Mg.Ref.is_new(U32.or(c, f)), Bool.or(Mg.Ref.is_new(c), Mg.Ref.is_new(f)), Rs.new_or(c, f)) : {Bool.or(Mg.Ref.is_new(a), Bool.or(Mg.Ref.is_new(b), _)) == False{} : Bool}
  %Equal.sym(Bool, Mg.Ref.is_new(a), False{}, Rs.or_l(Mg.Ref.is_new(a), Mg.Ref.is_new(U32.or(b, c)), h1)) : {Bool.or(_, Bool.or(Mg.Ref.is_new(b), Bool.or(Mg.Ref.is_new(c), Mg.Ref.is_new(f)))) == False{} : Bool}
  %Equal.sym(Bool, Mg.Ref.is_new(b), False{}, Rs.or_l(Mg.Ref.is_new(b), Mg.Ref.is_new(c), h2)) : {Bool.or(_, Bool.or(Mg.Ref.is_new(c), Mg.Ref.is_new(f))) == False{} : Bool}
  %Equal.sym(Bool, Mg.Ref.is_new(c), False{}, Rs.or_r(Mg.Ref.is_new(b), Mg.Ref.is_new(c), h2)) : {Bool.or(_, Mg.Ref.is_new(f)) == False{} : Bool}
  g

def num_old(-w: Mg.Rows, +f: U32, n: St.Num<False{}, w, f>) -> {Mg.Ref.is_new(f) == False{} : Bool}:
  match n:
    case St.Num.none{e}:
      %Equal.sym(U32, f, 0, U.zero.eq(f, e)) : {Mg.Ref.is_new(_) == False{} : Bool}
      {==}
    case St.Num.some{_, _, _, _, _, _, _, _, _, ol}:
      Rs.not_true(Mg.Ref.is_new(f), ol)

def based_row(
  -c: St.Ctx, +w: Mg.Rows, -rows: Ar.Tree<S.Row>, -heads: Ar.Tree<S.Head>, -mask: U32, -weak: Ar.Tree<S.Weak>, -n: U32, -g: U32, -new: U32, -left: U32, +v: St.World,
  +o: U32, +m: U32, +a: U32, +b: U32, +c3: U32, -rows2: Ar.Tree<S.Row>, -heads2: Ar.Tree<S.Head>, -n2: U32, -left2: U32, fr2: P.Full(S.Row, St.Ctx.d(c), rows2),
  md: {Mode(St.Ctx.checks(c), U32.to_nat(St.World.mark(v)), Con{Mg.Ent{o, m, a, b, c3}, w}) == True{} : Bool},
  nb: {St.Nb(Con{Mg.Ent{o, m, a, b, c3}, w}) == Bool.pick(Nat, St.Ctx.checks(c), St.Nb(w), 1n+St.Nb(w)) : Nat},
  p: St.Based<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}>
) -> St.Based<c, Con{Mg.Ent{o, m, a, b, c3}, w}, St.M{rows2, heads2, mask, weak, n2, g, new, left2, v}>:
  match p:
    case St.Based.read{+e, _, eg, zw, zs, zb, uc, mz, _, ze}:
      +md2 : {Bool.and(Nat.is_eq(U32.to_nat(St.World.mark(v)), 0n), Nat.is_eq(St.Nc(Con{Mg.Ent{o, m, a, b, c3}, w}), 0n)) == True{} : Bool} = (%e : {Mode(_, U32.to_nat(St.World.mark(v)), Con{Mg.Ent{o, m, a, b, c3}, w}) == True{} : Bool}; md)
      St.Based.read{e, fr2, eg, zw, zs, zb, uc, mz, eq_zero(St.Nc(Con{Mg.Ent{o, m, a, b, c3}, w}), and_r(Nat.is_eq(U32.to_nat(St.World.mark(v)), 0n), Nat.is_eq(St.Nc(Con{Mg.Ent{o, m, a, b, c3}, w}), 0n), md2)), ze}
    case St.Based.check{+e, _, et, _, b0, ob, dn, fd, fn, ln, de}:
      +nb2 : {St.Nb(Con{Mg.Ent{o, m, a, b, c3}, w}) == St.Nb(w) : Nat} = (%e : {St.Nb(Con{Mg.Ent{o, m, a, b, c3}, w}) == Bool.pick(Nat, _, St.Nb(w), 1n+St.Nb(w)) : Nat}; nb)
      St.Based.check{e, fr2,
        (%Equal.sym(Nat, St.Nb(Con{Mg.Ent{o, m, a, b, c3}, w}), St.Nb(w), nb2) : {St.World.top(v) == U.U(1n+_) : U32}; et),
        (%e : {Mode(_, U32.to_nat(St.World.mark(v)), Con{Mg.Ent{o, m, a, b, c3}, w}) == True{} : Bool}; md), b0, ob, dn, fd, fn, ln, de}

# the state with the row at n, and the number t of it in the finder
def row_ok(
  -c: St.Ctx, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32, +v: St.World,
  ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}>, +nz: {U32.is_zero(left) == False{} : Bool}, +h: U32, +first: U32, +nf: St.Num<St.Ctx.checks(c), w, first>,
  +m: U32, +a: U32, +b: U32, +c3: U32, +op: {St.Parts.ok(St.Ctx.checks(c), m, a, b, c3) == True{} : Bool}, +t: U32, nt: St.Num<St.Ctx.checks(c), Con{Mg.Ent{U32.or(n, new), m, a, b, c3}, w}, t>,
  nx: Next<St.Ctx.checks(c), U32.to_nat(St.World.mark(v)), w, n, new, left, St.Ctx.d(c), m, a, b, c3>
) -> St.Ok<c, Con{Mg.Ent{U32.or(n, new), m, a, b, c3}, w}, St.M{P.With(S.Row, rows, n, S.Row{m, a, b, c3, first}), P.With(S.Head, heads, h, S.Head{g, t}), mask, weak, U32.inc(n), g, new, U32.sub(left, 1), v}>:
  match ok nx:
    case St.Ok{no, +x0, +d, St.Room{+hd, +eh}, +fr, +rk, _, _, hs, ws, nw, gb, mk, +ml, wk} Next{+ei, +ea, +nz2, +ep, +nn, +hb, +hc, +hp, +wb, +wc, +en2, +ro2, +md, +nb}:
      +M0 = U32.to_nat(St.World.mark(v))
      +o = U32.or(n, new)
      +e1 = {Mg.Ent{o, m, a, b, c3} : Mg.Ent}
      +w2 = {Con{Mg.Ent{o, m, a, b, c3}, w} : Mg.Rows}
      +y = {S.Row{m, a, b, c3, first} : S.Row}
      +pl = St.PlaceN(M0, Mg.Ref.is_new(o), w)
      +hf = Kp.pow_fits(d, hd)
      +x = {Mg.Ext.more{e1, w, Mg.Ext.same{{==}}, {==}} : Mg.Ext<w, Con{Mg.Ent{U32.or(n, new), m, a, b, c3}, w}>}
      +fr2 = P.with_full(S.Row, d, rows, n, y, fr)
      +dd = dead_nz(left, U32.is_zero(U32.sub(left, 1)), nz)
      +m1 = {St.M{rows, heads, mask, weak, n, g, new, left, v} : St.M}
      +m2 = {St.M{P.With(S.Row, rows, n, S.Row{m, a, b, c3, first}), P.With(S.Head, heads, h, S.Head{g, t}), mask, weak, U32.inc(n), g, new, U32.sub(left, 1), v} : St.M}
      St.Ok{
        no, Mg.Ext.more{e1, w, x0, {==}}, d, St.Room{hd, eh}, fr2,
        St.Rows.Held{w2, {==}, St.Row.Ok{o, m, a, b, c3, first, {==}, ei, ea, nz2,
          (%ep : {P.At(S.Row, P.With(S.Row, rows, n, y), _) == y : S.Row}; P.with_same(S.Row, rows, n, y)),
          op, {\{Knows: +x3 => +e => By.bool(x3, x2 => @nn2: {Mg.Ref.is_new(o) == x2 : Bool} -> @op2: {St.Parts.ok(x2, m, a, b, c3) == True{} : Bool} -> @nf2: St.Num<x2, w, first> -> {St.Stays(o, a, b, c3, first) == True{} : Bool}, nn2 => op2 => nf2 => (%Equal.sym(Bool, Mg.Ref.is_new(o), True{}, nn2) : {Bool.or(_, Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, U32.or(c3, first)))))) == True{} : Bool}; {==}), nn2 => op2 => nf2 => (%Equal.sym(Bool, Mg.Ref.is_new(o), False{}, nn2) : {Bool.or(_, Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, U32.or(c3, first)))))) == True{} : Bool}; %Equal.sym(Bool, Mg.Ref.is_new(U32.or(a, U32.or(b, U32.or(c3, first)))), False{}, old4(a, b, c3, first, Rs.not_true(Mg.Ref.is_new(U32.or(a, U32.or(b, c3))), and_l(Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, c3)))), Bool.or(Bool.not(U32.is_eq(U32.shrn(m, 27n), 24)), S.Ref.is_closed(b)), op2)), num_old(w, first, nf2))) : {Bool.or(False{}, Bool.not(_)) == True{} : Bool}; {==}))((%Equal.sym(Bool, x3, St.Ctx.checks(c), e) : {Mg.Ref.is_new(o) == _ : Bool}; nn))((%Equal.sym(Bool, x3, St.Ctx.checks(c), e) : {St.Parts.ok(_, m, a, b, c3) == True{} : Bool}; op))((%Equal.sym(Bool, x3, St.Ctx.checks(c), e) : St.Num<_, w, first>; nf)); \{}} : @kn2: Knows<St.Ctx.checks(c)> -> {St.Stays(o, a, b, c3, first) == True{} : Bool}}(knows_b(c, w, m1, ml)), Kp.num_up(St.Ctx.checks(c), w, w2, x, first, nf),
          Kp.rows_up(St.Ctx.checks(c), M0, w, w, w2, x, P.With(S.Row, rows, n, y),
            (%Equal.sym(U32, n, U.U(pl), ep) : St.Rows.Ok(St.Ctx.checks(c), M0, w, w, P.With(S.Row, rows, _, y));
             R.write_ok(St.Ctx.checks(c), M0, w, w, rows, d, fr, hf,
               (%Equal.sym(Nat, d, St.Ctx.d(c), eh) : {Nat.is_lt(St.Nb(w), P.Pow(_)) == True{} : Bool}; hb),
               (%Equal.sym(Nat, d, St.Ctx.d(c), eh) : {Nat.is_le(Nat.add(St.Nc(w), M0), P.Pow(_)) == True{} : Bool}; hc), pl,
               (%Equal.sym(Nat, d, St.Ctx.d(c), eh) : {Nat.is_lt(pl, P.Pow(_)) == True{} : Bool}; hp), y,
               St.rows_ok(St.Ctx.checks(c), M0, w, rows, rk), R.Write.new{wb, wc})))}},
        en2, (%Equal.sym(Nat, d, St.Ctx.d(c), eh) : {Nat.is_le(Nat.add(St.Next(St.Ctx.checks(c), M0, w2), U32.to_nat(U32.sub(left, 1))), P.Pow(_)) == True{} : Bool}; ro2),
        P.with_all(S.Head, z => St.HeadOk<St.Ctx.checks(c), w2, g, z>, heads, h, S.Head{g, t}, Kp.heads_up(St.Ctx.checks(c), w, w2, x, g, g, Kp.Stamp.same{{==}}, heads, hs), St.HeadOk.now{t, {==}, nt}),
        Kp.weaks_up(St.Ctx.N(c), St.Ctx.ds(c), w, w2, x, g, g, Kp.Stamp.same{{==}}, m1, m2, dd, weak, ws), nw, Gr.small_same(m1, m2, {==}, {==}, gb), mk,
        based_row(c, w, rows, heads, mask, weak, n, g, new, left, v, o, m, a, b, c3, P.With(S.Row, rows, n, y), P.With(S.Head, heads, h, S.Head{g, t}), U32.inc(n), U32.sub(left, 1),
          (%eh : P.Full(S.Row, _, P.With(S.Row, rows, n, y)); fr2), md, nb, ml),
        Kp.world_up(St.Ctx.checks(c), St.Ctx.N(c), St.Ctx.ds(c), w, w2, x, m1, m2, Kp.Stamp.same{{==}}, dd, v, wk)}
