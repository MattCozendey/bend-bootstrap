import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Theory/proofs/meta_fits.bend as MF
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/shared/wasm/index.bend as Ix
import ../../../Compiler/shared/wasm/host.bend as Ho
import ../store.bend as S
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store_bits.bend as B
import ./store_keep.bend as Kp
import ./store_rows.bend as R
import ./store_chain.bend as Ch
import ./rows_bits.bend as Rb
import ./rows_base.bend as Rs

import ./store_fill.bend as Fi

import ./store_grow.bend as Gr

# A term is made
# ==============

# Small facts
# -----------

type Most<-a: Nat, -b: Nat> is Data:
  Most{n: Nat, e: {n == a : Nat}, h: {Nat.is_le(n, b) == True{} : Bool}}

def most_more(-a: Nat, +b: Nat, m: Most<a, b>) -> Most<a, 1n+b>:
  match m:
    case Most{+n, e, h}:
      Most{n, e, K.le.succ(n, b, h)}

def most_is(-a: Nat, -b: Nat, m: Most<a, b>) -> {Nat.is_le(a, b) == True{} : Bool}:
  match m:
    case Most{n, e, h}:
      %e : {Nat.is_le(_, b) == True{} : Bool}
      h

def ext_most(-a: Mg.Rows, -b: Mg.Rows, x: Mg.Ext<a, b>, +b2: Mg.Rows, e: {b2 == b : Mg.Rows}) -> Most<Kp.Len(a), Kp.Len(b2)>:
  match x:
    case Mg.Ext.same{eq}:
      Most{Kp.Len(b2), Equal.cong(Mg.Rows, Nat, z => Kp.Len(z), b2, a, Equal.trans(Mg.Rows, b2, b, a, e, eq)), K.le.refl(Kp.Len(b2))}
    case Mg.Ext.more{h, +t, p, eq}:
      %Equal.sym(Mg.Rows, b2, Con{h, t}, Equal.trans(Mg.Rows, b2, b, Con{h, t}, e, eq)) : Most<Kp.Len(a), Kp.Len(_)>
      most_more(Kp.Len(a), Kp.Len(t), ext_most(a, t, p, t, {==}))

def ext_len(-a: Mg.Rows, +b: Mg.Rows, x: Mg.Ext<a, b>) -> {Nat.is_le(Kp.Len(a), Kp.Len(b)) == True{} : Bool}:
  most_is(Kp.Len(a), Kp.Len(b), ext_most(a, b, x, b, {==}))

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

def ro_next(+a: Nat, +l: U32, +z: Nat, nz: {U32.is_zero(l) == False{} : Bool}, h: {Nat.is_le(Nat.add(1n+a, U32.to_nat(l)), z) == True{} : Bool}) -> {Nat.is_le(Nat.add(2n+a, U32.to_nat(U32.sub(l, 1))), z) == True{} : Bool}:
  +x = U32.to_nat(U32.sub(l, 1))
  %K.add.succ(1n+a, x) : {Nat.is_le(_, z) == True{} : Bool}
  %Gr.pred(l, nz) : {Nat.is_le(Nat.add(1n+a, _), z) == True{} : Bool}
  h

# whether a def is checked
type Knows<-b: Bool> is Data:
  Knows{x: Bool, e: {x == b : Bool}}

def knows(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>) -> Knows<St.Ctx.checks(c)>:
  match ok:
    case St.Ok{no, x0, d, hd, fr, rk, en, ro, hs, ws, nw, gb, mk, St.Based.read{e, _, _, _, _, _, _, _, _, _}, wk}:
      Knows{False{}, Equal.sym(Bool, St.Ctx.checks(c), False{}, e)}
    case St.Ok{no, x0, d, hd, fr, rk, en, ro, hs, ws, nw, gb, mk, St.Based.check{e, _, _, _, _, _, _, _, _, _, _}, wk}:
      Knows{True{}, Equal.sym(Bool, St.Ctx.checks(c), True{}, e)}

# A new row
# ---------

# while a def is checked its rows come after those that stay; else there is none, and no first one
def Mode(k: Bool, +M: Nat, +w: Mg.Rows) -> Bool:
  Bool.pick(Bool, k, Nat.is_le(1n+St.Nb(w), M), Bool.and(Nat.is_eq(M, 0n), Nat.is_eq(St.Nc(w), 0n)))

def mode_of(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ml: St.Based<c, w, m>) -> {Mode(St.Ctx.checks(c), St.Mark(m), w) == True{} : Bool}:
  match ml:
    case St.Based.read{+e, _, _, _, _, _, _, mz, nc, ze}:
      %Equal.sym(Bool, St.Ctx.checks(c), False{}, e) : {Mode(_, St.Mark(m), w) == True{} : Bool}
      %Equal.sym(Nat, St.Mark(m), 0n, mz) : {Bool.and(Nat.is_eq(_, 0n), Nat.is_eq(St.Nc(w), 0n)) == True{} : Bool}
      %Equal.sym(Nat, St.Nc(w), 0n, nc) : {Bool.and(Nat.is_eq(0n, 0n), Nat.is_eq(_, 0n)) == True{} : Bool}
      {==}
    case St.Based.check{+e, _, _, tm, _, _, _, _, _, _, _}:
      %Equal.sym(Bool, St.Ctx.checks(c), True{}, e) : {Mode(_, St.Mark(m), w) == True{} : Bool}
      tm

def mode_ok(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>) -> {Mode(St.Ctx.checks(c), St.Mark(m), w) == True{} : Bool}:
  match ok:
    case St.Ok{no, x0, d, hd, fr, rk, en, ro, hs, ws, nw, gb, mk, ml, wk}:
      mode_of(c, w, m, ml)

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

def nz_nat(+q: Nat, fq: {N.fits(32n, q) == True{} : Bool}, h: {Nat.is_lt(0n, q) == True{} : Bool}) -> {U32.is_zero(U.U(q)) == False{} : Bool}:
  match q:
    case 0n:
      K.ff({U32.is_zero(U.U(0n)) == False{} : Bool}, h)
    case 1n+p:
      Ix.succ.zero(p, fq)

# the room for a row more
def room_one(+q: Nat, +left: U32, +z: Nat, nz: {U32.is_zero(left) == False{} : Bool}, h: {Nat.is_le(Nat.add(q, U32.to_nat(left)), z) == True{} : Bool}) -> {Nat.is_le(Nat.add(1n+q, U32.to_nat(U32.sub(left, 1))), z) == True{} : Bool}:
  %K.add.succ(q, U32.to_nat(U32.sub(left, 1))) : {Nat.is_le(_, z) == True{} : Bool}
  %Gr.pred(left, nz) : {Nat.is_le(Nat.add(q, _), z) == True{} : Bool}
  h

def room_lt(+q: Nat, +left: U32, +z: Nat, nz: {U32.is_zero(left) == False{} : Bool}, h: {Nat.is_le(Nat.add(q, U32.to_nat(left)), z) == True{} : Bool}) -> {Nat.is_lt(q, z) == True{} : Bool}:
  Gr.len_lt(q, U32.to_nat(U32.sub(left, 1)), z, room_one(q, left, z, nz, h))

def next_check(
  +M: Nat, +w: Mg.Rows, +left: U32, +d: Nat, +hd: {Nat.is_le(d, 24n) == True{} : Bool}, -m: U32, -a: U32, -b: U32, -c: U32,
  +ro: {Nat.is_le(Nat.add(Nat.add(St.Nc(w), M), U32.to_nat(left)), P.Pow(d)) == True{} : Bool}, +nz: {U32.is_zero(left) == False{} : Bool}, +md: {Nat.is_le(1n+St.Nb(w), M) == True{} : Bool}
) -> Next<True{}, M, w, U.U(Nat.add(St.Nc(w), M)), 2147483648, left, d, m, a, b, c>:
  +q = Nat.add(St.Nc(w), M)
  +hq = room_lt(q, left, P.Pow(d), nz, ro)
  +sh = B.shape24(U.U(q), Kp.place_fits(d, hd, q, hq), B.bits(U.U(q)))
  +o = U32.or(U.U(q), 2147483648)
  +nn = Rb.new_c(U.U(q), sh)
  +mq = R.le_add(St.Nc(w), M)
  +bq = R.lt_le_lt(St.Nb(w), M, q, K.le.lt(St.Nb(w), M, md), mq)
  Next{
    (%Equal.sym(Bool, Mg.Ref.is_new(o), True{}, nn) : {o == St.Place(M, _, w) : U32}; {==}),
    (%Equal.sym(Bool, Mg.Ref.is_new(o), True{}, nn) : {S.Ref.at(o) == U.U(St.PlaceN(M, _, w)) : U32}; Rb.at_c(U.U(q), sh)),
    (%Equal.sym(U32, S.Ref.at(o), U.U(q), Rb.at_c(U.U(q), sh)) : {U32.is_zero(_) == False{} : Bool}; nz_nat(q, P.fits_below(q, P.Pow(d), hq, Kp.pow_fits(d, hd)), R.lt_le_lt(0n, M, q, K.le.lt(0n, M, K.le.trans(1n, 1n+St.Nb(w), M, K.le.both(0n, St.Nb(w), K.le.of_zero(St.Nb(w))), md)), mq))),
    (%Equal.sym(Bool, Mg.Ref.is_new(o), True{}, nn) : {U.U(q) == U.U(St.PlaceN(M, _, w)) : U32}; {==}),
    nn,
    R.lt_le_lt(St.Nb(w), q, P.Pow(d), bq, K.lt.weak(q, P.Pow(d), hq)), K.lt.weak(q, P.Pow(d), hq),
    (%Equal.sym(Bool, Mg.Ref.is_new(o), True{}, nn) : {Nat.is_lt(St.PlaceN(M, _, w), P.Pow(d)) == True{} : Bool}; hq),
    (%Equal.sym(Bool, Mg.Ref.is_new(o), True{}, nn) : {Nat.is_lt(St.Nb(w), St.PlaceN(M, _, w)) == True{} : Bool}; bq),
    (%Equal.sym(Bool, Mg.Ref.is_new(o), True{}, nn) : {Bool.or(Nat.is_lt(St.PlaceN(M, _, w), M), Nat.is_le(q, St.PlaceN(M, _, w))) == True{} : Bool};
     %Equal.sym(Bool, Nat.is_le(q, q), True{}, K.le.refl(q)) : {Bool.or(Nat.is_lt(q, M), _) == True{} : Bool}; or_true(Nat.is_lt(q, M))),
    (%Equal.sym(Bool, Mg.Ref.is_new(o), True{}, nn) : {U32.inc(U.U(q)) == U.U(Nat.add(Bool.pick(Nat, _, 1n+St.Nc(w), St.Nc(w)), M)) : U32}; {==}),
    (%Equal.sym(Bool, Mg.Ref.is_new(o), True{}, nn) : {Nat.is_le(Nat.add(Nat.add(Bool.pick(Nat, _, 1n+St.Nc(w), St.Nc(w)), M), U32.to_nat(U32.sub(left, 1))), P.Pow(d)) == True{} : Bool}; room_one(q, left, P.Pow(d), nz, ro)),
    (%Equal.sym(Bool, Mg.Ref.is_new(o), True{}, nn) : {Nat.is_le(1n+Bool.pick(Nat, _, St.Nb(w), 1n+St.Nb(w)), M) == True{} : Bool}; md),
    (%Equal.sym(Bool, Mg.Ref.is_new(o), True{}, nn) : {Bool.pick(Nat, _, St.Nb(w), 1n+St.Nb(w)) == St.Nb(w) : Nat}; {==})}

def eq_zero(+x: Nat, h: {Nat.is_eq(x, 0n) == True{} : Bool}) -> {x == 0n : Nat}:
  K.eq.nat(x, 0n, h)

def next_read(
  +M: Nat, +w: Mg.Rows, +left: U32, +d: Nat, +hd: {Nat.is_le(d, 24n) == True{} : Bool}, -m: U32, -a: U32, -b: U32, -c: U32,
  +ro: {Nat.is_le(Nat.add(1n+St.Nb(w), U32.to_nat(left)), P.Pow(d)) == True{} : Bool}, +nz: {U32.is_zero(left) == False{} : Bool}, +md: {Bool.and(Nat.is_eq(M, 0n), Nat.is_eq(St.Nc(w), 0n)) == True{} : Bool}
) -> Next<False{}, M, w, U.U(1n+St.Nb(w)), 0, left, d, m, a, b, c>:
  +q : Nat = 1n+St.Nb(w)
  +hq = room_lt(q, left, P.Pow(d), nz, ro)
  +sh = B.shape24(U.U(q), Kp.place_fits(d, hd, q, hq), B.bits(U.U(q)))
  +o = U32.or(U.U(q), 0)
  +ez = Rb.or_zero(U.U(q))
  +nn = Equal.trans(Bool, Mg.Ref.is_new(o), Mg.Ref.is_new(U.U(q)), False{}, Equal.cong(U32, Bool, Mg.Ref.is_new, o, U.U(q), ez), Rb.new_b(U.U(q), sh))
  +em = eq_zero(M, and_l(Nat.is_eq(M, 0n), Nat.is_eq(St.Nc(w), 0n), md))
  +ec = eq_zero(St.Nc(w), and_r(Nat.is_eq(M, 0n), Nat.is_eq(St.Nc(w), 0n), md))
  Next{
    (%Equal.sym(Bool, Mg.Ref.is_new(o), False{}, nn) : {o == St.Place(M, _, w) : U32}; ez),
    (%Equal.sym(Bool, Mg.Ref.is_new(o), False{}, nn) : {S.Ref.at(o) == U.U(St.PlaceN(M, _, w)) : U32}; %Equal.sym(U32, o, U.U(q), ez) : {S.Ref.at(_) == U.U(q) : U32}; Rb.at_b(U.U(q), sh)),
    (%Equal.sym(U32, o, U.U(q), ez) : {U32.is_zero(S.Ref.at(_)) == False{} : Bool}; %Equal.sym(U32, S.Ref.at(U.U(q)), U.U(q), Rb.at_b(U.U(q), sh)) : {U32.is_zero(_) == False{} : Bool}; Ix.succ.zero(St.Nb(w), P.fits_below(q, P.Pow(d), hq, Kp.pow_fits(d, hd)))),
    (%Equal.sym(Bool, Mg.Ref.is_new(o), False{}, nn) : {U.U(q) == U.U(St.PlaceN(M, _, w)) : U32}; {==}),
    nn,
    K.lt.pred(St.Nb(w), P.Pow(d), hq),
    (%Equal.sym(Nat, M, 0n, em) : {Nat.is_le(Nat.add(St.Nc(w), _), P.Pow(d)) == True{} : Bool}; %Equal.sym(Nat, St.Nc(w), 0n, ec) : {Nat.is_le(Nat.add(_, 0n), P.Pow(d)) == True{} : Bool}; K.le.of_zero(P.Pow(d))),
    (%Equal.sym(Bool, Mg.Ref.is_new(o), False{}, nn) : {Nat.is_lt(St.PlaceN(M, _, w), P.Pow(d)) == True{} : Bool}; hq),
    (%Equal.sym(Bool, Mg.Ref.is_new(o), False{}, nn) : {Nat.is_lt(St.Nb(w), St.PlaceN(M, _, w)) == True{} : Bool}; R.lt_self(St.Nb(w))),
    (%Equal.sym(Bool, Mg.Ref.is_new(o), False{}, nn) : {Bool.or(Nat.is_lt(St.PlaceN(M, _, w), M), Nat.is_le(Nat.add(St.Nc(w), M), St.PlaceN(M, _, w))) == True{} : Bool};
     %Equal.sym(Nat, M, 0n, em) : {Bool.or(Nat.is_lt(q, _), Nat.is_le(Nat.add(St.Nc(w), _), q)) == True{} : Bool}; %Equal.sym(Nat, St.Nc(w), 0n, ec) : {Bool.or(Nat.is_lt(q, 0n), Nat.is_le(Nat.add(_, 0n), q)) == True{} : Bool}; {==}),
    (%Equal.sym(Bool, Mg.Ref.is_new(o), False{}, nn) : {U32.inc(U.U(q)) == U.U(1n+Bool.pick(Nat, _, St.Nb(w), 1n+St.Nb(w))) : U32}; {==}),
    (%Equal.sym(Bool, Mg.Ref.is_new(o), False{}, nn) : {Nat.is_le(Nat.add(1n+Bool.pick(Nat, _, St.Nb(w), 1n+St.Nb(w)), U32.to_nat(U32.sub(left, 1))), P.Pow(d)) == True{} : Bool}; room_one(q, left, P.Pow(d), nz, ro)),
    (%Equal.sym(Bool, Mg.Ref.is_new(o), False{}, nn) : {Bool.and(Nat.is_eq(M, 0n), Nat.is_eq(Bool.pick(Nat, _, 1n+St.Nc(w), St.Nc(w)), 0n)) == True{} : Bool}; md),
    (%Equal.sym(Bool, Mg.Ref.is_new(o), False{}, nn) : {Bool.pick(Nat, _, St.Nb(w), 1n+St.Nb(w)) == 1n+St.Nb(w) : Nat}; {==})}

# the next row, as each mode of the store has it
def next_of(
  k: Bool, +M: Nat, +w: Mg.Rows, -n: U32, -new: U32, +left: U32, +d: Nat, +hd: {Nat.is_le(d, 24n) == True{} : Bool}, -m: U32, -a: U32, -b: U32, -c: U32,
  en: {n == U.U(St.Next(k, M, w)) : U32}, nw: {new == B.New(k) : U32}, ro: {Nat.is_le(Nat.add(St.Next(k, M, w), U32.to_nat(left)), P.Pow(d)) == True{} : Bool},
  nz: {U32.is_zero(left) == False{} : Bool}, md: {Mode(k, M, w) == True{} : Bool}
) -> Next<k, M, w, n, new, left, d, m, a, b, c>:
  match k:
    case True{}:
      %Equal.sym(U32, n, U.U(Nat.add(St.Nc(w), M)), en) : Next<True{}, M, w, _, new, left, d, m, a, b, c>
      %Equal.sym(U32, new, 2147483648, nw) : Next<True{}, M, w, U.U(Nat.add(St.Nc(w), M)), _, left, d, m, a, b, c>
      next_check(M, w, left, d, hd, m, a, b, c, ro, nz, md)
    case False{}:
      %Equal.sym(U32, n, U.U(1n+St.Nb(w)), en) : Next<False{}, M, w, _, new, left, d, m, a, b, c>
      %Equal.sym(U32, new, 0, nw) : Next<False{}, M, w, U.U(1n+St.Nb(w)), _, left, d, m, a, b, c>
      next_read(M, w, left, d, hd, m, a, b, c, ro, nz, md)

def knows_b(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ml: St.Based<c, w, m>) -> Knows<St.Ctx.checks(c)>:
  match ml:
    case St.Based.read{e, _, _, _, _, _, _, _, _, _}:
      Knows{False{}, Equal.sym(Bool, St.Ctx.checks(c), False{}, e)}
    case St.Based.check{e, _, _, _, _, _, _, _, _, _, _}:
      Knows{True{}, Equal.sym(Bool, St.Ctx.checks(c), True{}, e)}

def next_kn(
  -c: St.Ctx, +w: Mg.Rows, -rows: Ar.Tree<S.Row>, -heads: Ar.Tree<S.Head>, -mask: U32, -weak: Ar.Tree<S.Weak>, -n: U32, -g: U32, -new: U32, +left: U32, +v: St.World, kn: Knows<St.Ctx.checks(c)>, +d: Nat, +hd: {Nat.is_le(d, 24n) == True{} : Bool},
  en: {n == U.U(St.Next(St.Ctx.checks(c), U32.to_nat(St.World.mark(v)), w)) : U32}, nw: {new == Bool.pick(U32, St.Ctx.checks(c), 2147483648, 0) : U32},
  ro: {Nat.is_le(Nat.add(St.Next(St.Ctx.checks(c), U32.to_nat(St.World.mark(v)), w), U32.to_nat(left)), P.Pow(d)) == True{} : Bool}, nz: {U32.is_zero(left) == False{} : Bool},
  md: {Mode(St.Ctx.checks(c), U32.to_nat(St.World.mark(v)), w) == True{} : Bool}, -m: U32, -a: U32, -b: U32, -c3: U32
) -> Next<St.Ctx.checks(c), U32.to_nat(St.World.mark(v)), w, n, new, left, d, m, a, b, c3>:
  match kn:
    case Knows{+x, +e}:
      %e : Next<_, U32.to_nat(St.World.mark(v)), w, n, new, left, d, m, a, b, c3>
      next_of(x, U32.to_nat(St.World.mark(v)), w, n, new, left, d, hd, m, a, b, c3,
        (%Equal.sym(Bool, x, St.Ctx.checks(c), e) : {n == U.U(St.Next(_, U32.to_nat(St.World.mark(v)), w)) : U32}; en),
        (%Equal.sym(Bool, x, St.Ctx.checks(c), e) : {new == Bool.pick(U32, _, 2147483648, 0) : U32}; nw),
        (%Equal.sym(Bool, x, St.Ctx.checks(c), e) : {Nat.is_le(Nat.add(St.Next(_, U32.to_nat(St.World.mark(v)), w), U32.to_nat(left)), P.Pow(d)) == True{} : Bool}; ro), nz,
        (%Equal.sym(Bool, x, St.Ctx.checks(c), e) : {Mode(_, U32.to_nat(St.World.mark(v)), w) == True{} : Bool}; md))

def next_ok(
  -c: St.Ctx, -w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32, +v: St.World,
  ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}>, nz: {U32.is_zero(left) == False{} : Bool}, -m: U32, -a: U32, -b: U32, -c3: U32
) -> Next<St.Ctx.checks(c), U32.to_nat(St.World.mark(v)), w, n, new, left, St.Ctx.d(c), m, a, b, c3>:
  match ok:
    case St.Ok{no, x0, +d, St.Room{+hd, +eh}, fr, St.Rows.Held{+u, +eu, rk}, en, ro, hs, ws, nw, gb, mk, +ml, wk}:
      %eu : Next<St.Ctx.checks(c), U32.to_nat(St.World.mark(v)), _, n, new, left, St.Ctx.d(c), m, a, b, c3>
      %eh : Next<St.Ctx.checks(c), U32.to_nat(St.World.mark(v)), u, n, new, left, _, m, a, b, c3>
      next_kn(c, u, rows, heads, mask, weak, n, g, new, left, v, knows_b(c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, ml), d, hd,
        (%Equal.sym(Mg.Rows, u, w, eu) : {n == U.U(St.Next(St.Ctx.checks(c), U32.to_nat(St.World.mark(v)), _)) : U32}; en), nw,
        (%Equal.sym(Mg.Rows, u, w, eu) : {Nat.is_le(Nat.add(St.Next(St.Ctx.checks(c), U32.to_nat(St.World.mark(v)), _), U32.to_nat(left)), P.Pow(d)) == True{} : Bool}; ro), nz,
        (%Equal.sym(Mg.Rows, u, w, eu) : {Mode(St.Ctx.checks(c), U32.to_nat(St.World.mark(v)), _) == True{} : Bool}; mode_of(c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, ml)), m, a, b, c3)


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
    case St.Num.some{m, a, b, c, nz, in, km, lm, nw, ol}:
      Rs.not_true(Mg.Ref.is_new(f), ol)

def stays_x(x: Bool, -w: Mg.Rows, +o: U32, +m: U32, +a: U32, +b: U32, +c: U32, +f: U32, nn: {Mg.Ref.is_new(o) == x : Bool}, op: {St.Parts.ok(x, m, a, b, c) == True{} : Bool}, nf: St.Num<x, w, f>) -> {St.Stays(o, a, b, c, f) == True{} : Bool}:
  match x:
    case True{}:
      %Equal.sym(Bool, Mg.Ref.is_new(o), True{}, nn) : {Bool.or(_, Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, U32.or(c, f)))))) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Bool, Mg.Ref.is_new(o), False{}, nn) : {Bool.or(_, Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, U32.or(c, f)))))) == True{} : Bool}
      %Equal.sym(Bool, Mg.Ref.is_new(U32.or(a, U32.or(b, U32.or(c, f)))), False{}, old4(a, b, c, f, Rs.not_true(Mg.Ref.is_new(U32.or(a, U32.or(b, c))), and_l(Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, c)))), Bool.or(Bool.not(U32.is_eq(U32.shrn(m, 27n), 24)), S.Ref.is_closed(b)), op)), num_old(w, f, nf))) : {Bool.or(False{}, Bool.not(_)) == True{} : Bool}
      {==}

# the row that is made stays when its number has no bit 31
def stays_of(-k: Bool, kn: Knows<k>, -w: Mg.Rows, +o: U32, +m: U32, +a: U32, +b: U32, +c: U32, +f: U32, nn: {Mg.Ref.is_new(o) == k : Bool}, op: {St.Parts.ok(k, m, a, b, c) == True{} : Bool}, nf: St.Num<k, w, f>) -> {St.Stays(o, a, b, c, f) == True{} : Bool}:
  match kn:
    case Knows{+x, +e}:
      stays_x(x, w, o, m, a, b, c, f, (%Equal.sym(Bool, x, k, e) : {Mg.Ref.is_new(o) == _ : Bool}; nn), (%Equal.sym(Bool, x, k, e) : {St.Parts.ok(_, m, a, b, c) == True{} : Bool}; op), (%Equal.sym(Bool, x, k, e) : St.Num<_, w, f>; nf))

def based_row(
  -c: St.Ctx, +w: Mg.Rows, -rows: Ar.Tree<S.Row>, -heads: Ar.Tree<S.Head>, -mask: U32, -weak: Ar.Tree<S.Weak>, -n: U32, -g: U32, -new: U32, -left: U32, +v: St.World,
  +o: U32, +m: U32, +a: U32, +b: U32, +c3: U32, -rows2: Ar.Tree<S.Row>, -heads2: Ar.Tree<S.Head>, -n2: U32, -left2: U32, fr2: P.Full(S.Row, St.Ctx.d(c), rows2),
  md: {Mode(St.Ctx.checks(c), U32.to_nat(St.World.mark(v)), Con{Mg.Ent{o, m, a, b, c3}, w}) == True{} : Bool},
  nb: {St.Nb(Con{Mg.Ent{o, m, a, b, c3}, w}) == Bool.pick(Nat, St.Ctx.checks(c), St.Nb(w), 1n+St.Nb(w)) : Nat},
  p: St.Based<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}>
) -> St.Based<c, Con{Mg.Ent{o, m, a, b, c3}, w}, St.M{rows2, heads2, mask, weak, n2, g, new, left2, v}>:
  match p:
    case St.Based.read{+e, fr, eg, zw, zs, zb, uc, mz, nc, ze}:
      +md2 : {Bool.and(Nat.is_eq(U32.to_nat(St.World.mark(v)), 0n), Nat.is_eq(St.Nc(Con{Mg.Ent{o, m, a, b, c3}, w}), 0n)) == True{} : Bool} = (%e : {Mode(_, U32.to_nat(St.World.mark(v)), Con{Mg.Ent{o, m, a, b, c3}, w}) == True{} : Bool}; md)
      St.Based.read{e, fr2, eg, zw, zs, zb, uc, mz, eq_zero(St.Nc(Con{Mg.Ent{o, m, a, b, c3}, w}), and_r(Nat.is_eq(U32.to_nat(St.World.mark(v)), 0n), Nat.is_eq(St.Nc(Con{Mg.Ent{o, m, a, b, c3}, w}), 0n), md2)), ze}
    case St.Based.check{+e, fr, et, tm, b0, ob, dn, fd, fn, ln, de}:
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
    case St.Ok{no, +x0, +d, St.Room{+hd, +eh}, +fr, +rk, en, ro, hs, ws, nw, gb, mk, +ml, wk} Next{+ei, +ea, +nz2, +ep, +nn, +hb, +hc, +hp, +wb, +wc, +en2, +ro2, +md, +nb}:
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
          op, stays_of(St.Ctx.checks(c), knows_b(c, w, m1, ml), w, o, m, a, b, c3, first, nn, op, nf), Kp.num_up(St.Ctx.checks(c), w, w2, x, first, nf),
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
