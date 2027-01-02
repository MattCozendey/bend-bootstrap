import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Theory/proofs/meta_fits.bend as MF
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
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
import ../../../Shared/proofs/u32.bend as U321
import ../../../Shared/proofs/split.bend as By

# The finder is filled again
# ==========================

# A number of a row
# -----------------

# a number at a place is not 0

def min_shape(+l: U32) -> B.Shape2<U32.min(l, 3)>:
  B.shape2(U32.min(l, 3), B.fits_nat(2n, U32.min(l, 3), {\{U32: +x => By.bool.of(U32.is_lt(U32{x}, 3), b => {Nat.is_lt(U32.to_nat(Bool.pick(U32, b, U32{x}, 3)), 4n) == True{} : Bool}, h => K.lt.succ(U32.to_nat(U32{x}), 3n, Q.lt.nat(U32{x}, 3, h)), h => {==}); \{}} : @+l2: U32 -> {Nat.is_lt(U32.to_nat(U32.min(l2, 3)), 4n) == True{} : Bool}}(l)), B.bits(U32.min(l, 3)))

# the number of a row at the place q is not 0: it has bit 31, or q is not 0
def nz_of(n: Bool, +t: U32, +q: Nat, +fq: {N.fits(32n, q) == True{} : Bool}, en: {Mg.Ref.is_new(t) == n : Bool}, ea: {S.Ref.at(t) == U.U(q) : U32}, pz: {Bool.or(n, Bool.not(Nat.is_eq(q, 0n))) == True{} : Bool}) -> {U32.is_zero(t) == False{} : Bool}:
  match n q:
    case True{} _:
      By.bool.of(U32.is_zero(t), z2 => {z2 == False{} : Bool}, ez => Ar.no({True{} == False{} : Bool}, (%U.zero.eq(t, ez) : {Mg.Ref.is_new(_) == True{} : Bool}; en)), ez => {==})
    case False{} 0n:
      Ar.no({U32.is_zero(t) == n : Bool}, pz)
    case False{} 1n+p:
      By.bool.of(U32.is_zero(t), b => {b == False{} : Bool}, z => Ar.no({True{} == False{} : Bool}, Equal.trans(Bool, False{}, U32.is_zero(U.U(1n+p)), True{}, Equal.sym(Bool, U32.is_zero(U.U(1n+p)), False{}, U321.succ.zero(p, fq)), (%ea : {U32.is_zero(_) == True{} : Bool}; %Equal.sym(U32, t, 0, U.zero.eq(t, z)) : {U32.is_zero(S.Ref.at(_)) == True{} : Bool}; {==}))), z => {==})

# the number of the row at the place q is not 0
def ref_nz(+d: Nat, +hd: {Nat.is_le(d, 24n) == True{} : Bool}, +kd: U32, +q: Nat, +hq: {Nat.is_lt(q, P.Pow(d)) == True{} : Bool}, +l: U32, +n: Bool, +sk: B.Shape5<kd>, pz: {Bool.or(n, Bool.not(Nat.is_eq(q, 0n))) == True{} : Bool}) -> {U32.is_zero(S.Ref.of(kd, U.U(q), l, B.New(n))) == False{} : Bool}:
  +si = B.shape24(U.U(q), Kp.place_fits(d, hd, q, hq), B.bits(U.U(q)))
  {\{B.RefIs: _ => ea => _ => en => nz_of(n, S.Ref.of(kd, U.U(q), l, B.New(n)), q, P.fits_below(q, P.Pow(d), hq, Kp.pow_fits(d, hd)), en, ea, pz); \{}} : @r2: B.RefIs<S.Ref.of(kd, U.U(q), l, B.New(n)), kd, U.U(q), U32.min(l, 3), n> -> {U32.is_zero(S.Ref.of(kd, U.U(q), l, B.New(n))) == False{} : Bool}}(B.ref_raw(kd, U.U(q), U32.min(l, 3), n, sk, si, min_shape(l)))

# the number of the row at the place q
def ref_new(
  -k: Bool, -w: Mg.Rows, +d: Nat, +hd: {Nat.is_le(d, 24n) == True{} : Bool}, +kd: U32, +q: Nat, +hq: {Nat.is_lt(q, P.Pow(d)) == True{} : Bool}, +l: U32, +n: Bool, +m: U32, +a: U32, +b: U32, +c: U32,
  +sk: B.Shape5<kd>, pz: {Bool.or(n, Bool.not(Nat.is_eq(q, 0n))) == True{} : Bool}, in: Mg.In<w, Mg.Ent{U32.or(U.U(q), B.New(n)), m, a, b, c}>, hk: {U32.shrn(m, 27n) == kd : U32}, hl: {S.Mask.loose(m) == l : U32},
  nw: {Bool.or(n, Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, c))))) == True{} : Bool}, ol: {Bool.or(k, Bool.not(n)) == True{} : Bool}
) -> Ch.Got<k, w, S.Ref.of(kd, U.U(q), l, B.New(n)), m, a, b, c>:
  +si = B.shape24(U.U(q), Kp.place_fits(d, hd, q, hq), B.bits(U.U(q)))
  {\{B.RefIs: ek => +ea => el => +en => (+t = S.Ref.of(kd, U.U(q), l, B.New(n)); Ch.Got.some{ nz_of(n, t, q, P.fits_below(q, P.Pow(d), hq, Kp.pow_fits(d, hd)), en, ea, pz), (%Equal.sym(U32, Mg.Idx(t), U32.or(U.U(q), B.New(n)), Rb.idx_raw(kd, U.U(q), U32.min(l, 3), n, sk, si, min_shape(l))) : Mg.In<w, Mg.Ent{_, m, a, b, c}>; in), Equal.trans(U32, U32.shrn(m, 27n), kd, S.Ref.kind(t), hk, Equal.sym(U32, S.Ref.kind(t), kd, ek)), (%Equal.sym(U32, S.Mask.loose(m), l, hl) : {S.Ref.loose(t) == U32.min(_, 3) : U32}; el), (%Equal.sym(Bool, Mg.Ref.is_new(t), n, en) : {Bool.or(_, Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, c))))) == True{} : Bool}; nw), (%Equal.sym(Bool, Mg.Ref.is_new(t), n, en) : {Bool.or(k, Bool.not(_)) == True{} : Bool}; ol)}); \{}} : @r2: B.RefIs<S.Ref.of(kd, U.U(q), l, B.New(n)), kd, U.U(q), U32.min(l, 3), n> -> Ch.Got<k, w, S.Ref.of(kd, U.U(q), l, B.New(n)), m, a, b, c>}(B.ref_raw(kd, U.U(q), U32.min(l, 3), n, sk, si, min_shape(l)))

def got_num(-k: Bool, -w: Mg.Rows, -i: U32, +m: U32, +a: U32, +b: U32, +c: U32, g: Ch.Got<k, w, i, m, a, b, c>) -> St.Num<k, w, i>:
  match g:
    case Ch.Got.none{e}:
      St.Num.none{e}
    case Ch.Got.some{nz, in, km, lm, nw, ol}:
      St.Num.some{m, a, b, c, nz, in, km, lm, nw, ol}

# M: the place of the first row of the check
type Filled<-M: Nat, -w: Mg.Rows, -d: Nat, -g: U32, -r: Array<S.Row> & Array<S.Head>> is Data:
  Filled{
    rows: Ar.Tree<S.Row>, heads: Ar.Tree<S.Head>, e: {r == (Ar.arr(S.Row, rows), Ar.arr(S.Head, heads)) : Array<S.Row> & Array<S.Head>},
    fr: P.Full(S.Row, d, rows), rk: St.Rows.Ok(True{}, M, w, w, rows), hs: Ar.All<S.Head, h => St.HeadOk<True{}, w, g, h>, heads>}

def le_lt(+a: Nat, +b: Nat, +c: Nat, h: {Nat.is_le(a, b) == True{} : Bool}, g: {Nat.is_lt(b, c) == True{} : Bool}) -> {Nat.is_lt(a, c) == True{} : Bool}:
  K.le.lt(a, c, K.le.trans(1n+a, 1n+b, c, K.le.both(a, b, h), K.lt.le(b, c, g)))

# the rows of the check: those that stay come before M, and all before 2^d
type Bounds<-M: Nat, -w: Mg.Rows, -d: Nat> is Data:
  Bounds{
    hb: {Nat.is_lt(St.Nb(w), P.Pow(d)) == True{} : Bool}, hc: {Nat.is_le(Nat.add(St.Nc(w), M), P.Pow(d)) == True{} : Bool}, tm: {Nat.is_lt(St.Nb(w), M) == True{} : Bool}}

def fill_ok(
  k: Nat, end: Bool, +M: Nat, +w: Mg.Rows, +d: Nat, +hd: {Nat.is_le(d, 24n) == True{} : Bool}, +bd: Bounds<M, w, d>, +g: U32,
  -r: Array<S.Row> & Array<S.Head>, f: Filled<M, w, d, g, r>, +j: Nat, he: {Bool.or(end, Nat.is_lt(j, St.Nc(w))) == True{} : Bool}
) -> Filled<M, w, d, g, S.Finder.fill(k, end, r, U.U(Nat.add(j, M)), U.U(Nat.add(St.Nc(w), M)), g, 2147483648)>:
  match k end f:
    case 0n _ f:
      f
    case 1n+k True{} f:
      f
    case 1n++k False{} Filled{+rows, +heads, e, +fr, +rk, +hs}:
      %Equal.sym(Array<S.Row> & Array<S.Head>, r, (Ar.arr(S.Row, rows), Ar.arr(S.Head, heads)), e) : Filled<M, w, d, g, S.Finder.fill(1n+k, end, _, U.U(Nat.add(j, M)), U.U(Nat.add(St.Nc(w), M)), g, 2147483648)>
      +hj = he
      fill_ok(k, U32.is_eq(U.U(Nat.add(1n+j, M)), U.U(Nat.add(St.Nc(w), M))), M, w, d, hd, bd, g,
        S.Finder.put_row(Array.get(S.Row, Ar.arr(S.Row, rows), U.U(Nat.add(j, M))), Ar.arr(S.Head, heads), U.U(Nat.add(j, M)), g, 2147483648),
        {\{R.Entry: +m => +a => +b => +c => +n0 => in => +eo => _ => _ => (%Equal.sym(Array<S.Row> & S.Row, Array.get(S.Row, Ar.arr(S.Row, rows), U.U(Nat.add(j, M))), (Ar.arr(S.Row, rows), P.At(S.Row, rows, U.U(Nat.add(j, M)))), P.get_is(S.Row, rows, U.U(Nat.add(j, M)))) : Filled<M, w, d, g, S.Finder.put_row(_, Ar.arr(S.Head, heads), U.U(Nat.add(j, M)), g, 2147483648)>; {\{Bounds: +hb => +hc => +tm => (+p = Nat.add(j, M); %Equal.sym(S.Row, P.At(S.Row, rows, U.U(p)), S.Row{m, a, b, c, n0}, eo) : Filled<M, w, d, g, S.Finder.put_row((Ar.arr(S.Row, rows), _), Ar.arr(S.Head, heads), U.U(p), g, 2147483648)>; +i = U.U(p); +h2 = U32.and(S.Hash.of(U32.or(U32.shrn(m, 27n), U32.shln(S.Mask.keep(m), 5n)), a, b, c), S.Mask.large()); +n1 = S.Head.ref(P.At(S.Head, heads, h2), g); +v = {S.Row{m, a, b, c, n1} : S.Row}; +t = S.Ref.of(U32.shrn(m, 27n), i, S.Mask.loose(m), 2147483648); +x = {S.Head{g, t} : S.Head}; +hq = R.lt_le_lt(p, Nat.add(St.Nc(w), M), P.Pow(d), K.le.lt(Nat.add(j, M), Nat.add(St.Nc(w), M), R.add_le(1n+j, St.Nc(w), M, K.lt.le(j, St.Nc(w), hj))), hc); +hf = Kp.pow_fits(d, hd); +nx = Ch.head_num(True{}, w, g, P.At(S.Head, heads, h2), P.at_all(S.Head, y => St.HeadOk<True{}, w, g, y>, heads, h2, hs)); %Equal.sym(Array<S.Head> & S.Head, Array.get(S.Head, Ar.arr(S.Head, heads), h2), (Ar.arr(S.Head, heads), P.At(S.Head, heads, h2)), P.get_is(S.Head, heads, h2)) : Filled<M, w, d, g, S.Finder.put(_, Ar.arr(S.Row, rows), i, g, h2, m, a, b, c, 2147483648)>; %Equal.sym(Array<S.Row>, Array.set(S.Row, Ar.arr(S.Row, rows), i, v), Ar.arr(S.Row, P.With(S.Row, rows, i, v)), P.set_is(S.Row, rows, i, v)) : Filled<M, w, d, g, (_, Array.set(S.Head, Ar.arr(S.Head, heads), h2, x))>; %Equal.sym(Array<S.Head>, Array.set(S.Head, Ar.arr(S.Head, heads), h2, x), Ar.arr(S.Head, P.With(S.Head, heads, h2, x)), P.set_is(S.Head, heads, h2, x)) : Filled<M, w, d, g, (Ar.arr(S.Row, P.With(S.Row, rows, i, v)), _)>; Filled{ P.With(S.Row, rows, i, v), P.With(S.Head, heads, h2, x), {==}, P.with_full(S.Row, d, rows, i, v, fr), R.write_ok(True{}, M, w, w, rows, d, fr, hf, hb, hc, p, hq, v, rk, R.Write.link{R.lt_le_lt(St.Nb(w), M, p, tm, R.le_add(j, M)), m, a, b, c, n0, n1, eo, {==}, nx}), P.with_all(S.Head, y => St.HeadOk<True{}, w, g, y>, heads, h2, x, hs, St.HeadOk.now{t, {==}, got_num(True{}, w, t, m, a, b, c, ref_new(True{}, w, d, hd, U32.shrn(m, 27n), p, hq, S.Mask.loose(m), True{}, m, a, b, c, B.shape5(U32.shrn(m, 27n), B.mkind_fits(m), B.bits(U32.shrn(m, 27n))), {==}, in, {==}, {==}, {==}, {==}))})}); \{}} : @+bd2: Bounds<M, w, d> -> Filled<M, w, d, g, S.Finder.put_row((Ar.arr(S.Row, rows), P.At(S.Row, rows, U.U(Nat.add(j, M)))), Ar.arr(S.Head, heads), U.U(Nat.add(j, M)), g, 2147483648)>}(bd)); \{}} : @e2: R.Entry<True{}, w, w, rows, Nat.add(j, M)> -> Filled<M, w, d, g, S.Finder.put_row(Array.get(S.Row, Ar.arr(S.Row, rows), U.U(Nat.add(j, M))), Ar.arr(S.Head, heads), U.U(Nat.add(j, M)), g, 2147483648)>}(R.entry(True{}, M, w, w, rows, j, hj, rk)),
        1n+j, By.bool.of(Nat.is_eq(1n+j, St.Nc(w)), z => {Bool.or(U32.is_eq(U.U(Nat.add(1n+j, M)), U.U(Nat.add(St.Nc(w), M))), Nat.is_lt(1n+j, St.Nc(w))) == True{} : Bool}, ez => By.bool.of(U32.is_eq(U.U(Nat.add(1n+j, M)), U.U(Nat.add(St.Nc(w), M))), y2 => {Bool.or(y2, Nat.is_lt(1n+j, St.Nc(w))) == True{} : Bool}, ey => {==}, ey => Ar.no({Nat.is_lt(1n+j, St.Nc(w)) == True{} : Bool}, Equal.trans(Bool, False{}, U32.is_eq(U.U(Nat.add(1n+j, M)), U.U(Nat.add(St.Nc(w), M))), True{}, Equal.sym(Bool, U32.is_eq(U.U(Nat.add(1n+j, M)), U.U(Nat.add(St.Nc(w), M))), False{}, ey), (%K.eq.nat(1n+j, St.Nc(w), ez) : {U32.is_eq(U.U(Nat.add(1n+j, M)), U.U(Nat.add(_, M))) == True{} : Bool}; Q.eq.same(U.U(Nat.add(1n+j, M))))))), ez => By.bool.of(U32.is_eq(U.U(Nat.add(1n+j, M)), U.U(Nat.add(St.Nc(w), M))), y2 => {Bool.or(y2, Nat.is_lt(1n+j, St.Nc(w))) == True{} : Bool}, ey => {==}, ey => Kp.le_ne_lt(1n+j, St.Nc(w), K.lt.le(j, St.Nc(w), hj), ez))))
