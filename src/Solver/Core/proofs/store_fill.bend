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

# The finder is filled again
# ==========================

# A number of a row
# -----------------

def nz_if(b: Bool, +t: U32, +p: Nat, +fp: {N.fits(32n, 1n+p) == True{} : Bool}, e: {S.Ref.at(t) == U.U(1n+p) : U32}, z: {U32.is_zero(t) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Ar.no({True{} == False{} : Bool},
        Equal.trans(Bool, False{}, U32.is_zero(U.U(1n+p)), True{}, Equal.sym(Bool, U32.is_zero(U.U(1n+p)), False{}, Ix.succ.zero(p, fp)),
          (%e : {U32.is_zero(_) == True{} : Bool};
           %Equal.sym(U32, t, 0, U.zero.eq(t, z)) : {U32.is_zero(S.Ref.at(_)) == True{} : Bool};
           {==})))

# a number at a place is not 0
def nz_at(+t: U32, +p: Nat, +fp: {N.fits(32n, 1n+p) == True{} : Bool}, e: {S.Ref.at(t) == U.U(1n+p) : U32}) -> {U32.is_zero(t) == False{} : Bool}:
  nz_if(U32.is_zero(t), t, p, fp, e, {==})

def min_if(b: Bool, +l: U32, h: {U32.is_lt(l, 3) == b : Bool}) -> {Nat.is_lt(U32.to_nat(Bool.pick(U32, b, l, 3)), 4n) == True{} : Bool}:
  match b:
    case True{}:
      K.lt.succ(U32.to_nat(l), 3n, Q.lt.nat(l, 3, h))
    case False{}:
      {==}

def min_lt(l: U32) -> {Nat.is_lt(U32.to_nat(U32.min(l, 3)), 4n) == True{} : Bool}:
  match l:
    case U32{+x}:
      min_if(U32.is_lt(U32{x}, 3), U32{x}, {==})

def min_shape(+l: U32) -> B.Shape2<U32.min(l, 3)>:
  B.shape2(U32.min(l, 3), B.fits_nat(2n, U32.min(l, 3), min_lt(l)), B.bits(U32.min(l, 3)))

# a number with bit 31 is not 0
def new_if(z: Bool, +t: U32, ez: {U32.is_zero(t) == z : Bool}, h: {Mg.Ref.is_new(t) == True{} : Bool}) -> {z == False{} : Bool}:
  match z:
    case False{}:
      {==}
    case True{}:
      Ar.no({True{} == False{} : Bool}, (%U.zero.eq(t, ez) : {Mg.Ref.is_new(_) == True{} : Bool}; h))

def new_nz(+t: U32, h: {Mg.Ref.is_new(t) == True{} : Bool}) -> {U32.is_zero(t) == False{} : Bool}:
  new_if(U32.is_zero(t), t, {==}, h)

# the number of a row at the place q is not 0: it has bit 31, or q is not 0
def nz_of(n: Bool, +t: U32, +q: Nat, +fq: {N.fits(32n, q) == True{} : Bool}, en: {Mg.Ref.is_new(t) == n : Bool}, ea: {S.Ref.at(t) == U.U(q) : U32}, pz: {Bool.or(n, Bool.not(Nat.is_eq(q, 0n))) == True{} : Bool}) -> {U32.is_zero(t) == False{} : Bool}:
  match n q:
    case True{} _:
      new_nz(t, en)
    case False{} 0n:
      Ar.no({U32.is_zero(t) == False{} : Bool}, pz)
    case False{} 1n+p:
      nz_at(t, p, fq, ea)

def ref_got(
  -k: Bool, -w: Mg.Rows, +kd: U32, +q: Nat, +l: U32, +n: Bool, +m: U32, +a: U32, +b: U32, +c: U32,
  fq: {N.fits(32n, q) == True{} : Bool}, +sk: B.Shape5<kd>, +si: B.Shape24<U.U(q)>, pz: {Bool.or(n, Bool.not(Nat.is_eq(q, 0n))) == True{} : Bool},
  in: Mg.In<w, Mg.Ent{U32.or(U.U(q), B.New(n)), m, a, b, c}>, hk: {U32.shrn(m, 27n) == kd : U32}, hl: {S.Mask.loose(m) == l : U32},
  nw: {Bool.or(n, Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, c))))) == True{} : Bool}, ol: {Bool.or(k, Bool.not(n)) == True{} : Bool},
  r: B.RefIs<S.Ref.of(kd, U.U(q), l, B.New(n)), kd, U.U(q), U32.min(l, 3), n>
) -> Ch.Got<k, w, S.Ref.of(kd, U.U(q), l, B.New(n)), m, a, b, c>:
  match r:
    case B.RefIs{ek, +ea, el, +en}:
      +t = S.Ref.of(kd, U.U(q), l, B.New(n))
      Ch.Got.some{
        nz_of(n, t, q, fq, en, ea, pz),
        (%Equal.sym(U32, Mg.Idx(t), U32.or(U.U(q), B.New(n)), Rb.idx_raw(kd, U.U(q), U32.min(l, 3), n, sk, si, min_shape(l))) : Mg.In<w, Mg.Ent{_, m, a, b, c}>; in),
        Equal.trans(U32, U32.shrn(m, 27n), kd, S.Ref.kind(t), hk, Equal.sym(U32, S.Ref.kind(t), kd, ek)),
        (%Equal.sym(U32, S.Mask.loose(m), l, hl) : {S.Ref.loose(t) == U32.min(_, 3) : U32}; el),
        (%Equal.sym(Bool, Mg.Ref.is_new(t), n, en) : {Bool.or(_, Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, c))))) == True{} : Bool}; nw),
        (%Equal.sym(Bool, Mg.Ref.is_new(t), n, en) : {Bool.or(k, Bool.not(_)) == True{} : Bool}; ol)}

def nz_refis(-kd: U32, +q: Nat, -l: U32, n: Bool, +t: U32, fq: {N.fits(32n, q) == True{} : Bool}, pz: {Bool.or(n, Bool.not(Nat.is_eq(q, 0n))) == True{} : Bool}, r: B.RefIs<t, kd, U.U(q), l, n>) -> {U32.is_zero(t) == False{} : Bool}:
  match r:
    case B.RefIs{ek, ea, el, en}:
      nz_of(n, t, q, fq, en, ea, pz)

# the number of the row at the place q is not 0
def ref_nz(+d: Nat, +hd: {Nat.is_le(d, 24n) == True{} : Bool}, +kd: U32, +q: Nat, +hq: {Nat.is_lt(q, P.Pow(d)) == True{} : Bool}, +l: U32, +n: Bool, +sk: B.Shape5<kd>, pz: {Bool.or(n, Bool.not(Nat.is_eq(q, 0n))) == True{} : Bool}) -> {U32.is_zero(S.Ref.of(kd, U.U(q), l, B.New(n))) == False{} : Bool}:
  +si = B.shape24(U.U(q), Kp.place_fits(d, hd, q, hq), B.bits(U.U(q)))
  nz_refis(kd, q, U32.min(l, 3), n, S.Ref.of(kd, U.U(q), l, B.New(n)), P.fits_below(q, P.Pow(d), hq, Kp.pow_fits(d, hd)), pz, B.ref_raw(kd, U.U(q), U32.min(l, 3), n, sk, si, min_shape(l)))

# the number of the row at the place q
def ref_new(
  -k: Bool, -w: Mg.Rows, +d: Nat, +hd: {Nat.is_le(d, 24n) == True{} : Bool}, +kd: U32, +q: Nat, +hq: {Nat.is_lt(q, P.Pow(d)) == True{} : Bool}, +l: U32, +n: Bool, +m: U32, +a: U32, +b: U32, +c: U32,
  +sk: B.Shape5<kd>, pz: {Bool.or(n, Bool.not(Nat.is_eq(q, 0n))) == True{} : Bool}, in: Mg.In<w, Mg.Ent{U32.or(U.U(q), B.New(n)), m, a, b, c}>, hk: {U32.shrn(m, 27n) == kd : U32}, hl: {S.Mask.loose(m) == l : U32},
  nw: {Bool.or(n, Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, c))))) == True{} : Bool}, ol: {Bool.or(k, Bool.not(n)) == True{} : Bool}
) -> Ch.Got<k, w, S.Ref.of(kd, U.U(q), l, B.New(n)), m, a, b, c>:
  +si = B.shape24(U.U(q), Kp.place_fits(d, hd, q, hq), B.bits(U.U(q)))
  ref_got(k, w, kd, q, l, n, m, a, b, c, P.fits_below(q, P.Pow(d), hq, Kp.pow_fits(d, hd)), sk, si, pz, in, hk, hl, nw, ol,
    B.ref_raw(kd, U.U(q), U32.min(l, 3), n, sk, si, min_shape(l)))

def got_num(-k: Bool, -w: Mg.Rows, -i: U32, +m: U32, +a: U32, +b: U32, +c: U32, g: Ch.Got<k, w, i, m, a, b, c>) -> St.Num<k, w, i>:
  match g:
    case Ch.Got.none{e}:
      St.Num.none{e}
    case Ch.Got.some{nz, in, km, lm, nw, ol}:
      St.Num.some{m, a, b, c, nz, in, km, lm, nw, ol}

# One row
# -------

def add_lt(+x: Nat, +y: Nat, +M: Nat, h: {Nat.is_lt(x, y) == True{} : Bool}) -> {Nat.is_lt(Nat.add(x, M), Nat.add(y, M)) == True{} : Bool}:
  K.le.lt(Nat.add(x, M), Nat.add(y, M), R.add_le(1n+x, y, M, K.lt.le(x, y, h)))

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

def put_ok(
  +M: Nat, +w: Mg.Rows, +d: Nat, +hd: {Nat.is_le(d, 24n) == True{} : Bool}, +bd: Bounds<M, w, d>, +g: U32,
  +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +fr: P.Full(S.Row, d, rows), rk: St.Rows.Ok(True{}, M, w, w, rows),
  +hs: Ar.All<S.Head, h => St.HeadOk<True{}, w, g, h>, heads>, +j: Nat, +hj: {Nat.is_lt(j, St.Nc(w)) == True{} : Bool},
  +m: U32, +a: U32, +b: U32, +c: U32, +n0: U32, in: Mg.In<w, Mg.Ent{U32.or(U.U(Nat.add(j, M)), 2147483648), m, a, b, c}>, +eo: {P.At(S.Row, rows, U.U(Nat.add(j, M))) == S.Row{m, a, b, c, n0} : S.Row}
) -> Filled<M, w, d, g, S.Finder.put_row((Ar.arr(S.Row, rows), P.At(S.Row, rows, U.U(Nat.add(j, M)))), Ar.arr(S.Head, heads), U.U(Nat.add(j, M)), g, 2147483648)>:
  match bd:
    case Bounds{+hb, +hc, +tm}:
      +p = Nat.add(j, M)
      %Equal.sym(S.Row, P.At(S.Row, rows, U.U(p)), S.Row{m, a, b, c, n0}, eo) : Filled<M, w, d, g, S.Finder.put_row((Ar.arr(S.Row, rows), _), Ar.arr(S.Head, heads), U.U(p), g, 2147483648)>
      +i = U.U(p)
      +h = U32.and(S.Hash.of(U32.or(U32.shrn(m, 27n), U32.shln(S.Mask.keep(m), 5n)), a, b, c), S.Mask.large())
      +n1 = S.Head.ref(P.At(S.Head, heads, h), g)
      +v = {S.Row{m, a, b, c, n1} : S.Row}
      +t = S.Ref.of(U32.shrn(m, 27n), i, S.Mask.loose(m), 2147483648)
      +x = {S.Head{g, t} : S.Head}
      +hq = R.lt_le_lt(p, Nat.add(St.Nc(w), M), P.Pow(d), add_lt(j, St.Nc(w), M, hj), hc)
      +hf = Kp.pow_fits(d, hd)
      +nx = Ch.head_num(True{}, w, g, P.At(S.Head, heads, h), P.at_all(S.Head, y => St.HeadOk<True{}, w, g, y>, heads, h, hs))
      %Equal.sym(Array<S.Head> & S.Head, Array.get(S.Head, Ar.arr(S.Head, heads), h), (Ar.arr(S.Head, heads), P.At(S.Head, heads, h)), P.get_is(S.Head, heads, h)) : Filled<M, w, d, g, S.Finder.put(_, Ar.arr(S.Row, rows), i, g, h, m, a, b, c, 2147483648)>
      %Equal.sym(Array<S.Row>, Array.set(S.Row, Ar.arr(S.Row, rows), i, v), Ar.arr(S.Row, P.With(S.Row, rows, i, v)), P.set_is(S.Row, rows, i, v)) : Filled<M, w, d, g, (_, Array.set(S.Head, Ar.arr(S.Head, heads), h, x))>
      %Equal.sym(Array<S.Head>, Array.set(S.Head, Ar.arr(S.Head, heads), h, x), Ar.arr(S.Head, P.With(S.Head, heads, h, x)), P.set_is(S.Head, heads, h, x)) : Filled<M, w, d, g, (Ar.arr(S.Row, P.With(S.Row, rows, i, v)), _)>
      Filled{
        P.With(S.Row, rows, i, v), P.With(S.Head, heads, h, x), {==}, P.with_full(S.Row, d, rows, i, v, fr),
        R.write_ok(True{}, M, w, w, rows, d, fr, hf, hb, hc, p, hq, v, rk, R.Write.link{R.lt_le_lt(St.Nb(w), M, p, tm, R.le_add(j, M)), m, a, b, c, n0, n1, eo, {==}, nx}),
        P.with_all(S.Head, y => St.HeadOk<True{}, w, g, y>, heads, h, x, hs,
          St.HeadOk.now{t, {==}, got_num(True{}, w, t, m, a, b, c,
            ref_new(True{}, w, d, hd, U32.shrn(m, 27n), p, hq, S.Mask.loose(m), True{}, m, a, b, c, B.shape5(U32.shrn(m, 27n), B.mkind_fits(m), B.bits(U32.shrn(m, 27n))), {==}, in, {==}, {==}, {==}, {==}))})}

def step_ok(
  +M: Nat, +w: Mg.Rows, +d: Nat, +hd: {Nat.is_le(d, 24n) == True{} : Bool}, +bd: Bounds<M, w, d>, +g: U32,
  +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +fr: P.Full(S.Row, d, rows), +rk: St.Rows.Ok(True{}, M, w, w, rows),
  +hs: Ar.All<S.Head, h => St.HeadOk<True{}, w, g, h>, heads>, +j: Nat, +hj: {Nat.is_lt(j, St.Nc(w)) == True{} : Bool},
  e: R.Entry<True{}, w, w, rows, Nat.add(j, M)>
) -> Filled<M, w, d, g, S.Finder.put_row(Array.get(S.Row, Ar.arr(S.Row, rows), U.U(Nat.add(j, M))), Ar.arr(S.Head, heads), U.U(Nat.add(j, M)), g, 2147483648)>:
  match e:
    case R.Entry{+m, +a, +b, +c, +n0, in, eo, op, nx}:
      %Equal.sym(Array<S.Row> & S.Row, Array.get(S.Row, Ar.arr(S.Row, rows), U.U(Nat.add(j, M))), (Ar.arr(S.Row, rows), P.At(S.Row, rows, U.U(Nat.add(j, M)))), P.get_is(S.Row, rows, U.U(Nat.add(j, M)))) : Filled<M, w, d, g, S.Finder.put_row(_, Ar.arr(S.Head, heads), U.U(Nat.add(j, M)), g, 2147483648)>
      put_ok(M, w, d, hd, bd, g, rows, heads, fr, rk, hs, j, hj, m, a, b, c, n0, in, eo)

# All rows
# --------

def end_eq(z: Bool, +p: Nat, +l: Nat, +M: Nat, y: Bool, ez: {Nat.is_eq(p, l) == z : Bool}, ey: {U32.is_eq(U.U(Nat.add(p, M)), U.U(Nat.add(l, M))) == y : Bool}, h: {Nat.is_le(p, l) == True{} : Bool}) -> {Bool.or(y, Nat.is_lt(p, l)) == True{} : Bool}:
  match z y:
    case _ True{}:
      {==}
    case False{} False{}:
      Kp.le_ne_lt(p, l, h, ez)
    case True{} False{}:
      Ar.no({Nat.is_lt(p, l) == True{} : Bool},
        Equal.trans(Bool, False{}, U32.is_eq(U.U(Nat.add(p, M)), U.U(Nat.add(l, M))), True{}, Equal.sym(Bool, U32.is_eq(U.U(Nat.add(p, M)), U.U(Nat.add(l, M))), False{}, ey),
          (%K.eq.nat(p, l, ez) : {U32.is_eq(U.U(Nat.add(p, M)), U.U(Nat.add(_, M))) == True{} : Bool}; Q.eq.same(U.U(Nat.add(p, M))))))

# the walk ends after the last row
def end_ok(+p: Nat, +l: Nat, +M: Nat, h: {Nat.is_le(p, l) == True{} : Bool}) -> {Bool.or(U32.is_eq(U.U(Nat.add(p, M)), U.U(Nat.add(l, M))), Nat.is_lt(p, l)) == True{} : Bool}:
  end_eq(Nat.is_eq(p, l), p, l, M, U32.is_eq(U.U(Nat.add(p, M)), U.U(Nat.add(l, M))), {==}, {==}, h)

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
      %Equal.sym(Array<S.Row> & Array<S.Head>, r, (Ar.arr(S.Row, rows), Ar.arr(S.Head, heads)), e) : Filled<M, w, d, g, S.Finder.fill(1n+k, False{}, _, U.U(Nat.add(j, M)), U.U(Nat.add(St.Nc(w), M)), g, 2147483648)>
      +hj = he
      fill_ok(k, U32.is_eq(U.U(Nat.add(1n+j, M)), U.U(Nat.add(St.Nc(w), M))), M, w, d, hd, bd, g,
        S.Finder.put_row(Array.get(S.Row, Ar.arr(S.Row, rows), U.U(Nat.add(j, M))), Ar.arr(S.Head, heads), U.U(Nat.add(j, M)), g, 2147483648),
        step_ok(M, w, d, hd, bd, g, rows, heads, fr, rk, hs, j, hj, R.entry(True{}, M, w, w, rows, j, hj, rk)),
        1n+j, end_ok(1n+j, St.Nc(w), M, K.lt.le(j, St.Nc(w), hj)))
