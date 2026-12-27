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

import ./store_fill.bend as Fi

import ./store_grow.bend as Gr

import ./store_mk.bend as Mk
import ./store_is.bend as Si

# A number that is made
# =====================
#
# What S.Mk gives, by the rows of the store alone: it knows nothing of terms.

# t is the number of the row m, a, b, c; or no step is left
type Gave<-w: Mg.Rows, -m2: St.M, -t: U32, -m: U32, -k: U32, -l: U32, -a: U32, -b: U32, -c: U32> is Data:
  Gave.dead{et: {t == S.RFL() : U32}, el: {U32.is_zero(St.M.left(m2)) == True{} : Bool}}
  Gave.yes{
    nz: {U32.is_zero(t) == False{} : Bool}, in: Mg.In<w, Mg.Ent{S.Ref.at(t), m, a, b, c}>, km: {S.Ref.kind(t) == k : U32}, lm: {S.Ref.loose(t) == U32.min(l, 3) : U32},
    nw: {St.New.ok(t, a, b, c) == True{} : Bool}}

# w has the row, or w2 has it as its one row more
type Grew<-w: Mg.Rows, -w2: Mg.Rows, -m: U32, -a: U32, -b: U32, -c: U32> is Data:
  Grew.same{e: {w2 == w : Mg.Rows}}
  Grew.more{e: {w2 == Con{Mg.Ent{U.U(1n+Kp.Len(w)), m, a, b, c}, w} : Mg.Rows}}

type Raw<-c: St.Ctx, -w: Mg.Rows, -m0: St.M, -r: S.St & U32, -m: U32, -k: U32, -l: U32, -a: U32, -b: U32, -c3: U32> is Data:
  Raw{
    -w2: Mg.Rows, m2: St.M, t: U32, e: {r == (St.st(m2), t) : S.St & U32}, ok: St.Ok<c, w2, m2>, la: St.Later<w, m0, w2, m2>, ol: St.Older(c, t),
    g: Gave<w2, m2, t, m, k, l, a, b, c3>, gr: Grew<w, w2, m, a, b, c3>}

# The number of a new term
# ------------------------

def or3_bit(a: Bool, b: Bool, c: Bool) -> {Bool.or(Bool.or(Bool.or(a, False{}), b), c) == Bool.or(Bool.or(a, c), b) : Bool}:
  match a b c:
    case True{} _ _:
      {==}
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

def or3_word(n: Nat, x: Word(n), y: Word(n), z: Word(n)) -> {Word.or(n, Word.or(n, Word.or(n, x, Word.zero(n)), y), z) == Word.or(n, Word.or(n, x, z), y) : Word(n)}:
  match n:
    case 0n:
      match x y z:
        case WNil{} WNil{} WNil{}:
          {==}
    case 1n+p:
      match x y z:
        case WCon{+a, +s} WCon{+b, +t} WCon{+c, +u}:
          %Equal.sym(Bool, Bool.or(Bool.or(Bool.or(a, False{}), b), c), Bool.or(Bool.or(a, c), b), or3_bit(a, b, c)) : {WCon{_, Word.or(p, Word.or(p, Word.or(p, s, Word.zero(p)), t), u)} == WCon{Bool.or(Bool.or(a, c), b), Word.or(p, Word.or(p, s, u), t)} : Word(1n+p)}
          Equal.cong(Word(p), Word(1n+p), r => WCon{Bool.or(Bool.or(a, c), b), r}, Word.or(p, Word.or(p, Word.or(p, s, Word.zero(p)), t), u), Word.or(p, Word.or(p, s, u), t), or3_word(p, s, t, u))

def or3(x: U32, y: U32, z: U32) -> {U32.or(U32.or(U32.or(x, 0), y), z) == U32.or(U32.or(x, z), y) : U32}:
  match x y z:
    case U32{+a} U32{+b} U32{+c}:
      Equal.cong(Word(32n), U32, r => U32{r}, Word.or(32n, Word.or(32n, Word.or(32n, a, Word.zero(32n)), b), c), Word.or(32n, Word.or(32n, a, c), b), or3_word(32n, a, b, c))

# the number that S.Mk gives a new term is the one of S.Ref.of
def ref_or(k: U32, i: U32, l: U32, new: U32) -> {U32.or(S.Ref.of(k, 0, l, new), i) == S.Ref.of(k, i, l, new) : U32}:
  or3(U32.shln(k, 24n), U32.or(U32.shln(U32.min(l, 3), 29n), new), i)

# The term is there
# -----------------

def raw_some(
  -c: St.Ctx, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +g: U32, +new: U32, +left: U32, +v: St.World, +ok: St.Ok<c, w, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}>, +nz: {U32.is_zero(left) == False{} : Bool}, +m: U32, +a: U32, +b: U32, +c3: U32, +k: U32, +l: U32,
  +ek: {U32.shrn(m, 27n) == k : U32}, +el: {S.Mask.loose(m) == l : U32}, +sk: B.Shape5<k>, +op: {St.Parts.ok(St.Ctx.checks(c), m, a, b, c3) == True{} : Bool},
  +i: U32, q: Ch.Got<St.Ctx.checks(c), w, i, m, a, b, c3>, ez: {U32.is_zero(i) == False{} : Bool}
) -> Raw<c, w, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}, (S.St{Ar.arr(S.Row, rows), U32.sub(left, 1), S.Stay{Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), U.U(1n+Kp.Len(w)), g, new, St.wo(v)}}, i), m, k, l, a, b, c3>:
  match q:
    case Ch.Got.none{e}:
      Ar.no(Raw<c, w, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}, (S.St{Ar.arr(S.Row, rows), U32.sub(left, 1), S.Stay{Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), U.U(1n+Kp.Len(w)), g, new, St.wo(v)}}, i), m, k, l, a, b, c3>, Equal.trans(Bool, False{}, U32.is_zero(i), True{}, Equal.sym(Bool, U32.is_zero(i), False{}, ez), e))
    case Ch.Got.some{nz2, in, km, lm, nw, ol}:
      Raw{
        w, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, U32.sub(left, 1), v}, i, {==}, Gr.fewer(c, w, rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v, ok, U32.sub(left, 1), Mk.pred_le(left, nz), Mk.dead_nz(left, U32.is_zero(U32.sub(left, 1)), nz)),
        St.Later{Mg.Ext.same{{==}}, St.kept(U32.is_zero(left), U32.is_zero(U32.sub(left, 1)), Mk.dead_nz(left, U32.is_zero(U32.sub(left, 1)), nz)), {==}, {==}, {==}}, ol,
        Gave.yes{
          nz2, in, Equal.trans(U32, S.Ref.kind(i), U32.shrn(m, 27n), k, Equal.sym(U32, U32.shrn(m, 27n), S.Ref.kind(i), km), ek),
          (%el : {S.Ref.loose(i) == U32.min(_, 3) : U32}; lm), nw}, Grew.same{{==}}}

# A new term
# ----------

def or_not(b: Bool) -> {Bool.or(b, Bool.not(b)) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def new_got(
  -c: St.Ctx, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +g: U32, +new: U32, +left: U32, +v: St.World, ok: St.Ok<c, w, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}>, kn: Mk.Knows<St.Ctx.checks(c)>, nz: {U32.is_zero(left) == False{} : Bool}, +m: U32, +a: U32, +b: U32, +c3: U32, +k: U32, +l: U32,
  ek: {U32.shrn(m, 27n) == k : U32}, el: {S.Mask.loose(m) == l : U32}, sk: B.Shape5<k>, op: {St.Parts.ok(St.Ctx.checks(c), m, a, b, c3) == True{} : Bool}
) -> Ch.Got<St.Ctx.checks(c), Con{Mg.Ent{U.U(1n+Kp.Len(w)), m, a, b, c3}, w}, S.Ref.of(k, U.U(1n+Kp.Len(w)), l, new), m, a, b, c3>:
  match ok kn:
    case St.Ok{no, x0, +d, St.Room{+hd, +eh}, fr, rk, en, ro, hs, ws, nw, gb, mk, ml, wk} Mk.Knows{+x, +e}:
      %Equal.trans(U32, B.New(x), B.New(St.Ctx.checks(c)), new, Equal.cong(Bool, U32, z => B.New(z), x, St.Ctx.checks(c), e), Equal.sym(U32, new, B.New(St.Ctx.checks(c)), nw)) : Ch.Got<St.Ctx.checks(c), Con{Mg.Ent{U.U(1n+Kp.Len(w)), m, a, b, c3}, w}, S.Ref.of(k, U.U(1n+Kp.Len(w)), l, _), m, a, b, c3>
      Fi.ref_new(St.Ctx.checks(c), Con{Mg.Ent{U.U(1n+Kp.Len(w)), m, a, b, c3}, w}, d, hd, k, Kp.Len(w), Gr.len_lt(1n+Kp.Len(w), U32.to_nat(U32.sub(left, 1)), P.Pow(d), Mk.ro_next(Kp.Len(w), left, P.Pow(d), nz, ro)), l, x, m, a, b, c3, sk,
        Mg.In.here{w, {==}}, ek, el,
        Mk.and_l(Bool.or(x, Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, c3))))), Bool.or(Bool.not(U32.is_eq(U32.shrn(m, 27n), 24)), S.Ref.is_closed(b)),
          (%Equal.sym(Bool, x, St.Ctx.checks(c), e) : {St.Parts.ok(_, m, a, b, c3) == True{} : Bool}; op)),
        (%e : {Bool.or(_, Bool.not(x)) == True{} : Bool}; or_not(x)))

def nz_is(-k: U32, -l: U32, -n: Bool, +t: U32, +p: Nat, fp: {N.fits(32n, 1n+p) == True{} : Bool}, r: B.RefIs<t, k, U.U(1n+p), l, n>) -> {U32.is_zero(t) == False{} : Bool}:
  match r:
    case B.RefIs{ek, ea, el, en}:
      Fi.nz_at(t, p, fp, ea)

def new_nz(
  -c: St.Ctx, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +g: U32, +new: U32, +left: U32, +v: St.World, ok: St.Ok<c, w, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}>, kn: Mk.Knows<St.Ctx.checks(c)>, nz: {U32.is_zero(left) == False{} : Bool}, +k: U32, +l: U32, sk: B.Shape5<k>
) -> {U32.is_zero(S.Ref.of(k, U.U(1n+Kp.Len(w)), l, new)) == False{} : Bool}:
  match ok kn:
    case St.Ok{no, x0, +d, St.Room{+hd, +eh}, fr, rk, en, ro, hs, ws, nw, gb, mk, ml, wk} Mk.Knows{+x, +e}:
      %Equal.trans(U32, B.New(x), B.New(St.Ctx.checks(c)), new, Equal.cong(Bool, U32, z => B.New(z), x, St.Ctx.checks(c), e), Equal.sym(U32, new, B.New(St.Ctx.checks(c)), nw)) : {U32.is_zero(S.Ref.of(k, U.U(1n+Kp.Len(w)), l, _)) == False{} : Bool}
      +hp = Gr.len_lt(1n+Kp.Len(w), U32.to_nat(U32.sub(left, 1)), P.Pow(d), Mk.ro_next(Kp.Len(w), left, P.Pow(d), nz, ro))
      nz_is(k, U32.min(l, 3), x, S.Ref.of(k, U.U(1n+Kp.Len(w)), l, B.New(x)), Kp.Len(w), P.fits_below(1n+Kp.Len(w), P.Pow(d), hp, Kp.pow_fits(d, hd)),
        B.ref_raw(k, U.U(1n+Kp.Len(w)), U32.min(l, 3), x, sk, B.shape24(U.U(1n+Kp.Len(w)), Kp.place_fits(d, hd, 1n+Kp.Len(w), hp), B.bits(U.U(1n+Kp.Len(w)))), Fi.min_shape(l)))

def grown_raw(
  -c: St.Ctx, -w: Mg.Rows, +m0: St.M, -w2: Mg.Rows, +m1: St.M, -r: S.St & U32, +t: U32, la: St.Later<w, m0, w2, m1>, q: Gr.Grown<c, w2, m1, r, t>,
  -m: U32, -k: U32, -l: U32, -a: U32, -b: U32, -c3: U32, ek: {U32.shrn(m, 27n) == k : U32}, el: {S.Mask.loose(m) == l : U32}, h: Ch.Got<St.Ctx.checks(c), w2, t, m, a, b, c3>, ez: {U32.is_zero(t) == False{} : Bool}, gr: Grew<w, w2, m, a, b, c3>
) -> Raw<c, w, m0, r, m, k, l, a, b, c3>:
  match q h:
    case _ Ch.Got.none{e}:
      Ar.no(Raw<c, w, m0, r, m, k, l, a, b, c3>, Equal.trans(Bool, False{}, U32.is_zero(t), True{}, Equal.sym(Bool, U32.is_zero(t), False{}, ez), e))
    case Gr.Grown{+m2, e, ok, la2} Ch.Got.some{nz2, in, km, lm, nw, ol}:
      Raw{
        w2, m2, t, e, ok, Si.trans(w, m0, w2, m1, w2, m2, la, la2), ol,
        Gave.yes{
          nz2, in, Equal.trans(U32, S.Ref.kind(t), U32.shrn(m, 27n), k, Equal.sym(U32, U32.shrn(m, 27n), S.Ref.kind(t), km), ek),
          (%el : {S.Ref.loose(t) == U32.min(_, 3) : U32}; lm), nw}, gr}

def len_most(-a: Nat, +b: Nat, m: Mk.Most<a, b>) -> {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  match m:
    case Mk.Most{+n, e, h}:
      %e : {Nat.is_lt(_, 1n+b) == True{} : Bool}
      K.le.lt(n, 1n+b, h)

def len_ext(-a: Mg.Rows, +b: Mg.Rows, x: Mg.Ext<a, b>) -> {Nat.is_lt(Kp.Len(a), 1n+Kp.Len(b)) == True{} : Bool}:
  len_most(Kp.Len(a), Kp.Len(b), Mk.ext_most(a, b, x, b, {==}))

def older_rfl(-c: St.Ctx, kn: Mk.Knows<St.Ctx.checks(c)>) -> St.Older(c, S.RFL()):
  match kn:
    case Mk.Knows{x, e}:
      %e : {Bool.or(_, Bool.not(Mg.Ref.is_new(S.RFL()))) == True{} : Bool}
      Mk.or_true(x)

def ext_ok(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>) -> Mg.Ext<St.Ctx.w0(c), w>:
  match ok:
    case St.Ok{no, x0, d, hd, fr, rk, en, ro, hs, ws, nw, gb, mk, ml, wk}:
      x0

def raw_row(
  -c: St.Ctx, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +g: U32, +new: U32, +left: U32, +v: St.World, +ok: St.Ok<c, w, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}>, +nz: {U32.is_zero(left) == False{} : Bool}, +m: U32, +a: U32, +b: U32, +c3: U32, +k: U32, +l: U32,
  +ek: {U32.shrn(m, 27n) == k : U32}, +el: {S.Mask.loose(m) == l : U32}, +sk: B.Shape5<k>, +op: {St.Parts.ok(St.Ctx.checks(c), m, a, b, c3) == True{} : Bool}, -i: U32,
  +h: U32, +first: U32, nf: St.Num<St.Ctx.checks(c), w, first>, +gt: Ch.Got<St.Ctx.checks(c), Con{Mg.Ent{U.U(1n+Kp.Len(w)), m, a, b, c3}, w}, S.Ref.of(k, U.U(1n+Kp.Len(w)), l, new), m, a, b, c3>, nz3: {U32.is_zero(S.Ref.of(k, U.U(1n+Kp.Len(w)), l, new)) == False{} : Bool}
) -> Raw<c, w, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}, S.Mk.new(S.Found.miss{Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), first}, mask, Ar.arr(S.Weak, weak), U.U(1n+Kp.Len(w)), g, new, U32.sub(left, 1), St.wo(v), h, m, a, b, c3, S.Ref.of(k, 0, l, new)), m, k, l, a, b, c3>:
  +t = S.Ref.of(k, U.U(1n+Kp.Len(w)), l, new)
  +full = Bool.and(U32.is_eq(mask, S.Mask.small()), U32.is_eq(U32.and(U.U(1n+Kp.Len(w)), 8191), 8191))
  +y = {S.Row{m, a, b, c3, first} : S.Row}
  +x = {S.Head{g, t} : S.Head}
  +w2 = {Con{Mg.Ent{U.U(1n+Kp.Len(w)), m, a, b, c3}, w} : Mg.Rows}
  +ok2 = Mk.row_ok(c, w, rows, heads, mask, weak, g, new, left, v, ok, nz, h, first, nf, m, a, b, c3, op, t, Fi.got_num(St.Ctx.checks(c), w2, t, m, a, b, c3, gt))
  %Equal.sym(U32, U32.or(S.Ref.of(k, 0, l, new), U.U(1n+Kp.Len(w))), t, ref_or(k, U.U(1n+Kp.Len(w)), l, new)) : Raw<c, w, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}, S.Finder.grow(full, Array.set(S.Row, Ar.arr(S.Row, rows), U.U(1n+Kp.Len(w)), y), Array.set(S.Head, Ar.arr(S.Head, heads), h, S.Head{g, _}), mask, Ar.arr(S.Weak, weak), U32.inc(U.U(1n+Kp.Len(w))), g, new, U32.sub(left, 1), St.wo(v), _), m, k, l, a, b, c3>
  %Equal.sym(Array<S.Row>, Array.set(S.Row, Ar.arr(S.Row, rows), U.U(1n+Kp.Len(w)), y), Ar.arr(S.Row, P.With(S.Row, rows, U.U(1n+Kp.Len(w)), y)), P.set_is(S.Row, rows, U.U(1n+Kp.Len(w)), y)) : Raw<c, w, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}, S.Finder.grow(full, _, Array.set(S.Head, Ar.arr(S.Head, heads), h, x), mask, Ar.arr(S.Weak, weak), U32.inc(U.U(1n+Kp.Len(w))), g, new, U32.sub(left, 1), St.wo(v), t), m, k, l, a, b, c3>
  %Equal.sym(Array<S.Head>, Array.set(S.Head, Ar.arr(S.Head, heads), h, x), Ar.arr(S.Head, P.With(S.Head, heads, h, x)), P.set_is(S.Head, heads, h, x)) : Raw<c, w, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}, S.Finder.grow(full, Ar.arr(S.Row, P.With(S.Row, rows, U.U(1n+Kp.Len(w)), y)), _, mask, Ar.arr(S.Weak, weak), U32.inc(U.U(1n+Kp.Len(w))), g, new, U32.sub(left, 1), St.wo(v), t), m, k, l, a, b, c3>
  grown_raw(c, w, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}, w2, St.M{P.With(S.Row, rows, U.U(1n+Kp.Len(w)), S.Row{m, a, b, c3, first}), P.With(S.Head, heads, h, S.Head{g, t}), mask, weak, U32.inc(U.U(1n+Kp.Len(w))), g, new, U32.sub(left, 1), v}, S.Finder.grow(full, Ar.arr(S.Row, P.With(S.Row, rows, U.U(1n+Kp.Len(w)), y)), Ar.arr(S.Head, P.With(S.Head, heads, h, x)), mask, Ar.arr(S.Weak, weak), U32.inc(U.U(1n+Kp.Len(w))), g, new, U32.sub(left, 1), St.wo(v), t), t,
    St.Later{Mg.Ext.more{Mg.Ent{U.U(1n+Kp.Len(w)), m, a, b, c3}, w, Mg.Ext.same{{==}}, {==}}, St.kept(U32.is_zero(left), U32.is_zero(U32.sub(left, 1)), Mk.dead_nz(left, U32.is_zero(U32.sub(left, 1)), nz)), {==}, {==}, {==}},
    Gr.grow_ok(c, w2, P.With(S.Row, rows, U.U(1n+Kp.Len(w)), y), P.With(S.Head, heads, h, x), mask, weak, U32.inc(U.U(1n+Kp.Len(w))), g, new, U32.sub(left, 1), v, t, ok2, full, Mk.full_small(U32.is_eq(mask, S.Mask.small()), U32.is_eq(U32.and(U.U(1n+Kp.Len(w)), 8191), 8191)),
      len_ext(St.Ctx.w0(c), w, ext_ok(c, w, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}, ok))),
    m, k, l, a, b, c3, ek, el, gt, nz3, Grew.more{{==}})

def raw_pick(
  -c: St.Ctx, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +g: U32, +new: U32, +left: U32, +v: St.World, +ok: St.Ok<c, w, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}>, +nz: {U32.is_zero(left) == False{} : Bool}, +m: U32, +a: U32, +b: U32, +c3: U32, +k: U32, +l: U32,
  +ek: {U32.shrn(m, 27n) == k : U32}, +el: {S.Mask.loose(m) == l : U32}, +sk: B.Shape5<k>, +op: {St.Parts.ok(St.Ctx.checks(c), m, a, b, c3) == True{} : Bool}, none: Bool, +i: U32, ez: {U32.is_zero(i) == none : Bool}, q: Ch.Got<St.Ctx.checks(c), w, i, m, a, b, c3>,
  +h: U32, +first: U32, nf: St.Num<St.Ctx.checks(c), w, first>
) -> Raw<c, w, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}, S.Mk.new(S.Mk.look.if(none, Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), i, first), mask, Ar.arr(S.Weak, weak), U.U(1n+Kp.Len(w)), g, new, U32.sub(left, 1), St.wo(v), h, m, a, b, c3, S.Ref.of(k, 0, l, new)), m, k, l, a, b, c3>:
  match none:
    case False{}:
      raw_some(c, w, rows, heads, mask, weak, g, new, left, v, ok, nz, m, a, b, c3, k, l, ek, el, sk, op, i, q, ez)
    case True{}:
      raw_row(c, w, rows, heads, mask, weak, g, new, left, v, ok, nz, m, a, b, c3, k, l, ek, el, sk, op, i, h, first, nf, new_got(c, w, rows, heads, mask, weak, g, new, left, v, ok, Mk.knows(c, w, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}, ok), nz, m, a, b, c3, k, l, ek, el, sk, op),
        new_nz(c, w, rows, heads, mask, weak, g, new, left, v, ok, Mk.knows(c, w, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}, ok), nz, k, l, sk))

def raw_found(
  -c: St.Ctx, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +g: U32, +new: U32, +left: U32, +v: St.World, +ok: St.Ok<c, w, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}>, +nz: {U32.is_zero(left) == False{} : Bool}, +m: U32, +a: U32, +b: U32, +c3: U32, +k: U32, +l: U32,
  +ek: {U32.shrn(m, 27n) == k : U32}, +el: {S.Mask.loose(m) == l : U32}, +sk: B.Shape5<k>, +op: {St.Parts.ok(St.Ctx.checks(c), m, a, b, c3) == True{} : Bool}, -x: S.Hit, q: Ch.HitOk<St.Ctx.checks(c), w, rows, x, m, a, b, c3>,
  +h: U32, +first: U32, nf: St.Num<St.Ctx.checks(c), w, first>
) -> Raw<c, w, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}, S.Mk.new(S.Mk.look.hit(x, Ar.arr(S.Head, heads), first), mask, Ar.arr(S.Weak, weak), U.U(1n+Kp.Len(w)), g, new, U32.sub(left, 1), St.wo(v), h, m, a, b, c3, S.Ref.of(k, 0, l, new)), m, k, l, a, b, c3>:
  match q:
    case Ch.HitOk{+i, e, g2}:
      %Equal.sym(S.Hit, x, S.Hit{Ar.arr(S.Row, rows), i}, e) : Raw<c, w, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}, S.Mk.new(S.Mk.look.hit(_, Ar.arr(S.Head, heads), first), mask, Ar.arr(S.Weak, weak), U.U(1n+Kp.Len(w)), g, new, U32.sub(left, 1), St.wo(v), h, m, a, b, c3, S.Ref.of(k, 0, l, new)), m, k, l, a, b, c3>
      raw_pick(c, w, rows, heads, mask, weak, g, new, left, v, ok, nz, m, a, b, c3, k, l, ek, el, sk, op, U32.is_zero(i), i, {==}, g2, h, first, nf)

def heads_ok(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>) -> Ar.All<S.Head, h => St.HeadOk<St.Ctx.checks(c), w, St.M.g(m), h>, St.M.heads(m)>:
  match ok:
    case St.Ok{no, x0, d, hd, fr, rk, en, ro, hs, ws, nw, gb, mk, ml, wk}:
      hs

def raw_near(
  -c: St.Ctx, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +g: U32, +new: U32, +left: U32, +v: St.World, +ok: St.Ok<c, w, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}>, +nz: {U32.is_zero(left) == False{} : Bool}, +m: U32, +a: U32, +b: U32, +c3: U32, +k: U32, +l: U32,
  +ek: {U32.shrn(m, 27n) == k : U32}, +el: {S.Mask.loose(m) == l : U32}, +sk: B.Shape5<k>, +op: {St.Parts.ok(St.Ctx.checks(c), m, a, b, c3) == True{} : Bool}, +hash: U32
) -> Raw<c, w, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}, S.Mk.near(Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), U.U(1n+Kp.Len(w)), g, new, U32.sub(left, 1), St.wo(v), hash, m, a, b, c3, S.Ref.of(k, 0, l, new)), m, k, l, a, b, c3>:
  +h = U32.and(hash, mask)
  +first = S.Head.ref(P.At(S.Head, heads, h), g)
  +nf = Ch.head_num(St.Ctx.checks(c), w, g, P.At(S.Head, heads, h), P.at_all(S.Head, z => St.HeadOk<St.Ctx.checks(c), w, g, z>, heads, h, heads_ok(c, w, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}, ok)))
  %Equal.sym(Array<S.Head> & S.Head, Array.get(S.Head, Ar.arr(S.Head, heads), h), (Ar.arr(S.Head, heads), P.At(S.Head, heads, h)), P.get_is(S.Head, heads, h))
    : Raw<c, w, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}, S.Mk.new(S.Mk.look.at(_, Ar.arr(S.Row, rows), g, m, a, b, c3), mask, Ar.arr(S.Weak, weak), U.U(1n+Kp.Len(w)), g, new, U32.sub(left, 1), St.wo(v), h, m, a, b, c3, S.Ref.of(k, 0, l, new)), m, k, l, a, b, c3>
  raw_found(c, w, rows, heads, mask, weak, g, new, left, v, ok, nz, m, a, b, c3, k, l, ek, el, sk, op, S.Chain.from(Ar.arr(S.Row, rows), first, m, a, b, c3), Ch.from_ok(St.Ctx.checks(c), w, rows, St.ok_rows(c, w, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}, ok), first, m, a, b, c3, nf), h, first, nf)

# The term in the book
# --------------------

def raw_booked(
  -c: St.Ctx, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +g: U32, +new: U32, +left: U32, +v: St.World, +ok: St.Ok<c, w, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}>, +nz: {U32.is_zero(left) == False{} : Bool}, +m: U32, +a: U32, +b: U32, +c3: U32, +k: U32, +l: U32,
  +ek: {U32.shrn(m, 27n) == k : U32}, +el: {S.Mask.loose(m) == l : U32}, +sk: B.Shape5<k>, +op: {St.Parts.ok(St.Ctx.checks(c), m, a, b, c3) == True{} : Bool}, +hash: U32, none: Bool, +i: U32, ez: {U32.is_zero(i) == none : Bool}, q: Ch.Got<St.Ctx.checks(c), w, i, m, a, b, c3>
) -> Raw<c, w, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}, S.Mk.booked(S.Mk.book.if(none, St.wo(v), Ar.arr(S.Row, rows), i), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), U.U(1n+Kp.Len(w)), g, new, U32.sub(left, 1), hash, m, a, b, c3, S.Ref.of(k, 0, l, new)), m, k, l, a, b, c3>:
  match none:
    case False{}:
      raw_some(c, w, rows, heads, mask, weak, g, new, left, v, ok, nz, m, a, b, c3, k, l, ek, el, sk, op, i, q, ez)
    case True{}:
      raw_near(c, w, rows, heads, mask, weak, g, new, left, v, ok, nz, m, a, b, c3, k, l, ek, el, sk, op, hash)

def raw_hit(
  -c: St.Ctx, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +g: U32, +new: U32, +left: U32, +v: St.World, +ok: St.Ok<c, w, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}>, +nz: {U32.is_zero(left) == False{} : Bool}, +m: U32, +a: U32, +b: U32, +c3: U32, +k: U32, +l: U32,
  +ek: {U32.shrn(m, 27n) == k : U32}, +el: {S.Mask.loose(m) == l : U32}, +sk: B.Shape5<k>, +op: {St.Parts.ok(St.Ctx.checks(c), m, a, b, c3) == True{} : Bool}, +hash: U32, -x: S.Hit, q: Ch.HitOk<St.Ctx.checks(c), w, rows, x, m, a, b, c3>
) -> Raw<c, w, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}, S.Mk.booked(S.Mk.book.hit(x, St.wo(v)), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), U.U(1n+Kp.Len(w)), g, new, U32.sub(left, 1), hash, m, a, b, c3, S.Ref.of(k, 0, l, new)), m, k, l, a, b, c3>:
  match q:
    case Ch.HitOk{+i, e, g2}:
      %Equal.sym(S.Hit, x, S.Hit{Ar.arr(S.Row, rows), i}, e) : Raw<c, w, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}, S.Mk.booked(S.Mk.book.hit(_, St.wo(v)), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), U.U(1n+Kp.Len(w)), g, new, U32.sub(left, 1), hash, m, a, b, c3, S.Ref.of(k, 0, l, new)), m, k, l, a, b, c3>
      raw_booked(c, w, rows, heads, mask, weak, g, new, left, v, ok, nz, m, a, b, c3, k, l, ek, el, sk, op, hash, U32.is_zero(i), i, {==}, g2)

def book_ok(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>) -> Ar.All<S.Head, h => St.HeadOk<St.Ctx.checks(c), w, 1, h>, St.World.book(St.M.w(m))>:
  match ok:
    case St.Ok{no, x0, d, hd, fr, rk, en, ro, hs, ws, nw, gb, mk, ml, St.WorldOk{hb, dn, fd, fn, ln, de, sa, so}}:
      hb

def raw_far(
  -c: St.Ctx, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +g: U32, +new: U32, +left: U32, +v: St.World, +ok: St.Ok<c, w, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}>, +nz: {U32.is_zero(left) == False{} : Bool}, +m: U32, +a: U32, +b: U32, +c3: U32, +k: U32, +l: U32,
  +ek: {U32.shrn(m, 27n) == k : U32}, +el: {S.Mask.loose(m) == l : U32}, +sk: B.Shape5<k>, +op: {St.Parts.ok(St.Ctx.checks(c), m, a, b, c3) == True{} : Bool}, +hash: U32
) -> Raw<c, w, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}, S.Mk.far(St.wo(v), Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), U.U(1n+Kp.Len(w)), g, new, U32.sub(left, 1), hash, m, a, b, c3, S.Ref.of(k, 0, l, new)), m, k, l, a, b, c3>:
  match v:
    case St.World{+book, +bm, +defs, +same, +seen, +log, +logged, +turn, +mark, +wtop, +wera, +open}:
      +h = U32.and(hash, bm)
      +first = S.Head.ref(P.At(S.Head, book, h), 1)
      +nf = Ch.head_num(St.Ctx.checks(c), w, 1, P.At(S.Head, book, h), P.at_all(S.Head, z => St.HeadOk<St.Ctx.checks(c), w, 1, z>, book, h, book_ok(c, w, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}, ok)))
      %Equal.sym(Array<S.Head> & S.Head, Array.get(S.Head, Ar.arr(S.Head, book), h), (Ar.arr(S.Head, book), P.At(S.Head, book, h)), P.get_is(S.Head, book, h))
        : Raw<c, w, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}, S.Mk.booked(S.Mk.book_head(_, bm, Ar.arr(S.Def, defs), Ar.arr(S.Same, same), Ar.arr(U32, seen), Ar.arr(U32, log), logged, turn, mark, open, Ar.arr(S.Row, rows), m, a, b, c3), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), U.U(1n+Kp.Len(w)), g, new, U32.sub(left, 1), hash, m, a, b, c3, S.Ref.of(k, 0, l, new)), m, k, l, a, b, c3>
      raw_hit(c, w, rows, heads, mask, weak, g, new, left, v, ok, nz, m, a, b, c3, k, l, ek, el, sk, op, hash, S.Chain.from(Ar.arr(S.Row, rows), first, m, a, b, c3), Ch.from_ok(St.Ctx.checks(c), w, rows, St.ok_rows(c, w, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}, ok), first, m, a, b, c3, nf))

# All ways
# --------

def raw_dead(
  -c: St.Ctx, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +g: U32, +new: U32, +left: U32, +v: St.World, +ok: St.Ok<c, w, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}>, -m: U32, -a: U32, -b: U32, -c3: U32, -k: U32, -l: U32
) -> Raw<c, w, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}, (S.St{Ar.arr(S.Row, rows), 0, S.Stay{Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), U.U(1n+Kp.Len(w)), g, new, St.wo(v)}}, S.RFL()), m, k, l, a, b, c3>:
  +dd = Mk.or_true(Bool.not(U32.is_zero(left)))
  Raw{
    w, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, 0, v}, S.RFL(), {==}, Gr.fewer(c, w, rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v, ok, 0, K.le.of_zero(U32.to_nat(left)), dd),
    St.Later{Mg.Ext.same{{==}}, St.Kept.none{{==}}, {==}, {==}, {==}}, older_rfl(c, Mk.knows(c, w, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}, ok)), Gave.dead{{==}, {==}}, Grew.same{{==}}}

def raw_go(
  -c: St.Ctx, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +g: U32, +new: U32, +left: U32, +v: St.World, +ok: St.Ok<c, w, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}>, z: Bool, +nz: {U32.is_zero(left) == z : Bool}, far: Bool, +m: U32, +a: U32, +b: U32, +c3: U32, +k: U32, +l: U32,
  +ek: {U32.shrn(m, 27n) == k : U32}, +el: {S.Mask.loose(m) == l : U32}, +sk: B.Shape5<k>, +op: {St.Parts.ok(St.Ctx.checks(c), m, a, b, c3) == True{} : Bool}, +hash: U32
) -> Raw<c, w, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}, S.Mk.go(Bool.pick(Nat, z, 0n, Bool.pick(Nat, far, 1n, 2n)), Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), U.U(1n+Kp.Len(w)), g, new, U32.sub(left, 1), St.wo(v), hash, m, a, b, c3, S.Ref.of(k, 0, l, new)), m, k, l, a, b, c3>:
  match z far:
    case True{} _:
      raw_dead(c, w, rows, heads, mask, weak, g, new, left, v, ok, m, a, b, c3, k, l)
    case False{} True{}:
      raw_far(c, w, rows, heads, mask, weak, g, new, left, v, ok, nz, m, a, b, c3, k, l, ek, el, sk, op, hash)
    case False{} False{}:
      raw_near(c, w, rows, heads, mask, weak, g, new, left, v, ok, nz, m, a, b, c3, k, l, ek, el, sk, op, hash)

def parts_ok(-c: St.Ctx, -m: U32, -k: U32, ek: {U32.shrn(m, 27n) == k : U32}, -a: U32, -b: U32, -c3: U32,
  hn: {Bool.or(St.Ctx.checks(c), Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, c3))))) == True{} : Bool}, hk: {Bool.or(Bool.not(U32.is_eq(k, 24)), S.Ref.is_closed(b)) == True{} : Bool}
) -> {St.Parts.ok(St.Ctx.checks(c), m, a, b, c3) == True{} : Bool}:
  %Equal.sym(U32, U32.shrn(m, 27n), k, ek) : {Bool.and(Bool.or(St.Ctx.checks(c), Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, c3))))), Bool.or(Bool.not(U32.is_eq(_, 24)), S.Ref.is_closed(b))) == True{} : Bool}
  %Equal.sym(Bool, Bool.or(St.Ctx.checks(c), Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, c3))))), True{}, hn) : {Bool.and(_, Bool.or(Bool.not(U32.is_eq(k, 24)), S.Ref.is_closed(b))) == True{} : Bool}
  hk

def raw_mask(
  -c: St.Ctx, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +g: U32, +new: U32, +left: U32, +v: St.World, +ok: St.Ok<c, w, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}>, +q: U32, +a: U32, +b: U32, +c3: U32, +k: U32, +l: U32, +sk: B.Shape5<k>, mi: B.MaskIs<B.Mask.of(q, l, k), q, l, k>,
  hn: {Bool.or(St.Ctx.checks(c), Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, c3))))) == True{} : Bool}, hk: {Bool.or(Bool.not(U32.is_eq(k, 24)), S.Ref.is_closed(b)) == True{} : Bool}
) -> Raw<c, w, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}, S.Mk(St.st(St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}), k, q, a, b, c3, l), B.Mask.of(q, l, k), k, l, a, b, c3>:
  match mi:
    case B.MaskIs{+ek, el, eq, en}:
      raw_go(c, w, rows, heads, mask, weak, g, new, left, v, ok, U32.is_zero(left), {==}, U32.is_gt(new, U32.and(U32.or(a, U32.or(b, c3)), 2147483648)), B.Mask.of(q, l, k), a, b, c3, k, l, ek, el, sk,
        parts_ok(c, B.Mask.of(q, l, k), k, ek, a, b, c3, hn, hk), S.Hash.of(U32.or(k, U32.shln(q, 5n)), a, b, c3))

def en_ok(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>) -> {St.M.n(m) == U.U(1n+Kp.Len(w)) : U32}:
  match ok:
    case St.Ok{no, x0, d, hd, fr, rk, en, ro, hs, ws, nw, gb, mk, ml, wk}:
      en

def raw_live(
  -c: St.Ctx, -w: Mg.Rows, m: St.M, u: Gr.Live<c, w, m>, +q: U32, +a: U32, +b: U32, +c3: U32, +k: U32, +l: U32,
  hq: {S.Mask.keep(q) == q : U32}, fk: {B.Fits(5n, k) == True{} : Bool}, fl: {B.Fits(24n, l) == True{} : Bool},
  hn: {Bool.or(St.Ctx.checks(c), Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, c3))))) == True{} : Bool}, hk: {Bool.or(Bool.not(U32.is_eq(k, 24)), S.Ref.is_closed(b)) == True{} : Bool}
) -> Raw<c, w, m, S.Mk(St.st(m), k, q, a, b, c3, l), B.Mask.of(q, l, k), k, l, a, b, c3>:
  match m u:
    case St.M{+rows, +heads, +mask, +weak, +n, +g, +new, +left, +v} Gr.Live{+w1, e, +ok}:
      %e : Raw<c, _, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Mk(St.st(St.M{rows, heads, mask, weak, n, g, new, left, v}), k, q, a, b, c3, l), B.Mask.of(q, l, k), k, l, a, b, c3>
      +en = en_ok(c, w1, St.M{rows, heads, mask, weak, n, g, new, left, v}, ok)
      +sk = B.shape5(k, fk, B.bits(k))
      %Equal.sym(U32, n, U.U(1n+Kp.Len(w1)), en) : Raw<c, w1, St.M{rows, heads, mask, weak, _, g, new, left, v}, S.Mk(St.st(St.M{rows, heads, mask, weak, _, g, new, left, v}), k, q, a, b, c3, l), B.Mask.of(q, l, k), k, l, a, b, c3>
      raw_mask(c, w1, rows, heads, mask, weak, g, new, left, v, (%en : St.Ok<c, w1, St.M{rows, heads, mask, weak, _, g, new, left, v}>; ok), q, a, b, c3, k, l, sk, B.mask_is(q, l, k, hq, B.shape24(l, fl, B.bits(l)), sk), hn, hk)

# the number that S.Mk gives
def raw(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, +q: U32, +a: U32, +b: U32, +c3: U32, +k: U32, +l: U32,
  hq: {S.Mask.keep(q) == q : U32}, fk: {B.Fits(5n, k) == True{} : Bool}, fl: {B.Fits(24n, l) == True{} : Bool},
  hn: {Bool.or(St.Ctx.checks(c), Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, c3))))) == True{} : Bool}, hk: {Bool.or(Bool.not(U32.is_eq(k, 24)), S.Ref.is_closed(b)) == True{} : Bool}
) -> Raw<c, w, m, S.Mk(St.st(m), k, q, a, b, c3, l), B.Mask.of(q, l, k), k, l, a, b, c3>:
  raw_live(c, w, m, Gr.live(c, w, m, ok), q, a, b, c3, k, l, hq, fk, fl, hn, hk)
