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

# A term is made
# ==============

# Small facts
# -----------

def later_dead(a: Bool, b: Bool, c: Bool, h: {Bool.or(Bool.not(a), b) == True{} : Bool}, g: {Bool.or(Bool.not(b), c) == True{} : Bool}) -> {Bool.or(Bool.not(a), c) == True{} : Bool}:
  match a b:
    case False{} _:
      {==}
    case True{} True{}:
      g
    case True{} False{}:
      Ar.no({c == True{} : Bool}, h)

def later_trans(-w: Mg.Rows, +m: St.M, -w2: Mg.Rows, +m2: St.M, -w3: Mg.Rows, +m3: St.M, a: St.Later<w, m, w2, m2>, b: St.Later<w2, m2, w3, m3>) -> St.Later<w, m, w3, m3>:
  match a b:
    case St.Later{x, dd, em, eo} St.Later{x2, dd2, em2, eo2}:
      St.Later{
        Kp.ext_trans(w, w2, w3, x, x2), later_dead(U32.is_zero(St.M.left(m)), U32.is_zero(St.M.left(m2)), U32.is_zero(St.M.left(m3)), dd, dd2),
        Equal.trans(U32, St.World.mark(St.M.w(m3)), St.World.mark(St.M.w(m2)), St.World.mark(St.M.w(m)), em2, em),
        Equal.trans(Bool, St.World.open(St.M.w(m3)), St.World.open(St.M.w(m2)), St.World.open(St.M.w(m)), eo2, eo)}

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
    case St.Ok{no, x0, d, hd, fr, rk, en, ro, hs, ws, nw, gb, mk, St.Based.read{e, _, _, _, _, _}, wk}:
      Knows{False{}, Equal.sym(Bool, St.Ctx.checks(c), False{}, e)}
    case St.Ok{no, x0, d, hd, fr, rk, en, ro, hs, ws, nw, gb, mk, St.Based.check{e, _, _, _, _, _, _, _, _, _}, wk}:
      Knows{True{}, Equal.sym(Bool, St.Ctx.checks(c), True{}, e)}

# A new row
# ---------

def based_row(
  -c: St.Ctx, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +g: U32, +new: U32, +left: U32, +v: St.World, x0: Mg.Ext<St.Ctx.w0(c), w>, +d: Nat, +fr: P.Full(S.Row, d, rows), +hf: {N.fits(32n, P.Pow(d)) == True{} : Bool},
  +hp: {Nat.is_lt(1n+Kp.Len(w), P.Pow(d)) == True{} : Bool}, +y: S.Row, -heads2: Ar.Tree<S.Head>, -n2: U32, -left2: U32,
  fr2: P.Full(S.Row, St.Ctx.d(c), P.With(S.Row, rows, U.U(1n+Kp.Len(w)), y)), p: St.Based<c, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}>
) -> St.Based<c, St.M{P.With(S.Row, rows, U.U(1n+Kp.Len(w)), y), heads2, mask, weak, n2, g, new, left2, v}>:
  match p:
    case St.Based.read{e, fr, eg, zw, zs, zb}:
      St.Based.read{e, fr2, eg, zw, zs, zb}
    case St.Based.check{e, fr3, em, St.Rows.Held{+v0, +e0, r0}, hb, dn, fd, fn, ln, de}:
      +hl = {(%Equal.sym(Mg.Rows, v0, St.Ctx.w0(c), e0) : {Nat.is_le(Kp.Len(_), Kp.Len(w)) == True{} : Bool}; ext_len(St.Ctx.w0(c), w, x0)) : {Nat.is_le(Kp.Len(v0), Kp.Len(w)) == True{} : Bool}}
      St.Based.check{e, fr2, em, St.Rows.Held{v0, e0,
        R.write_ok(True{}, v0, v0, rows, d, fr, hf, Fi.le_lt(Kp.Len(v0), Kp.Len(w), P.Pow(d), hl, K.lt.pred(Kp.Len(w), P.Pow(d), hp)), 1n+Kp.Len(w), hp, y, r0,
          R.Write.new{K.le.lt(Kp.Len(v0), 1n+Kp.Len(w), hl)})}, hb, dn, fd, fn, ln, de}

# the state with the row, and the number t of it in the finder
def row_ok(
  -c: St.Ctx, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +g: U32, +new: U32, +left: U32, +v: St.World, ok: St.Ok<c, w, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}>, +nz: {U32.is_zero(left) == False{} : Bool}, +h: U32, +first: U32, nf: St.Num<St.Ctx.checks(c), w, first>,
  +m: U32, +a: U32, +b: U32, +c3: U32, op: {St.Parts.ok(St.Ctx.checks(c), m, a, b, c3) == True{} : Bool}, +t: U32, nt: St.Num<St.Ctx.checks(c), Con{Mg.Ent{U.U(1n+Kp.Len(w)), m, a, b, c3}, w}, t>
) -> St.Ok<c, Con{Mg.Ent{U.U(1n+Kp.Len(w)), m, a, b, c3}, w}, St.M{P.With(S.Row, rows, U.U(1n+Kp.Len(w)), S.Row{m, a, b, c3, first}), P.With(S.Head, heads, h, S.Head{g, t}), mask, weak, U32.inc(U.U(1n+Kp.Len(w))), g, new, U32.sub(left, 1), v}>:
  match ok:
    case St.Ok{no, +x0, +d, St.Room{+hd, +eh}, +fr, +rk, en, +ro, hs, ws, nw, gb, mk, ml, wk}:
      +e1 = {Mg.Ent{U.U(1n+Kp.Len(w)), m, a, b, c3} : Mg.Ent}
      +w2 = {Con{Mg.Ent{U.U(1n+Kp.Len(w)), m, a, b, c3}, w} : Mg.Rows}
      +y = {S.Row{m, a, b, c3, first} : S.Row}
      +i = U.U(1n+Kp.Len(w))
      +ro2 = ro_next(Kp.Len(w), left, P.Pow(d), nz, ro)
      +hp = Gr.len_lt(1n+Kp.Len(w), U32.to_nat(U32.sub(left, 1)), P.Pow(d), ro2)
      +hf = Kp.pow_fits(d, hd)
      +x = {Mg.Ext.more{e1, w, Mg.Ext.same{{==}}, {==}} : Mg.Ext<w, Con{Mg.Ent{U.U(1n+Kp.Len(w)), m, a, b, c3}, w}>}
      +fr2 = P.with_full(S.Row, d, rows, i, y, fr)
      +dd = dead_nz(left, U32.is_zero(U32.sub(left, 1)), nz)
      St.Ok{
        no, Mg.Ext.more{e1, w, x0, {==}}, d, St.Room{hd, eh}, fr2,
        St.Rows.Held{w2, {==}, St.Row.Ok{i, m, a, b, c3, first, {==}, {==}, P.with_same(S.Row, rows, i, y), op, Kp.num_up(St.Ctx.checks(c), w, w2, x, first, nf),
          Kp.rows_up(St.Ctx.checks(c), w, w, w2, x, P.With(S.Row, rows, i, y),
            R.write_ok(St.Ctx.checks(c), w, w, rows, d, fr, hf, K.lt.pred(Kp.Len(w), P.Pow(d), hp), 1n+Kp.Len(w), hp, y, St.rows_ok(St.Ctx.checks(c), w, rows, rk), R.Write.new{K.le.lt(Kp.Len(w), 1n+Kp.Len(w), K.le.refl(1n+Kp.Len(w)))}))}},
        {==}, ro2,
        P.with_all(S.Head, z => St.HeadOk<St.Ctx.checks(c), w2, g, z>, heads, h, S.Head{g, t}, Kp.heads_up(St.Ctx.checks(c), w, w2, x, g, g, Kp.Stamp.same{{==}}, heads, hs), St.HeadOk.now{t, {==}, nt}),
        Kp.weaks_up(St.Ctx.N(c), St.Ctx.ds(c), w, w2, x, g, g, Kp.Stamp.same{{==}}, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}, St.M{P.With(S.Row, rows, U.U(1n+Kp.Len(w)), S.Row{m, a, b, c3, first}), P.With(S.Head, heads, h, S.Head{g, t}), mask, weak, U32.inc(U.U(1n+Kp.Len(w))), g, new, U32.sub(left, 1), v}, dd, weak, ws), nw, Gr.small_same(St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}, St.M{P.With(S.Row, rows, U.U(1n+Kp.Len(w)), S.Row{m, a, b, c3, first}), P.With(S.Head, heads, h, S.Head{g, t}), mask, weak, U32.inc(U.U(1n+Kp.Len(w))), g, new, U32.sub(left, 1), v}, {==}, {==}, gb), mk,
        based_row(c, w, rows, heads, mask, weak, g, new, left, v, x0, d, fr, hf, hp, y, P.With(S.Head, heads, h, S.Head{g, t}), U32.inc(i), U32.sub(left, 1), (%eh : P.Full(S.Row, _, P.With(S.Row, rows, i, y)); fr2), ml),
        Kp.world_up(St.Ctx.checks(c), St.Ctx.N(c), St.Ctx.ds(c), w, w2, x, St.M{rows, heads, mask, weak, U.U(1n+Kp.Len(w)), g, new, left, v}, St.M{P.With(S.Row, rows, U.U(1n+Kp.Len(w)), S.Row{m, a, b, c3, first}), P.With(S.Head, heads, h, S.Head{g, t}), mask, weak, U32.inc(U.U(1n+Kp.Len(w))), g, new, U32.sub(left, 1), v}, Kp.Stamp.same{{==}}, dd, v, wk)}
