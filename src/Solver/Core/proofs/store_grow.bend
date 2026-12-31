import Base
import ../../../Shared/leaf.bend as Lf
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
import ../store.bend as S
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store_keep.bend as Kp
import ./store_rows.bend as R

import ./store_fill.bend as Fi
import ../../../Shared/proofs/u32.bend as U321
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/proofs/nums.bend as Nu

# A state with fewer steps, and a finder that grows
# =================================================

# Numbers
# -------

def back(u: U32) -> {U.U(U32.to_nat(u)) == u : U32}:
  match u:
    case U32{+x}:
      Equal.trans(U32, U32.from_nat(N.to(Nu.n32(), x)), U32{N.from(Nu.n32(), N.to(Nu.n32(), x))}, U32{x}, N.u32.from(N.to(Nu.n32(), x)), Equal.cong(Word(Nu.n32()), U32, y => U32{y}, N.from(Nu.n32(), N.to(Nu.n32(), x)), x, Q.inc.to(Nu.n32(), x)))

def lt_u32(a: U32, b: U32, h: Bo.True(St.Lt(a, b))) -> Bo.True(U32.is_lt(a, b)):
  match a b:
    case U32{+x} U32{+y}:
      %Equal.sym(Cmp, Word.cmp(Nu.n32(), x, y), Nat.cmp(N.to(Nu.n32(), x), N.to(Nu.n32(), y)), Q.cmp.to(Nu.n32(), x, y)) : Bo.True(Cmp.is_lt(_))
      h

def nat_back(u: U32) -> {N.to(Nu.n32(), N.from(Nu.n32(), U32.to_nat(u))) == U32.to_nat(u) : Nat}:
  match u:
    case U32{+x}:
      Equal.cong(Word(Nu.n32()), Nat, y => N.to(Nu.n32(), y), N.from(Nu.n32(), N.to(Nu.n32(), x)), x, Q.inc.to(Nu.n32(), x))

def nat_ok(+u: U32) -> Bo.True(N.fits(Nu.n32(), U32.to_nat(u))):
  N.eq.fits(Nu.n32(), U32.to_nat(u), nat_back(u))

def inc_lt(+g: U32, h: Bo.True(St.Lt(g, 4294967290))) -> Bo.True(St.Lt(g, U32.inc(g))):
  +q = U32.to_nat(g)
  +f = Equal.trans(Bool, N.fits(Nu.n32(), 1n+q), U32.is_lt(U.U(q), 4294967295), True{}, Equal.sym(Bool, U32.is_lt(U.U(q), 4294967295), N.fits(Nu.n32(), 1n+q), Q.below.top(q, nat_ok(g))),
    (%Equal.sym(U32, U.U(q), g, back(g)) : Bo.True(U32.is_lt(_, 4294967295)); Q.lt.trans(g, 4294967290, 4294967295, lt_u32(g, 4294967290, h), {==})))
  %back(g) : Bo.True(Nat.is_lt(q, U32.to_nat(U32.inc(_))))
  %Equal.sym(Nat, U32.to_nat(U.U(1n+q)), 1n+q, U321.to.from(1n+q, f)) : Bo.True(Nat.is_lt(q, _))
  K.le.lt(q, 1n+q, K.le.refl(1n+q))

def pred_go(n: Nat, -l: U32, +e: {U.U(n) == l : U32}, f: Bo.True(N.fits(Nu.n32(), n)), nz: Bo.False(U32.is_zero(l))) -> {n == 1n+U32.to_nat(U32.sub(l, 1)) : Nat}:
  match n:
    case 0n:
      Ar.no({0n == 1n+U32.to_nat(U32.sub(l, 1)) : Nat}, Equal.sym(Bool, True{}, False{}, (%Equal.sym(U32, 0, l, e) : Bo.False(U32.is_zero(_)); nz)))
    case 1n++p:
      %e : {1n+p == 1n+U32.to_nat(U32.sub(_, 1)) : Nat}
      %Equal.sym(U32, U32.sub(U.U(1n+p), 1), U.U(p), U321.succ.pred(p)) : {1n+p == 1n+U32.to_nat(_) : Nat}
      %Equal.sym(Nat, U32.to_nat(U.U(p)), p, U321.to.from(p, N.fits.part(1n, Nu.n32(), p, f))) : {1n+p == 1n+_ : Nat}
      {==}

# one step less
def pred(+l: U32, nz: Bo.False(U32.is_zero(l))) -> {U32.to_nat(l) == 1n+U32.to_nat(U32.sub(l, 1)) : Nat}:
  pred_go(U32.to_nat(l), l, back(l), nat_ok(l), nz)

def dead_same(b: Bool) -> Bo.True(Bool.or(Bool.not(b), b)):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def len_lt(+a: Nat, +b: Nat, +z: Nat, h: Bo.True(Nat.is_le(Nat.add(1n+a, b), z))) -> Bo.True(Nat.is_lt(a, z)):
  K.le.lt(a, z, K.le.trans(1n+a, Nat.add(1n+a, b), z, K.le.add(1n+a, b), h))

# Rows that are live
# ------------------

type Live<-c: St.Ctx, -w: Mg.Rows, -m: St.M> is Data:
  Live{u: Mg.Rows, e: {u == w : Mg.Rows}, ok: St.Ok<c, u, m>}

def live(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>) -> Live<c, w, m>:
  match ok:
    case St.Ok{no, x0, +d, hd, fr, St.Rows.Held{+u, +e, rk}, en, ro, hs, ws, nw, gb, mk, ml, wk}:
      Live{u, e, (%Equal.sym(Mg.Rows, u, w, e) : St.Ok<c, _, m>; St.Ok{no, x0, d, hd, fr, St.Rows.Held{u, e, rk}, en, ro, hs, ws, nw, gb, mk, ml, wk})}

# Fewer steps
# -----------

# the checker must not compare these by their values: it would count to the literal
def small_same(-m: St.M, -m2: St.M, +ek: {St.M.mask(m) == St.M.mask(m2) : U32}, eg: {St.M.g(m) == St.M.g(m2) : U32}, h: Bo.True(Bool.or(Bool.not(U32.is_eq(St.M.mask(m), S.Mask.small())), St.Lt(St.M.g(m), 4294967290)))) -> Bo.True(Bool.or(Bool.not(U32.is_eq(St.M.mask(m2), S.Mask.small())), St.Lt(St.M.g(m2), 4294967290))):
  %ek : Bo.True(Bool.or(Bool.not(U32.is_eq(_, S.Mask.small())), St.Lt(St.M.g(m2), 4294967290)))
  %eg : Bo.True(Bool.or(Bool.not(U32.is_eq(St.M.mask(m), S.Mask.small())), St.Lt(_, 4294967290)))
  h

def ro_less(+a: Nat, +b: Nat, +b2: Nat, +z: Nat, h: Bo.True(Nat.is_le(Nat.add(a, b), z)), g: Bo.True(Nat.is_le(b2, b))) -> Bo.True(Nat.is_le(Nat.add(a, b2), z)):
  K.le.trans(Nat.add(a, b2), Nat.add(a, b), z, K.le.mono(a, b2, b, g), h)

def based_left(-c: St.Ctx, -w: Mg.Rows, -rows: Lf.Leaf<S.Row>, -heads: Lf.Leaf<S.Head>, -mask: U32, -weak: Lf.Leaf<S.Weak>, -n: U32, -g: U32, -new: U32, -left: U32, -left2: U32, -v: St.World, p: St.Based<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}>) -> St.Based<c, w, St.M{rows, heads, mask, weak, n, g, new, left2, v}>:
  match p:
    case St.Based.read{e, fr, eg, zw, zs, zb, uc, mz, nc, ze}:
      St.Based.read{e, fr, eg, zw, zs, zb, uc, mz, nc, ze}
    case St.Based.check{e, fr, et, tm, b0, ob, dn, fd, fn, ln, de}:
      St.Based.check{e, fr, et, tm, b0, ob, dn, fd, fn, ln, de}

# the next row is the same one, with fewer steps
def ro_based(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ml: St.Based<c, w, m>, +M: Nat, +u: Mg.Rows, +b: Nat, +b2: Nat, +z: Nat, h: Bo.True(Nat.is_le(Nat.add(St.Next(St.Ctx.checks(c), M, u), b), z)), g: Bo.True(Nat.is_le(b2, b))) -> Bo.True(Nat.is_le(Nat.add(St.Next(St.Ctx.checks(c), M, u), b2), z)):
  match ml:
    case St.Based.read{+e, _, _, _, _, _, _, _, _, _}:
      %Equal.sym(Bool, St.Ctx.checks(c), False{}, e) : Bo.True(Nat.is_le(Nat.add(St.Next(_, M, u), b2), z))
      ro_less(St.Next(False{}, M, u), b, b2, z, (%e : Bo.True(Nat.is_le(Nat.add(St.Next(_, M, u), b), z)); h), g)
    case St.Based.check{+e, _, _, _, _, _, _, _, _, _, _}:
      %Equal.sym(Bool, St.Ctx.checks(c), True{}, e) : Bo.True(Nat.is_le(Nat.add(St.Next(_, M, u), b2), z))
      ro_less(St.Next(True{}, M, u), b, b2, z, (%e : Bo.True(Nat.is_le(Nat.add(St.Next(_, M, u), b), z)); h), g)

def fewer(
  -c: St.Ctx, -w: Mg.Rows, +rows: Lf.Leaf<S.Row>, +heads: Lf.Leaf<S.Head>, +mask: U32, +weak: Lf.Leaf<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32, +v: St.World, ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}>, +left2: U32,
  hl: Bo.True(Nat.is_le(U32.to_nat(left2), U32.to_nat(left))), +dd: Kp.Dead(St.M{rows, heads, mask, weak, n, g, new, left, v}, St.M{rows, heads, mask, weak, n, g, new, left2, v})
) -> St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left2, v}>:
  match ok:
    case St.Ok{no, x0, +d, hd, fr, St.Rows.Held{+u, +eu, rk}, en, ro, hs, ws, nw, gb, mk, +ml, wk}:
      St.Ok{
        no, x0, d, hd, fr, St.Rows.Held{u, eu, rk}, en,
        (%eu : Bo.True(Nat.is_le(Nat.add(St.Next(St.Ctx.checks(c), U32.to_nat(St.World.mark(v)), _), U32.to_nat(left2)), P.Pow(d)));
         ro_based(c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, ml, U32.to_nat(St.World.mark(v)), u, U32.to_nat(left), U32.to_nat(left2), P.Pow(d), (%Equal.sym(Mg.Rows, u, w, eu) : Bo.True(Nat.is_le(Nat.add(St.Next(St.Ctx.checks(c), U32.to_nat(St.World.mark(v)), _), U32.to_nat(left)), P.Pow(d))); ro), hl)),
        hs, Kp.weaks_up(St.Ctx.N(c), St.Ctx.ds(c), w, w, Mg.Ext.same{{==}}, g, g, Kp.Stamp.same{{==}}, St.M{rows, heads, mask, weak, n, g, new, left, v}, St.M{rows, heads, mask, weak, n, g, new, left2, v}, dd, weak, ws), nw, small_same(St.M{rows, heads, mask, weak, n, g, new, left, v}, St.M{rows, heads, mask, weak, n, g, new, left2, v}, {==}, {==}, gb), mk,
        based_left(c, w, rows, heads, mask, weak, n, g, new, left, left2, v, ml),
        Kp.world_up(St.Ctx.checks(c), St.Ctx.N(c), St.Ctx.ds(c), w, w, Mg.Ext.same{{==}}, St.M{rows, heads, mask, weak, n, g, new, left, v}, St.M{rows, heads, mask, weak, n, g, new, left2, v}, Kp.Stamp.same{{==}}, dd, v, wk)}

# The finder grows
# ----------------

type Grown<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & U32, -t: U32> is Data:
  Grown{m2: St.M, e: {r == (St.st(m2), t) : S.St & U32}, ok: St.Ok<c, w, m2>, la: St.Later<w, m, w, m2>}

def mark_is(v: St.World) -> {S.World.mark(St.wo(v)) == (St.wo(v), St.World.mark(v)) : S.World & U32}:
  match v:
    case St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}:
      {==}

def grow_filled(
  -c: St.Ctx, +w: Mg.Rows, +rows: Lf.Leaf<S.Row>, +heads: Lf.Leaf<S.Head>, +mask: U32, +weak: Lf.Leaf<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32, +v: St.World, +t: U32,
  +hc: Bo.True(St.Ctx.checks(c)), ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}>, +hg: Bo.True(St.Lt(g, U32.inc(g))),
  -d2: Nat, +ed: {d2 == St.Ctx.d(c) : Nat}, -r: Array<S.Row> & Array<S.Head>, f: Fi.Filled<U32.to_nat(St.World.mark(v)), w, d2, U32.inc(g), r>
) -> Grown<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Finder.grown(r, Ar.arr(S.Weak, weak), n, U32.inc(g), new, left, St.wo(v), t), t>:
  match ok f:
    case St.Ok{no, x0, +d, St.Room{+hd, +eh}, fr, rk, en, ro, hs, ws, nw, gb, mk, St.Based.read{e, _, _, _, _, _, _, _, _, _}, wk} _:
      Ar.no(Grown<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Finder.grown(r, Ar.arr(S.Weak, weak), n, U32.inc(g), new, left, St.wo(v), t), t>, Equal.trans(Bool, False{}, St.Ctx.checks(c), True{}, Equal.sym(Bool, St.Ctx.checks(c), False{}, e), hc))
    case St.Ok{no, x0, +d, St.Room{+hd, +eh}, fr, rk, en, ro, hs, ws, nw, gb, mk, St.Based.check{e, _, et, tm, b0, ob, dn, fd, fn, ln, de}, wk} Fi.Filled{+rows2, +heads2, er, +fr2, rk2, hs2}:
      %Equal.sym(Array<S.Row> & Array<S.Head>, r, (Ar.arr(S.Row, rows2), Ar.arr(S.Head, heads2)), er) : Grown<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Finder.grown(_, Ar.arr(S.Weak, weak), n, U32.inc(g), new, left, St.wo(v), t), t>
      +m2 = {St.M{rows2, heads2, S.Mask.large(), weak, n, U32.inc(g), new, left, v} : St.M}
      +s = {Kp.Stamp.more{hg} : Kp.Stamp<g, U32.inc(g)>}
      Grown{
        m2, {==},
        St.Ok{
          no, x0, d, St.Room{hd, eh},
          (%Equal.sym(Nat, d, St.Ctx.d(c), eh) : P.Full(S.Row, _, rows2); %ed : P.Full(S.Row, _, rows2); fr2),
          St.Rows.Held{w, {==}, (%Equal.sym(Bool, St.Ctx.checks(c), True{}, hc) : St.Rows.Ok(_, U32.to_nat(St.World.mark(v)), w, w, rows2); rk2)}, en, ro,
          (%Equal.sym(Bool, St.Ctx.checks(c), True{}, hc) : Ar.All<S.Head, h => St.HeadOk<_, w, U32.inc(g), h>, heads2>; hs2),
          Kp.weaks_up(St.Ctx.N(c), St.Ctx.ds(c), w, w, Mg.Ext.same{{==}}, g, U32.inc(g), s, St.M{rows, heads, mask, weak, n, g, new, left, v}, m2, dead_same(U32.is_zero(left)), weak, ws), nw, {==}, {==},
          St.Based.check{
            e, (%ed : P.Full(S.Row, _, rows2); fr2), et, tm, b0, ob, dn, fd, fn, ln, de},
          Kp.world_up(St.Ctx.checks(c), St.Ctx.N(c), St.Ctx.ds(c), w, w, Mg.Ext.same{{==}}, St.M{rows, heads, mask, weak, n, g, new, left, v}, m2, s, dead_same(U32.is_zero(left)), v, wk)},
        St.Later{Mg.Ext.same{{==}}, St.Kept.same{{==}}, {==}, {==}, {==}}}

# the finder is filled from the rows of the book on
# the rows of a check, from its first one on
def bounds_of(+M: Nat, +w: Mg.Rows, +d: Nat, +l: Nat, ro: Bo.True(Nat.is_le(Nat.add(Nat.add(St.Nc(w), M), l), P.Pow(d))), tm: Bo.True(Nat.is_le(1n+St.Nb(w), M))) -> Fi.Bounds<M, w, d>:
  +hc = K.le.trans(Nat.add(St.Nc(w), M), Nat.add(Nat.add(St.Nc(w), M), l), P.Pow(d), K.le.add(Nat.add(St.Nc(w), M), l), ro)
  +hm = K.le.trans(M, Nat.add(St.Nc(w), M), P.Pow(d), K.le.right(St.Nc(w), M), hc)
  +lt = K.le.lt(St.Nb(w), M, tm)
  Fi.Bounds{R.lt_le_lt(St.Nb(w), M, P.Pow(d), lt, hm), hc, lt}

# the finder is filled from the first row of the check on
def grow_parts(
  -c: St.Ctx, +w: Mg.Rows, +rows: Lf.Leaf<S.Row>, +heads: Lf.Leaf<S.Head>, +mask: U32, +weak: Lf.Leaf<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32, +v: St.World, +t: U32, ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}>, +hg: Bo.True(St.Lt(g, U32.inc(g))), +hc: Bo.True(St.Ctx.checks(c)), hl: Bo.True(Nat.is_lt(0n, St.Nc(w))),
  +ok2: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}>
) -> Grown<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Finder.grow(True{}, Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, new, left, St.wo(v), t), t>:
  match ok:
    case St.Ok{no, x0, +d, St.Room{+hd, +eh}, fr, rk, en, ro, hs, ws, nw, gb, mk, St.Based.read{e, _, _, _, _, _, _, _, _, _}, wk}:
      Ar.no(Grown<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Finder.grow(True{}, Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, new, left, St.wo(v), t), t>, Equal.trans(Bool, False{}, St.Ctx.checks(c), True{}, Equal.sym(Bool, St.Ctx.checks(c), False{}, e), hc))
    case St.Ok{no, x0, +d, St.Room{+hd, +eh}, fr, rk, +en, ro, hs, ws, nw, gb, mk, St.Based.check{e, _, et, tm, b0, ob, dn, fd, fn, ln, de}, wk}:
      +M = U32.to_nat(St.World.mark(v))
      %Equal.sym(S.World & U32, S.World.mark(St.wo(v)), (St.wo(v), St.World.mark(v)), mark_is(v)) : Grown<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Finder.grow.at(_, Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), Ar.arr(S.Weak, weak), n, g, new, left, t), t>
      %back(St.World.mark(v)) : Grown<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Finder.grown(S.Finder.fill(S.Steps.of(n), False{}, (Ar.arr(S.Row, rows), Ar.arr(S.Head, heads)), _, n, U32.inc(g), new), Ar.arr(S.Weak, weak), n, U32.inc(g), new, left, St.wo(v), t), t>
      %Equal.sym(U32, n, U.U(Nat.add(St.Nc(w), M)), (%hc : {n == U.U(St.Next(_, M, w)) : U32}; en)) : Grown<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Finder.grown(S.Finder.fill(S.Steps.of(n), False{}, (Ar.arr(S.Row, rows), Ar.arr(S.Head, heads)), U.U(M), _, U32.inc(g), new), Ar.arr(S.Weak, weak), n, U32.inc(g), new, left, St.wo(v), t), t>
      +nw2 : {new == 2147483648 : U32} = (%hc : {new == Bool.pick(U32, _, 2147483648, 0) : U32}; nw)
      %Equal.sym(U32, new, 2147483648, nw2) : Grown<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Finder.grown(S.Finder.fill(S.Steps.of(n), False{}, (Ar.arr(S.Row, rows), Ar.arr(S.Head, heads)), U.U(M), U.U(Nat.add(St.Nc(w), M)), U32.inc(g), _), Ar.arr(S.Weak, weak), n, U32.inc(g), new, left, St.wo(v), t), t>
      grow_filled(c, w, rows, heads, mask, weak, n, g, new, left, v, t, hc, ok2, hg, d, eh, S.Finder.fill(S.Steps.of(n), False{}, (Ar.arr(S.Row, rows), Ar.arr(S.Head, heads)), U.U(M), U.U(Nat.add(St.Nc(w), M)), U32.inc(g), 2147483648),
        Fi.fill_ok(S.Steps.of(n), False{}, M, w, d, hd, bounds_of(M, w, d, U32.to_nat(left), (%hc : Bo.True(Nat.is_le(Nat.add(St.Next(_, M, w), U32.to_nat(left)), P.Pow(d))); ro), tm), U32.inc(g), (Ar.arr(S.Row, rows), Ar.arr(S.Head, heads)),
          Fi.Filled{rows, heads, {==}, fr, (%hc : St.Rows.Ok(_, M, w, w, rows); St.rows_ok(St.Ctx.checks(c), M, w, rows, rk)),
            Kp.heads_up(True{}, w, w, Mg.Ext.same{{==}}, g, U32.inc(g), Kp.Stamp.more{hg}, heads, (%hc : Ar.All<S.Head, h => St.HeadOk<_, w, g, h>, heads>; hs))},
          0n, hl))

def or_no(b: Bool, -d: Bool, h: Bo.True(Bool.or(Bool.not(b), d)), e: Bo.True(b)) -> Bo.True(d):
  match b:
    case True{}:
      h
    case False{}:
      Ar.no(Bo.True(d), e)

# only a check has the small finder
def small_c(-c: St.Ctx, -w: Mg.Rows, +m: St.M, hf: Bo.True(U32.is_eq(St.M.mask(m), S.Mask.small())), ok: St.Ok<c, w, m>) -> Bo.True(St.Ctx.checks(c)):
  match ok:
    case St.Ok{no, x0, d, hd, fr, rk, en, ro, hs, ws, nw, gb, mk, ml, wk}:
      or_no(U32.is_eq(St.M.mask(m), S.Mask.small()), St.Ctx.checks(c), mk, hf)

def small_g(-c: St.Ctx, -w: Mg.Rows, +m: St.M, hf: Bo.True(U32.is_eq(St.M.mask(m), S.Mask.small())), ok: St.Ok<c, w, m>) -> Bo.True(St.Lt(St.M.g(m), 4294967290)):
  match ok:
    case St.Ok{no, x0, d, hd, fr, rk, en, ro, hs, ws, nw, gb, mk, ml, wk}:
      or_no(U32.is_eq(St.M.mask(m), S.Mask.small()), St.Lt(St.M.g(m), 4294967290), gb, hf)

def small_inc(-c: St.Ctx, -w: Mg.Rows, +m: St.M, hf: Bo.True(U32.is_eq(St.M.mask(m), S.Mask.small())), ok: St.Ok<c, w, m>) -> Bo.True(St.Lt(St.M.g(m), U32.inc(St.M.g(m)))):
  inc_lt(St.M.g(m), small_g(c, w, m, hf, ok))

def grow_ok(
  -c: St.Ctx, +w: Mg.Rows, +rows: Lf.Leaf<S.Row>, +heads: Lf.Leaf<S.Head>, +mask: U32, +weak: Lf.Leaf<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32, +v: St.World, +t: U32, +ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}>, full: Bool, +hf: Bo.True(Bool.or(Bool.not(full), U32.is_eq(mask, S.Mask.small()))), hl: Bo.True(St.Ctx.checks(c)) -> Bo.True(Nat.is_lt(0n, St.Nc(w)))
) -> Grown<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Finder.grow(full, Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, new, left, St.wo(v), t), t>:
  match full:
    case False{}:
      Grown{St.M{rows, heads, mask, weak, n, g, new, left, v}, {==}, ok, St.Later{Mg.Ext.same{{==}}, St.Kept.same{{==}}, {==}, {==}, {==}}}
    case True{}:
      grow_parts(c, w, rows, heads, mask, weak, n, g, new, left, v, t, ok, small_inc(c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, hf, ok), small_c(c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, hf, ok), hl(small_c(c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, hf, ok)), ok)
