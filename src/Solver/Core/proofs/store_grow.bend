import Base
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

import ./store_fill.bend as Fi
import ../../../Shared/proofs/u32.bend as U321
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/double.bend as Do
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/proofs/lin.bend as L

# A state with fewer steps, and a finder that grows
# =================================================

# Numbers
# -------

# one step less
def pred(+l: U32, nz: K.No(U32.is_zero(l))) -> {U32.to_nat(l) == 1n+U32.to_nat(U32.sub(l, 1)) : Nat}:
  By.nat(U32.to_nat(l), n => @+e: {U.U(n) == l : U32} -> @f: K.Yes(N.fits(32n, n)) -> {n == 1n+U32.to_nat(U32.sub(l, 1)) : Nat}, +e => f => K.ff({0n == 1n+U32.to_nat(U32.sub(l, 1)) : Nat}, Equal.sym(Bool, True{}, False{}, (%Equal.sym(U32, 0, l, e) : K.No(U32.is_zero(_)); nz))), +p => e => f => (%e : {1n+p == 1n+U32.to_nat(U32.sub(_, 1)) : Nat}; %Equal.sym(U32, U32.sub(U.U(1n+p), 1), U.U(p), U321.succ.pred(p)) : {1n+p == 1n+U32.to_nat(_) : Nat}; %Equal.sym(Nat, U32.to_nat(U.U(p)), p, U321.to.from(p, N.fits.part(1n, 32n, p, f))) : {1n+p == 1n+_ : Nat}; {==}))(U321.back(l))(Do.fits.u32(l))

# Rows that are live
# ------------------

type Live<-c: St.Ctx, -w: Mg.Rows, -m: St.M> is Data:
  Live{u: Mg.Rows, e: {u == w : Mg.Rows}, ok: St.Ok<c, u, m>}

def live(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>) -> Live<c, w, m>:
  match ok:
    case St.Ok{_, _, +d, _, _, St.Rows.Held{+u, +e, _}, _, _, _, _, _, _, _, _, _}:
      Live{u, e, (%Equal.sym(Mg.Rows, u, w, e) : St.Ok<c, _, m>; ok)}

# Fewer steps
# -----------

# the checker must not compare these by their values: it would count to the literal
def small_same(-m: St.M, -m2: St.M, +ek: {St.M.mask(m) == St.M.mask(m2) : U32}, eg: {St.M.g(m) == St.M.g(m2) : U32}, h: K.Yes(Bool.or(Bool.not(St.is_eq.small(m)), St.Lt(St.M.g(m), 4294967290)))) -> K.Yes(Bool.or(Bool.not(St.is_eq.small(m2)), St.Lt(St.M.g(m2), 4294967290))):
  %ek : K.Yes(Bool.or(Bool.not(U32.is_eq(_, S.Mask.small())), St.Lt(St.M.g(m2), 4294967290)))
  %eg : K.Yes(Bool.or(Bool.not(St.is_eq.small(m)), St.Lt(_, 4294967290)))
  h

def ro_less(+a: Nat, +b: Nat, +b2: Nat, +z: Nat, h: K.Yes.of6(a, b, z), g: K.Yes(Nat.is_le(b2, b))) -> K.Yes.of6(a, b2, z):
  K.le.trans(Nat.add(a, b2), Nat.add(a, b), z, K.le.mono(a, b2, b, g), h)

def based_left(-c: St.Ctx, -w: Mg.Rows, -rows: Ar.Tree<S.Row>, -heads: Ar.Tree<S.Head>, -mask: U32, -weak: Ar.Tree<S.Weak>, -n: U32, -g: U32, -new: U32, -left: U32, -left2: U32, -v: St.World, p: St.Based<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}>) -> St.Based<c, w, St.M{rows, heads, mask, weak, n, g, new, left2, v}>:
  match p:
    case St.Based.read{_, _, _, _, _, _, _, _, _, _}:
      p
    case St.Based.check{_, _, _, _, _, _, _, _, _, _, _}:
      p

# the next row is the same one, with fewer steps
def ro_based(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ml: St.Based<c, w, m>, +M: Nat, +u: Mg.Rows, +b: Nat, +b2: Nat, +z: Nat, h: K.Yes(Nat.is_le(Nat.add(St.Next(St.Ctx.checks(c), M, u), b), z)), g: K.Yes(Nat.is_le(b2, b))) -> K.Yes(Nat.is_le(Nat.add(St.Next(St.Ctx.checks(c), M, u), b2), z)):
  match ml:
    case St.Based.read{+e, _, _, _, _, _, _, _, _, _}:
      %Equal.sym(Bool, St.Ctx.checks(c), False{}, e) : K.Yes(Nat.is_le(Nat.add(St.Next(_, M, u), b2), z))
      ro_less(St.Next(False{}, M, u), b, b2, z, (%e : K.Yes(Nat.is_le(Nat.add(St.Next(_, M, u), b), z)); h), g)
    case St.Based.check{+e, _, _, _, _, _, _, _, _, _, _}:
      %Equal.sym(Bool, St.Ctx.checks(c), True{}, e) : K.Yes(Nat.is_le(Nat.add(St.Next(_, M, u), b2), z))
      ro_less(St.Next(True{}, M, u), b, b2, z, (%e : K.Yes(Nat.is_le(Nat.add(St.Next(_, M, u), b), z)); h), g)

def fewer(
  -c: St.Ctx, -w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32, +v: St.World, ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}>, +left2: U32,
  hl: K.Yes(Nat.is_le(U32.to_nat(left2), U32.to_nat(left))), +dd: Kp.Dead(St.M{rows, heads, mask, weak, n, g, new, left, v}, St.M{rows, heads, mask, weak, n, g, new, left2, v})
) -> St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left2, v}>:
  match ok:
    case St.Ok{no, x0, +d, hd, fr, St.Rows.Held{+u, +eu, rk}, en, ro, hs, ws, nw, gb, mk, +ml, wk}:
      St.Ok{
        no, x0, d, hd, fr, St.Rows.Held{u, eu, rk}, en,
        (%eu : K.Yes(Nat.is_le(Nat.add(St.Next(St.Ctx.checks(c), U32.to_nat(St.World.mark(v)), _), U32.to_nat(left2)), P.Pow(d)));
         ro_based(c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, ml, U32.to_nat(St.World.mark(v)), u, U32.to_nat(left), U32.to_nat(left2), P.Pow(d), (%Equal.sym(Mg.Rows, u, w, eu) : K.Yes(Nat.is_le(Nat.add(St.Next(St.Ctx.checks(c), U32.to_nat(St.World.mark(v)), _), U32.to_nat(left)), P.Pow(d))); ro), hl)),
        hs, Kp.weaks_up(St.Ctx.N(c), St.Ctx.ds(c), w, w, Mg.Ext.same{{==}}, g, g, Kp.Stamp.same{{==}}, St.M{rows, heads, mask, weak, n, g, new, left, v}, St.M{rows, heads, mask, weak, n, g, new, left2, v}, dd, weak, ws), nw, small_same(St.M{rows, heads, mask, weak, n, g, new, left, v}, St.M{rows, heads, mask, weak, n, g, new, left2, v}, {==}, {==}, gb), mk,
        based_left(c, w, rows, heads, mask, weak, n, g, new, left, left2, v, ml),
        Kp.world_up(St.Ctx.checks(c), St.Ctx.N(c), St.Ctx.ds(c), w, w, Mg.Ext.same{{==}}, St.M{rows, heads, mask, weak, n, g, new, left, v}, St.M{rows, heads, mask, weak, n, g, new, left2, v}, Kp.Stamp.same{{==}}, dd, v, wk)}

# The finder grows
# ----------------

type Grown<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & U32, -t: U32> is Data:
  Grown{m2: St.M, e: {r == (St.st(m2), t) : S.St & U32}, ok: St.Ok<c, w, m2>, la: St.Later<w, m, w, m2>}

def grow_filled(
  -c: St.Ctx, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32, +v: St.World, +t: U32,
  +hc: K.Yes(St.Ctx.checks(c)), ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}>, +hg: K.Yes(St.Lt(g, U32.inc(g))),
  -d2: Nat, +ed: {d2 == St.Ctx.d(c) : Nat}, -r: Array<S.Row> & Array<S.Head>, f: Fi.Filled<U32.to_nat(St.World.mark(v)), w, d2, U32.inc(g), r>
) -> Grown<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Finder.grown(r, Ar.arr(S.Weak, weak), n, U32.inc(g), new, left, St.wo(v), t), t>:
  match ok f:
    case St.Ok{_, _, _, St.Room{_, _}, _, _, _, _, _, _, _, _, _, St.Based.read{e, _, _, _, _, _, _, _, _, _}, _} _:
      K.ff(Grown<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Finder.grown(r, Ar.arr(S.Weak, weak), n, U32.inc(g), new, left, St.wo(v), t), t>, (%e : {_ == True{} : Bool}; hc))
    case St.Ok{no, x0, +d, St.Room{+hd, +eh}, _, _, en, ro, _, ws, nw, _, _, St.Based.check{e, _, et, tm, b0, ob, dn, fd, fn, ln, de}, wk} Fi.Filled{+rows2, +heads2, er, +fr2, rk2, hs2}:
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
          Kp.weaks_up(St.Ctx.N(c), St.Ctx.ds(c), w, w, Mg.Ext.same{{==}}, g, U32.inc(g), s, St.M{rows, heads, mask, weak, n, g, new, left, v}, m2, Bo.not.or(U32.is_zero(left)), weak, ws), nw, {==}, {==},
          St.Based.check{
            e, (%ed : P.Full(S.Row, _, rows2); fr2), et, tm, b0, ob, dn, fd, fn, ln, de},
          Kp.world_up(St.Ctx.checks(c), St.Ctx.N(c), St.Ctx.ds(c), w, w, Mg.Ext.same{{==}}, St.M{rows, heads, mask, weak, n, g, new, left, v}, m2, s, Bo.not.or(U32.is_zero(left)), v, wk)},
        St.Later{Mg.Ext.same{{==}}, St.Kept.same{{==}}, {==}, {==}, {==}}}

# the finder is filled from the first row of the check on
def grow_parts(
  -c: St.Ctx, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32, +v: St.World, +t: U32, ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}>, +hg: K.Yes(St.Lt(g, U32.inc(g))), +hc: K.Yes(St.Ctx.checks(c)), hl: K.Yes(Nat.is_lt(0n, St.Nc(w))),
  +ok2: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}>
) -> Grown<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Finder.grow(True{}, Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, new, left, St.wo(v), t), t>:
  match ok:
    case St.Ok{_, _, _, St.Room{_, _}, _, _, _, _, _, _, _, _, _, St.Based.read{e, _, _, _, _, _, _, _, _, _}, _}:
      K.ff(Grown<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Finder.grow(True{}, Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, new, left, St.wo(v), t), t>, (%e : {_ == True{} : Bool}; hc))
    case St.Ok{_, _, +d, St.Room{+hd, +eh}, fr, rk, +en, ro, hs, _, nw, _, _, St.Based.check{_, _, _, tm, _, _, _, _, _, _, _}, _}:
      -t3 = Ar.arr(S.Weak, weak)
      -t2 = Ar.arr(S.Row, rows)
      -t1 = Ar.arr(S.Head, heads)
      +M = U32.to_nat(St.World.mark(v))
      -t4 = U.U(Nat.add(St.Nc(w), M))
      %Equal.sym(S.World & U32, S.World.mark(St.wo(v)), (St.wo(v), St.World.mark(v)), {\{St.World: _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => {==}; \{}} : @v2: St.World -> {S.World.mark(St.wo(v2)) == (St.wo(v2), St.World.mark(v2)) : S.World & U32}}(v)) : Grown<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Finder.grow.at(_, t2, t1, t3, n, g, new, left, t), t>
      %U321.back(St.World.mark(v)) : Grown<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Finder.grown(S.Finder.fill(S.Steps.of(n), False{}, (t2, t1), _, n, U32.inc(g), new), t3, n, U32.inc(g), new, left, St.wo(v), t), t>
      %Equal.sym(U32, n, t4, (%hc : {n == U.U(St.Next(_, M, w)) : U32}; en)) : Grown<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Finder.grown(S.Finder.fill(S.Steps.of(n), False{}, (t2, t1), U.U(M), _, U32.inc(g), new), t3, n, U32.inc(g), new, left, St.wo(v), t), t>
      +nw2 : {new == 2147483648 : U32} = (%hc : {new == Bool.pick(U32, _, 2147483648, 0) : U32}; nw)
      %Equal.sym(U32, new, 2147483648, nw2) : Grown<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Finder.grown(S.Finder.fill(S.Steps.of(n), False{}, (t2, t1), U.U(M), t4, U32.inc(g), _), t3, n, U32.inc(g), new, left, St.wo(v), t), t>
      grow_filled(c, w, rows, heads, mask, weak, n, g, new, left, v, t, hc, ok2, hg, d, eh, S.Finder.fill(S.Steps.of(n), False{}, (t2, t1), U.U(M), t4, U32.inc(g), 2147483648),
        Fi.fill_ok(S.Steps.of(n), False{}, M, w, d, hd, (+hc2 = K.le.trans(Nat.add(St.Nc(w), M), Nat.add(Nat.add(St.Nc(w), M), U32.to_nat(left)), P.Pow(d), K.le.add(Nat.add(St.Nc(w), M), U32.to_nat(left)), (%hc : K.Yes(Nat.is_le(Nat.add(St.Next(_, M, w), U32.to_nat(left)), P.Pow(d))); ro)); +hm = K.le.trans(M, Nat.add(St.Nc(w), M), P.Pow(d), L.le.up(St.Nc(w), M), hc2); +lt = K.le.lt(St.Nb(w), M, tm); Fi.Bounds{K.lt.le.lt(St.Nb(w), M, P.Pow(d), lt, hm), hc2, lt}), U32.inc(g), (t2, t1),
          Fi.Filled{rows, heads, {==}, fr, (%hc : St.Rows.Ok(_, M, w, w, rows); St.rows_ok(St.Ctx.checks(c), M, w, rows, rk)),
            Kp.heads_up(True{}, w, w, Mg.Ext.same{{==}}, g, U32.inc(g), Kp.Stamp.more{hg}, heads, (%hc : Ar.All<S.Head, h => St.HeadOk<_, w, g, h>, heads>; hs))},
          0n, hl))

# only a check has the small finder
def small_c(-c: St.Ctx, -w: Mg.Rows, +m: St.M, hf: K.Yes(St.is_eq.small(m)), ok: St.Ok<c, w, m>) -> K.Yes(St.Ctx.checks(c)):
  match ok:
    case St.Ok{_, _, _, _, _, _, _, _, _, _, _, _, mk, _, _}:
      K.or_no(St.is_eq.small(m), St.Ctx.checks(c), mk, hf)

def small_inc(-c: St.Ctx, -w: Mg.Rows, +m: St.M, hf: K.Yes(St.is_eq.small(m)), ok: St.Ok<c, w, m>) -> K.Yes(St.Lt(St.M.g(m), U32.inc(St.M.g(m)))):
  +q = U32.to_nat(St.M.g(m))
  +f = Equal.trans(Bool, N.fits(32n, 1n+q), U32.is_lt(U.U(q), 4294967295), True{}, Equal.sym(Bool, U32.is_lt(U.U(q), 4294967295), N.fits(32n, 1n+q), Q.below.top(q, Do.fits.u32(St.M.g(m)))), (%Equal.sym(U32, U.U(q), St.M.g(m), U321.back(St.M.g(m))) : K.Yes(U32.is_lt(_, 4294967295)); Q.lt.trans(St.M.g(m), 4294967290, 4294967295, {\{U32: +x => \{U32: +y => h2 => (%Equal.sym(Cmp, Word.cmp(32n, x, y), Nat.cmp(N.to(32n, x), N.to(32n, y)), Q.cmp.to(32n, x, y)) : K.Yes(Cmp.is_lt(_)); h2); \{}}; \{}} : @a2: U32 -> @b2: U32 -> @h2: K.Yes(St.Lt(a2, b2)) -> K.Yes(U32.is_lt(a2, b2))}(St.M.g(m), 4294967290, {\{St.Ok: _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => gb => _ => _ => _ => K.or_no(St.is_eq.small(m), St.Lt(St.M.g(m), 4294967290), gb, hf); \{}} : @ok2: St.Ok<c, w, m> -> K.Yes(St.Lt(St.M.g(m), 4294967290))}(ok)), {==})))
  %U321.back(St.M.g(m)) : K.Yes(Nat.is_lt(q, U32.to_nat(U32.inc(_))))
  %Equal.sym(Nat, U32.to_nat(U.U(1n+q)), 1n+q, U321.to.from(1n+q, f)) : K.Yes(Nat.is_lt(q, _))
  K.lt.refl(q)

def grow_ok(
  -c: St.Ctx, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32, +v: St.World, +t: U32, +ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}>, full: Bool, +hf: K.Yes(Bool.or(Bool.not(full), U32.is_eq(mask, S.Mask.small()))), hl: K.Yes(St.Ctx.checks(c)) -> K.Yes(Nat.is_lt(0n, St.Nc(w)))
) -> Grown<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Finder.grow(full, Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, new, left, St.wo(v), t), t>:
  match full:
    case False{}:
      Grown{St.M{rows, heads, mask, weak, n, g, new, left, v}, {==}, ok, St.Later{Mg.Ext.same{{==}}, St.Kept.same{{==}}, {==}, {==}, {==}}}
    case True{}:
      grow_parts(c, w, rows, heads, mask, weak, n, g, new, left, v, t, ok, small_inc(c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, hf, ok), small_c(c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, hf, ok), hl(small_c(c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, hf, ok)), ok)
