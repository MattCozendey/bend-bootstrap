import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/shared/wasm/access.bend as A
import ../store.bend as S
import ../check.bend as Ch
import ../live.bend as L
import ../read.bend as R
import ../known.bend as Kn
import ../impl.bend as C
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./rows_facts.bend as Rf
import ./store.bend as Sl
import ./subst.bend as Su
import ./check.bend as Cl
import ./live.bend as Ll
import ./top_nums.bend as T
import ./top_places.bend as Tp
import ../../../Theory/proofs/free.bend as Fr
import ./store_keep.bend as Sk

import ./impl.bend as I
import ../laws.bend as La
import ../../spec.bend as D

import ./top_core.bend as Co
import ./top_data.bend as Da
import ./top_over.bend as Ov


import ./known_terms.bend as Kt

import ./read_rel.bend as Rr
import ./top_shut.bend as Sh
import ./store_mk.bend as Mk
import ./store_is.bend as Si
import ./store_bits.bend as B
import ./store_grow.bend as Gr

# The book is read
# ================
#
# From the state that reads a book to the one that checks its defs.

# Rows, heads and tables
# ----------------------

def num_check(-k: Bool, -w: Mg.Rows, -i: U32, o: St.Num<k, w, i>) -> St.Num<True{}, w, i>:
  match o:
    case St.Num.none{e}:
      St.Num.none{e}
    case St.Num.some{m, a, b, c, nz, in, km, lm, nw, ol}:
      St.Num.some{m, a, b, c, nz, in, km, lm, nw, {==}}

def parts_check(k: Bool, +m: U32, +a: U32, +b: U32, +c: U32, h: {St.Parts.ok(k, m, a, b, c) == True{} : Bool}) -> {St.Parts.ok(True{}, m, a, b, c) == True{} : Bool}:
  Mk.and_r(Bool.or(k, Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, c))))), Bool.or(Bool.not(U32.is_eq(U32.shrn(m, 27n), 24)), S.Ref.is_closed(b)), h)

def rows_check(+k: Bool, w: Mg.Rows, -all: Mg.Rows, -rows: Ar.Tree<S.Row>, -M: Nat, ok: St.Rows.Ok(k, M, w, all, rows)) -> St.Rows.Ok(True{}, M, w, all, rows):
  match w ok:
    case Nil{} _:
      Unit{}
    case Con{e, t} St.Row.Ok{i, +m, +a, +b, +c, next, ee, ei, ea, nz, at, op, bo, nx, r}:
      St.Row.Ok{i, m, a, b, c, next, ee, ei, ea, nz, at, parts_check(k, m, a, b, c, op), bo, num_check(k, all, next, nx), rows_check(k, t, all, rows, M, r)}

def held_check(+k: Bool, -w: Mg.Rows, -rows: Ar.Tree<S.Row>, -M: Nat, h: St.Rows.Held<k, M, w, rows>) -> St.Rows.Held<True{}, M, w, rows>:
  match h:
    case St.Rows.Held{+v, e, ok}:
      St.Rows.Held{v, e, rows_check(k, v, v, rows, M, ok)}

def head_check(-k: Bool, -w: Mg.Rows, -g: U32, -h: S.Head, o: St.HeadOk<k, w, g, h>) -> St.HeadOk<True{}, w, g, h>:
  match o:
    case St.HeadOk.old{g2, r, e, lt}:
      St.HeadOk.old{g2, r, e, lt}
    case St.HeadOk.now{+r, e, p}:
      St.HeadOk.now{r, e, num_check(k, w, r, p)}

def heads_check(-k: Bool, -w: Mg.Rows, -g: U32, -a: Ar.Tree<S.Head>, p: Ar.All<S.Head, h => St.HeadOk<k, w, g, h>, a>) -> Ar.All<S.Head, h => St.HeadOk<True{}, w, g, h>, a>:
  match p:
    case Ar.All.leaf{+x, px, e}:
      Ar.All.leaf{x, head_check(k, w, g, x, px), e}
    case Ar.All.node{+xs, +ys, l, r, e}:
      Ar.All.node{xs, ys, heads_check(k, w, g, xs, l), heads_check(k, w, g, ys, r), e}

def heads_zero(-k: Bool, -w: Mg.Rows, -g: U32, +lt: {St.Lt(0, g) == True{} : Bool}, -a: Ar.Tree<S.Head>, p: Ar.All<S.Head, h => {h == S.Head{0, 0} : S.Head}, a>) -> Ar.All<S.Head, h => St.HeadOk<k, w, g, h>, a>:
  match p:
    case Ar.All.leaf{+x, px, e}:
      Ar.All.leaf{x, St.HeadOk.old{0, 0, px, lt}, e}
    case Ar.All.node{+xs, +ys, l, r, e}:
      Ar.All.node{xs, ys, heads_zero(k, w, g, lt, xs, l), heads_zero(k, w, g, lt, ys, r), e}

def weaks_zero(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -g: U32, +lt: {St.Lt(0, g) == True{} : Bool}, -m: St.M, -a: Ar.Tree<S.Weak>, p: Ar.All<S.Weak, h => {h == S.Weak{0, 0, 0} : S.Weak}, a>) -> Ar.All<S.Weak, h => St.WeakOk<N, ds, w, g, m, h>, a>:
  match p:
    case Ar.All.leaf{+x, px, e}:
      Ar.All.leaf{x, St.WeakOk.old{0, 0, 0, px, lt}, e}
    case Ar.All.node{+xs, +ys, l, r, e}:
      Ar.All.node{xs, ys, weaks_zero(N, ds, w, g, lt, m, xs, l), weaks_zero(N, ds, w, g, lt, m, ys, r), e}

def sames_zero(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -g: U32, +lt: {St.Lt(0, g) == True{} : Bool}, -m: St.M, -a: Ar.Tree<S.Same>, p: Ar.All<S.Same, h => {h == S.Same{0, 0, 0, 0} : S.Same}, a>) -> Ar.All<S.Same, h => St.SameOk<N, ds, w, g, m, h>, a>:
  match p:
    case Ar.All.leaf{+x, px, e}:
      Ar.All.leaf{x, St.SameOk.old{0, 0, 0, 0, px, lt}, e}
    case Ar.All.node{+xs, +ys, l, r, e}:
      Ar.All.node{xs, ys, sames_zero(N, ds, w, g, lt, m, xs, l), sames_zero(N, ds, w, g, lt, m, ys, r), e}

def factws_zero(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -a: Ar.Tree<S.Weak>, p: Ar.All<S.Weak, h => {h == S.Weak{0, 0, 0} : S.Weak}, a>) -> Ar.All<S.Weak, h => St.FactW<N, ds, w, h>, a>:
  match p:
    case Ar.All.leaf{+x, px, e}:
      Ar.All.leaf{x, St.FactW.none{px}, e}
    case Ar.All.node{+xs, +ys, l, r, e}:
      Ar.All.node{xs, ys, factws_zero(N, ds, w, xs, l), factws_zero(N, ds, w, ys, r), e}

def factss_zero(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -a: Ar.Tree<S.Same>, p: Ar.All<S.Same, h => {h == S.Same{0, 0, 0, 0} : S.Same}, a>) -> Ar.All<S.Same, h => St.FactS<N, ds, w, h>, a>:
  match p:
    case Ar.All.leaf{+x, px, e}:
      Ar.All.leaf{x, St.FactS.none{px}, e}
    case Ar.All.node{+xs, +ys, l, r, e}:
      Ar.All.node{xs, ys, factss_zero(N, ds, w, xs, l), factss_zero(N, ds, w, ys, r), e}

# One def more in the table
# -------------------------

def put_at(
  b: Bool, -N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +t: Ar.Tree<S.Def>, +dn: Nat, +fd: P.Full(S.Def, dn, t), +hf: {N.fits(32n, P.Pow(dn)) == True{} : Bool}, +k: Nat, +hk: {Nat.is_lt(k, P.Pow(dn)) == True{} : Bool},
  +x: S.Def, px: St.DefOk<N, ds, w, U.U(k), x>, +p: Nat, hp: {Nat.is_lt(p, P.Pow(dn)) == True{} : Bool}, eb: {Nat.is_eq(k, p) == b : Bool}, o: St.DefOk<N, ds, w, U.U(p), P.At(S.Def, t, U.U(p))>
) -> St.DefOk<N, ds, w, U.U(p), P.At(S.Def, P.With(S.Def, t, U.U(k), x), U.U(p))>:
  match b:
    case True{}:
      %K.eq.nat(k, p, eb) : St.DefOk<N, ds, w, U.U(_), P.At(S.Def, P.With(S.Def, t, U.U(k), x), U.U(_))>
      %Equal.sym(S.Def, P.At(S.Def, P.With(S.Def, t, U.U(k), x), U.U(k)), x, P.with_same(S.Def, t, U.U(k), x)) : St.DefOk<N, ds, w, U.U(k), _>
      px
    case False{}:
      %Equal.sym(S.Def, P.At(S.Def, P.With(S.Def, t, U.U(k), x), U.U(p)), P.At(S.Def, t, U.U(p)), P.with_other(S.Def, dn, t, k, p, x, fd, hf, hk, hp, eb)) : St.DefOk<N, ds, w, U.U(p), _>
      o

def defs_put(
  n: Nat, -N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +t: Ar.Tree<S.Def>, +dn: Nat, +fd: P.Full(S.Def, dn, t), +hf: {N.fits(32n, P.Pow(dn)) == True{} : Bool}, +k: Nat, +hk: {Nat.is_lt(k, P.Pow(dn)) == True{} : Bool},
  +x: S.Def, +px: St.DefOk<N, ds, w, U.U(k), x>, +hn: {Nat.is_le(n, P.Pow(dn)) == True{} : Bool}, o: St.DefsOk(N, ds, w, t, n)
) -> St.DefsOk(N, ds, w, P.With(S.Def, t, U.U(k), x), n):
  match n o:
    case 0n _:
      Unit{}
    case 1n++p Ar.Both{q, r}:
      +hp = K.le.lt(p, P.Pow(dn), hn)
      Ar.Both{put_at(Nat.is_eq(k, p), N, ds, w, t, dn, fd, hf, k, hk, x, px, p, hp, {==}, q),
        defs_put(p, N, ds, w, t, dn, fd, hf, k, hk, x, px, K.lt.weak(p, P.Pow(dn), hp), r)}

# A state that still reads the book
# ---------------------------------

def one_lt() -> {St.Lt(0, 1) == True{} : Bool}:
  {==}

def one_of(-g: U32, e: {g == 1 : U32}) -> {St.Lt(0, g) == True{} : Bool}:
  %Equal.sym(U32, g, 1, e) : {St.Lt(0, _) == True{} : Bool}
  one_lt()

# with other names, defs or steps
def reads(
  -N: Mg.Names, -ds: List<&2, Bk.Def>, -N2: Mg.Names, -ds2: List<&2, Bk.Def>, -w: Mg.Rows, -d: Nat,
  +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32, +left2: U32,
  +book: Ar.Tree<S.Head>, +bm: U32, +defs: Ar.Tree<S.Def>, +defs2: Ar.Tree<S.Def>, +same: Ar.Tree<S.Same>, +seen: Ar.Tree<U32>, +log: Ar.Tree<U32>, +logged: U32, +turn: U32, +mark: U32, +wtop: U32, +wera: U32, +open: Bool,
  ok: St.Ok<Rr.Cx(N, ds, d), w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}>,
  ug: @u: St.Uncut(N) -> St.Uncut(N2), no2: St.NamesOk<N2>, ro2: {Nat.is_le(Nat.add(1n+St.Nb(w), U32.to_nat(left2)), P.Pow(d)) == True{} : Bool},
  +dn: Nat, fd2: P.Full(S.Def, dn, defs2), fn2: {Nat.is_le(dn, 24n) == True{} : Bool}, ln2: {Nat.is_le(List.length(&2, Mg.Name, N2), P.Pow(dn)) == True{} : Bool}, de2: St.DefsOk(N2, ds2, w, defs2, P.Pow(dn))
) -> St.Ok<Rr.Cx(N2, ds2, d), w, St.M{rows, heads, mask, weak, n, g, new, left2, St.World{book, bm, defs2, same, seen, log, logged, turn, mark, wtop, wera, open}}>:
  match ok:
    case St.Ok{no, x0, +d1, St.Room{le, +ed}, fr, rk, en, ro, hs, ws, nw, gb, mk, St.Based.check{e, fr1, et, tm, b0, ob, dn1, fd1, fn1, ln1, de1}, wk}:
      K.ff(St.Ok<Rr.Cx(N2, ds2, d), w, St.M{rows, heads, mask, weak, n, g, new, left2, St.World{book, bm, defs2, same, seen, log, logged, turn, mark, wtop, wera, open}}>, e)
    case St.Ok{no, x0, +d1, St.Room{le, +ed}, fr, rk, en, ro, hs, St.Weaks{+wx, +wy, +we, wsx, wsy, _, _}, nw, gb, mk, St.Based.read{e, fr1, +eg, +zw, +zs, zb, uc, mz, nc, +ze}, St.WorldOk{hb, dn1, fd1, fn1, ln1, de1, St.Sames{+sx, +sy, +se, ssx, ssy, _, _, _}, so}}:
      +uc2 = ug(uc)
      St.Ok{no2, x0, d1, St.Room{le, ed}, fr, rk, en,
        (%Equal.sym(Nat, d1, d, ed) : {Nat.is_le(Nat.add(1n+St.Nb(w), U32.to_nat(left2)), P.Pow(_)) == True{} : Bool}; ro2),
        hs, St.Weaks{wx, wy, we, wsx, wsy, weaks_zero(N2, ds2, w, g, one_of(g, eg), St.M{rows, heads, mask, weak, n, g, new, left2, St.World{book, bm, defs2, same, seen, log, logged, turn, mark, wtop, wera, open}}, wx, Rf.all_l(S.Weak, h => {h == S.Weak{0, 0, 0} : S.Weak}, wx, wy, (%we : Ar.All<S.Weak, h => {h == S.Weak{0, 0, 0} : S.Weak}, _>; zw))), factws_zero(N2, ds2, w, wy, Rf.all_r(S.Weak, h => {h == S.Weak{0, 0, 0} : S.Weak}, wx, wy, (%we : Ar.All<S.Weak, h => {h == S.Weak{0, 0, 0} : S.Weak}, _>; zw)))}, nw, Gr.small_same(St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, St.M{rows, heads, mask, weak, n, g, new, left2, St.World{book, bm, defs2, same, seen, log, logged, turn, mark, wtop, wera, open}}, {==}, {==}, gb), mk,
        St.Based.read{e, fr1, eg, zw, zs, zb, uc2, mz, nc, ze},
        St.WorldOk{hb, dn, fd2, fn2, ln2, de2, St.Sames{sx, sy, se, ssx, ssy, sames_zero(N2, ds2, w, g, one_of(g, eg), St.M{rows, heads, mask, weak, n, g, new, left2, St.World{book, bm, defs2, same, seen, log, logged, turn, mark, wtop, wera, open}}, sx, Rf.all_l(S.Same, h => {h == S.Same{0, 0, 0, 0} : S.Same}, sx, sy, (%se : Ar.All<S.Same, h => {h == S.Same{0, 0, 0, 0} : S.Same}, _>; zs))), factss_zero(N2, ds2, w, sy, Rf.all_r(S.Same, h => {h == S.Same{0, 0, 0, 0} : S.Same}, sx, sy, (%se : Ar.All<S.Same, h => {h == S.Same{0, 0, 0, 0} : S.Same}, _>; zs))), St.Facts.off{(%Equal.sym(U32, wera, 0, ze) : {Bool.or(open, U32.is_zero(_)) == True{} : Bool}; Mk.or_true(open))}}, St.shut_no(N2, open, St.uncut_shut(N2, uc2))}}

# What a state has
# ----------------

type Table<-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -t: Ar.Tree<S.Def>> is Data:
  Table{dn: Nat, fd: P.Full(S.Def, dn, t), fn: {Nat.is_le(dn, 24n) == True{} : Bool}, ln: {Nat.is_le(List.length(&2, Mg.Name, N), P.Pow(dn)) == True{} : Bool}, de: St.DefsOk(N, ds, w, t, P.Pow(dn))}

def table(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>) -> Table<St.Ctx.N(c), St.Ctx.ds(c), w, St.World.defs(St.M.w(m))>:
  match ok:
    case St.Ok{no, x0, d1, hd, fr, rk, en, ro, hs, ws, nw, gb, mk, ba, St.WorldOk{hb, dn1, fd1, fn1, ln1, de1, sa, so}}:
      Table{dn1, fd1, fn1, ln1, de1}

def names_ok(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>) -> St.NamesOk<St.Ctx.N(c)>:
  match ok:
    case St.Ok{no, x0, d1, hd, fr, rk, en, ro, hs, ws, nw, gb, mk, ba, wk}:
      no

def room_of(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>) -> {Nat.is_le(Nat.add(St.Next(St.Ctx.checks(c), St.Mark(m), w), U32.to_nat(St.M.left(m))), P.Pow(St.Ctx.d(c))) == True{} : Bool}:
  match ok:
    case St.Ok{no, x0, +d1, St.Room{le, +ed}, fr, rk, en, ro, hs, ws, nw, gb, mk, ba, wk}:
      %ed : {Nat.is_le(Nat.add(St.Next(St.Ctx.checks(c), St.Mark(m), w), U32.to_nat(St.M.left(m))), P.Pow(_)) == True{} : Bool}
      ro

def names_no(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>) -> {St.M.n(m) == U.U(St.Next(St.Ctx.checks(c), St.Mark(m), w)) : U32}:
  match ok:
    case St.Ok{no, x0, d1, hd, fr, rk, +en, ro, hs, ws, nw, gb, mk, ba, wk}:
      en

def deep(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>) -> {Nat.is_le(St.Ctx.d(c), 24n) == True{} : Bool}:
  match ok:
    case St.Ok{no, x0, +d1, St.Room{le, +ed}, fr, rk, +en, ro, hs, ws, nw, gb, mk, ba, wk}:
      %ed : {Nat.is_le(_, 24n) == True{} : Bool}
      le

# More steps
# ----------

def fill_room.if(b: Bool, +a: Nat, +p: Nat, +h: {Nat.is_le(a, p) == True{} : Bool}, hp: {N.fits(32n, p) == True{} : Bool}) -> {Nat.is_le(Nat.add(a, U32.to_nat(Bool.pick(U32, b, 0, U32.sub(U.U(p), U.U(a))))), p) == True{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(Nat, Nat.add(a, 0n), a, K.add.zero(a)) : {Nat.is_le(_, p) == True{} : Bool}
      h
    case False{}:
      %Equal.sym(U32, U32.sub(U.U(p), U.U(a)), U.U(Nat.sub(p, a)), U.sub(p, a, h)) : {Nat.is_le(Nat.add(a, U32.to_nat(_)), p) == True{} : Bool}
      %Equal.sym(Nat, U32.to_nat(U.U(Nat.sub(p, a))), Nat.sub(p, a), T.nat_u(Nat.sub(p, a), N.fits.le(32n, Nat.sub(p, a), p, T.sub_le(p, a), hp))) : {Nat.is_le(Nat.add(a, _), p) == True{} : Bool}
      %Equal.sym(Nat, Nat.add(a, Nat.sub(p, a)), p, K.le.sub(a, p, h)) : {Nat.is_le(_, p) == True{} : Bool}
      K.le.refl(p)

def fill_room(+a: Nat, +d: Nat, +n: U32, +left: U32, en: {n == U.U(a) : U32}, hd: {Nat.is_le(d, 24n) == True{} : Bool}, h: {Nat.is_le(Nat.add(a, U32.to_nat(left)), P.Pow(d)) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(a, U32.to_nat(Bool.pick(U32, U32.is_zero(left), 0, U32.sub(U.U(P.Pow(d)), n)))), P.Pow(d)) == True{} : Bool}:
  %Equal.sym(U32, n, U.U(a), en) : {Nat.is_le(Nat.add(a, U32.to_nat(Bool.pick(U32, U32.is_zero(left), 0, U32.sub(U.U(P.Pow(d)), _)))), P.Pow(d)) == True{} : Bool}
  fill_room.if(U32.is_zero(left), a, P.Pow(d), K.le.trans(a, Nat.add(a, U32.to_nat(left)), P.Pow(d), K.le.add(a, U32.to_nat(left)), h), T.pow_fits(d, hd))

def fill_go(-N: Mg.Names, -ds: List<&2, Bk.Def>, +w: Mg.Rows, +d: Nat, m: St.M, +ok: St.Ok<Rr.Cx(N, ds, d), w, m>, tb: Table<N, ds, w, St.World.defs(St.M.w(m))>) ->
  St.Ok<Rr.Cx(N, ds, d), w, Sh.M.fill(m, U.U(P.Pow(d)))>:
  match m tb:
    case St.M{+rows, +heads, +mask, +weak, +n, +g, +new, +left, St.World{+book, +bm, +defs, +same, +seen, +log, +logged, +turn, +mark, +wtop, +wera, +open}} Table{+dn1, +fd1, +fn1, ln1, de1}:
      reads(N, ds, N, ds, w, d, rows, heads, mask, weak, n, g, new, left, Bool.pick(U32, U32.is_zero(left), 0, U32.sub(U.U(P.Pow(d)), n)), book, bm, defs, defs, same, seen, log, logged, turn, mark, wtop, wera, open, ok, u => u,
        names_ok(Rr.Cx(N, ds, d), w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, ok),
        fill_room(1n+St.Nb(w), d, n, left, names_no(Rr.Cx(N, ds, d), w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, ok), deep(Rr.Cx(N, ds, d), w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, ok), room_of(Rr.Cx(N, ds, d), w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, ok)),
        dn1, fd1, fn1, ln1, de1)

type Listed<-w: Mg.Rows> is Data:
  Listed{v: Mg.Rows, e: {v == w : Mg.Rows}}

def listed(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>) -> Listed<w>:
  match ok:
    case St.Ok{no, x0, d1, hd, fr, St.Rows.Held{v, e, o}, en, ro, hs, ws, nw, gb, mk, ba, wk}:
      Listed{v, e}

def fill_at(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +d: Nat, +m: St.M, +ok: St.Ok<Rr.Cx(N, ds, d), w, m>, l: Listed<w>) ->
  St.Ok<Rr.Cx(N, ds, d), w, Sh.M.fill(m, U.U(P.Pow(d)))>:
  match l:
    case Listed{+v, +e}:
      %e : St.Ok<Rr.Cx(N, ds, d), _, Sh.M.fill(m, U.U(P.Pow(d)))>
      +o2 : St.Ok<Rr.Cx(N, ds, d), v, m> = (%Equal.sym(Mg.Rows, v, w, e) : St.Ok<Rr.Cx(N, ds, d), _, m>; ok)
      fill_go(N, ds, v, d, m, o2, table(Rr.Cx(N, ds, d), v, m, o2))

def fill(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +d: Nat, +m: St.M, +ok: St.Ok<Rr.Cx(N, ds, d), w, m>) ->
  St.Ok<Rr.Cx(N, ds, d), w, Sh.M.fill(m, U.U(P.Pow(d)))>:
  fill_at(N, ds, w, d, m, ok, listed(Rr.Cx(N, ds, d), w, m, ok))
