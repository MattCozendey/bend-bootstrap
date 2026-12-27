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
import ./store.bend as Sl
import ./subst.bend as Su
import ./check.bend as Cl
import ./live.bend as Ll
import ./top_nums.bend as T
import ./top_places.bend as Tp
import ../../../Theory/proofs/free.bend as Fr
import ./store_keep.bend as Sk
import ./store_grow.bend as Gr
import ./rows_base.bend as Rs
import ./rows_facts.bend as Rf
import ./sealed.bend as Se

# The check of a def, and the defs one after the other
# ====================================================

# A new stamp
# -----------
#
# What a table has under a stamp up to g is old under g2.

def head_old(-k: Bool, -w: Mg.Rows, -w2: Mg.Rows, +g: U32, +g2: U32, l: {St.Lt(g, g2) == True{} : Bool}, -x: S.Head, p: St.HeadOk<k, w, g, x>) -> St.HeadOk<k, w2, g2, x>:
  match p:
    case St.HeadOk.old{+h, r, e, lt}:
      St.HeadOk.old{h, r, e, Sk.lt_trans(h, g, g2, lt, l)}
    case St.HeadOk.now{r, e, _}:
      St.HeadOk.old{g, r, e, l}

def heads_old(-k: Bool, -w: Mg.Rows, -w2: Mg.Rows, +g: U32, +g2: U32, +l: {St.Lt(g, g2) == True{} : Bool}, -a: Ar.Tree<S.Head>, p: Ar.All<S.Head, h => St.HeadOk<k, w, g, h>, a>) -> Ar.All<S.Head, h => St.HeadOk<k, w2, g2, h>, a>:
  match p:
    case Ar.All.leaf{+x, px, e}:
      Ar.All.leaf{x, head_old(k, w, w2, g, g2, l, x, px), e}
    case Ar.All.node{+xs, +ys, l1, l2, e}:
      Ar.All.node{xs, ys, heads_old(k, w, w2, g, g2, l, xs, l1), heads_old(k, w, w2, g, g2, l, ys, l2), e}

def weak_old(-N: Mg.Names, -ds: List<&2, Bk.Def>, -N2: Mg.Names, -ds2: List<&2, Bk.Def>, -w: Mg.Rows, -w2: Mg.Rows, -m: St.M, -m2: St.M, +g: U32, +g2: U32, l: {St.Lt(g, g2) == True{} : Bool}, -x: S.Weak, p: St.WeakOk<N, ds, w, g, m, x>) -> St.WeakOk<N2, ds2, w2, g2, m2, x>:
  match p:
    case St.WeakOk.old{+h, t, r, e, lt}:
      St.WeakOk.old{h, t, r, e, Sk.lt_trans(h, g, g2, lt, l)}
    case St.WeakOk.now{t, r, e, _, _, _, _, _, _}:
      St.WeakOk.old{g, t, r, e, l}

def weaks_old(-N: Mg.Names, -ds: List<&2, Bk.Def>, -N2: Mg.Names, -ds2: List<&2, Bk.Def>, -w: Mg.Rows, -w2: Mg.Rows, -m: St.M, -m2: St.M, +g: U32, +g2: U32, +l: {St.Lt(g, g2) == True{} : Bool}, -a: Ar.Tree<S.Weak>, p: Ar.All<S.Weak, h => St.WeakOk<N, ds, w, g, m, h>, a>) -> Ar.All<S.Weak, h => St.WeakOk<N2, ds2, w2, g2, m2, h>, a>:
  match p:
    case Ar.All.leaf{+x, px, e}:
      Ar.All.leaf{x, weak_old(N, ds, N2, ds2, w, w2, m, m2, g, g2, l, x, px), e}
    case Ar.All.node{+xs, +ys, l1, l2, e}:
      Ar.All.node{xs, ys, weaks_old(N, ds, N2, ds2, w, w2, m, m2, g, g2, l, xs, l1), weaks_old(N, ds, N2, ds2, w, w2, m, m2, g, g2, l, ys, l2), e}

def same_old(-N: Mg.Names, -ds: List<&2, Bk.Def>, -N2: Mg.Names, -ds2: List<&2, Bk.Def>, -w: Mg.Rows, -w2: Mg.Rows, -m: St.M, -m2: St.M, +g: U32, +g2: U32, l: {St.Lt(g, g2) == True{} : Bool}, -x: S.Same, p: St.SameOk<N, ds, w, g, m, x>) -> St.SameOk<N2, ds2, w2, g2, m2, x>:
  match p:
    case St.SameOk.old{+h, a, b, r, e, lt}:
      St.SameOk.old{h, a, b, r, e, Sk.lt_trans(h, g, g2, lt, l)}
    case St.SameOk.no{h, a, b, e}:
      St.SameOk.no{h, a, b, e}
    case St.SameOk.now{a, b, r, e, _, _, _, _, _}:
      St.SameOk.old{g, a, b, r, e, l}

def sames_old(-N: Mg.Names, -ds: List<&2, Bk.Def>, -N2: Mg.Names, -ds2: List<&2, Bk.Def>, -w: Mg.Rows, -w2: Mg.Rows, -m: St.M, -m2: St.M, +g: U32, +g2: U32, +l: {St.Lt(g, g2) == True{} : Bool}, -a: Ar.Tree<S.Same>, p: Ar.All<S.Same, h => St.SameOk<N, ds, w, g, m, h>, a>) -> Ar.All<S.Same, h => St.SameOk<N2, ds2, w2, g2, m2, h>, a>:
  match p:
    case Ar.All.leaf{+x, px, e}:
      Ar.All.leaf{x, same_old(N, ds, N2, ds2, w, w2, m, m2, g, g2, l, x, px), e}
    case Ar.All.node{+xs, +ys, l1, l2, e}:
      Ar.All.node{xs, ys, sames_old(N, ds, N2, ds2, w, w2, m, m2, g, g2, l, xs, l1), sames_old(N, ds, N2, ds2, w, w2, m, m2, g, g2, l, ys, l2), e}

# The beginning of a check
# ------------------------

# D: the table of the defs, O: whether the check opens opaque defs
type Begun<-c: St.Ctx, -D: Ar.Tree<S.Def>, -O: Bool, -r: S.St> is Data:
  Begun{-w: Mg.Rows, m: St.M, e: {r == St.st(m) : S.St}, ok: St.Ok<c, w, m>, ed: {St.World.defs(St.M.w(m)) == D : Ar.Tree<S.Def>}, eo: {St.World.open(St.M.w(m)) == O : Bool}}

def tt_ff(-G: Type, -b: Bool, h: {b == True{} : Bool}, g: {b == False{} : Bool}) -> G:
  K.ff(G, Equal.trans(Bool, False{}, b, True{}, Equal.sym(Bool, b, False{}, g), h))

def or_t(a: Bool, -b: Bool, h: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def flip(-c: St.Ctx, h: {St.Ctx.checks(c) == True{} : Bool}) -> {True{} == St.Ctx.checks(c) : Bool}:
  Equal.sym(Bool, St.Ctx.checks(c), True{}, h)

def stamp_or(+m: St.M, +g: U32, +hi: U32, e: {St.M.g(m) == g : U32}, h: {St.Lt(g, hi) == True{} : Bool}) -> {Bool.or(Bool.not(U32.is_eq(St.M.mask(m), S.Mask.small())), St.Lt(St.M.g(m), hi)) == True{} : Bool}:
  or_t(Bool.not(U32.is_eq(St.M.mask(m), S.Mask.small())), St.Lt(St.M.g(m), hi), (%Equal.sym(U32, St.M.g(m), g, e) : {St.Lt(_, hi) == True{} : Bool}; h))

def stamp_same(-m: St.M, -m2: St.M, -hi: U32, eg: {St.M.g(m) == St.M.g(m2) : U32}, em: {St.M.mask(m) == St.M.mask(m2) : U32}, h: {Bool.or(Bool.not(U32.is_eq(St.M.mask(m), S.Mask.small())), St.Lt(St.M.g(m), hi)) == True{} : Bool}) -> {Bool.or(Bool.not(U32.is_eq(St.M.mask(m2), S.Mask.small())), St.Lt(St.M.g(m2), hi)) == True{} : Bool}:
  %eg : {Bool.or(Bool.not(U32.is_eq(St.M.mask(m2), S.Mask.small())), St.Lt(_, hi)) == True{} : Bool}
  %em : {Bool.or(Bool.not(U32.is_eq(_, S.Mask.small())), St.Lt(St.M.g(m), hi)) == True{} : Bool}
  h

# what the facts of all defs may be in the world of the next def: none is kept, or the book is sealed
type FactsAt<-ds: List<&2, Bk.Def>, -open: Bool, -era: U32> is Data:
  FactsAt.off{e: {Bool.or(open, U32.is_zero(era)) == True{} : Bool}}
  FactsAt.on{e: {Se.Sealed(ds) == ds : List<&2, Bk.Def>}}

def facts_at(-ds: List<&2, Bk.Def>, -open: Bool, -era: U32, -x: St.World, eo: {St.World.open(x) == open : Bool}, ee: {St.World.era(x) == era : U32}, f: FactsAt<ds, open, era>) -> St.Facts<ds, x>:
  match f:
    case FactsAt.off{e}:
      St.Facts.off{(%Equal.sym(Bool, St.World.open(x), open, eo) : {Bool.or(_, U32.is_zero(St.World.era(x))) == True{} : Bool}; %Equal.sym(U32, St.World.era(x), era, ee) : {Bool.or(open, U32.is_zero(_)) == True{} : Bool}; e)}
    case FactsAt.on{e}:
      St.Facts.on{e}

# the rows of a check are gone: what stays is the rows of the book and of its arena
def begin_check(
  -c: St.Ctx, -w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left0: U32,
  +book: Ar.Tree<S.Head>, +bm: U32, +defs: Ar.Tree<S.Def>, +same: Ar.Tree<S.Same>, +seen: Ar.Tree<U32>, +log: Ar.Tree<U32>, +logged: U32, +turn: U32, +mark: U32, +wtop: U32, +wera: U32, +open0: Bool,
  ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left0, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open0}}>,
  +hc: {St.Ctx.checks(c) == True{} : Bool}, +open: Bool, +left: U32,
  hl: {Nat.is_le(Nat.add(U32.to_nat(mark), U32.to_nat(left)), P.Pow(St.Ctx.d(c))) == True{} : Bool},
  so: {Bool.and(St.Shut(St.Ctx.N(c)), open) == False{} : Bool}, fs: FactsAt<St.Ctx.ds(c), open, wera>, +es: {U32.is_lt(g, 4294967280) == True{} : Bool}
) -> Begun<c, defs, open, St.st(St.M{rows, heads, S.Mask.small(), weak, mark, T.Next(g), 2147483648, left, St.World{book, bm, defs, same, seen, log, 0, U32.inc(turn), mark, wtop, wera, open}})>:
  match ok:
    case St.Ok{no, +x0, +d, St.Room{+le, +de2}, fr2, St.Rows.Held{+u, +eu, +rk}, en, ro, hs, St.Weaks{+wx, +wy, we, wsx, wsy, wnear, wfar}, nw, gb, mk, St.Based.check{+e, +fr, +et, +tm, +b0, +ob, +dn, +fd, +fn, +ln, +de}, St.WorldOk{+hb, _, _, _, _, _, St.Sames{+sx, +sy, se, ssx, ssy, snear, sfar, _}, _}}:
      +g2 = T.Next(g)
      +l = T.next_more(g, es)
      +M0 = U32.to_nat(mark)
      +m : St.M = St.M{rows, heads, mask, weak, n, g, new, left0, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open0}}
      +w2 : St.World = St.World{book, bm, defs, same, seen, log, 0, U32.inc(turn), mark, wtop, wera, open}
      +m2 : St.M = St.M{rows, heads, S.Mask.small(), weak, mark, g2, 2147483648, left, w2}
      +rku : St.Rows.Ok(St.Ctx.checks(c), M0, u, u, rows) = rk
      +wb = St.Base(u)
      +x1 : Mg.Ext<St.Ctx.w0(c), St.Base(u)> = (%b0 : Mg.Ext<_, St.Base(u)>; Rf.ext_base(St.Ctx.w0(c), u, (%Equal.sym(Mg.Rows, u, w, eu) : Mg.Ext<St.Ctx.w0(c), _>; x0)))
      +nc : {St.Nc(St.Base(u)) == 0n : Nat} = Rs.nc_base(u)
      +nb : {St.Nb(St.Base(u)) == St.Nb(u) : Nat} = Rs.nb_base(u)
      Begun{St.Base(u), m2, {==},
        St.Ok{no, x1, d, St.Room{le, de2}, fr2,
          St.Rows.Held{St.Base(u), {==}, Rs.rows_base(St.Ctx.checks(c), M0, u, u, rows, rku)},
          (%Equal.sym(Bool, St.Ctx.checks(c), True{}, hc) : {mark == U.U(St.Next(_, M0, St.Base(u))) : U32};
           %Equal.sym(Nat, St.Nc(St.Base(u)), 0n, nc) : {mark == U.U(Nat.add(_, M0)) : U32}; Equal.sym(U32, U.U(M0), mark, Gr.back(mark))),
          (%Equal.sym(Bool, St.Ctx.checks(c), True{}, hc) : {Nat.is_le(Nat.add(St.Next(_, M0, St.Base(u)), U32.to_nat(left)), P.Pow(d)) == True{} : Bool};
           %Equal.sym(Nat, St.Nc(St.Base(u)), 0n, nc) : {Nat.is_le(Nat.add(Nat.add(_, M0), U32.to_nat(left)), P.Pow(d)) == True{} : Bool};
           %Equal.sym(Nat, d, St.Ctx.d(c), de2) : {Nat.is_le(Nat.add(M0, U32.to_nat(left)), P.Pow(_)) == True{} : Bool}; hl),
          heads_old(St.Ctx.checks(c), w, St.Base(u), g, g2, l, heads, hs),
          St.Weaks{wx, wy, we, wsx, wsy, weaks_old(St.Ctx.N(c), St.Ctx.ds(c), St.Ctx.N(c), St.Ctx.ds(c), w, St.Base(u), m, m2, g, g2, l, wx, wnear),
            Rf.factws_base(St.Ctx.checks(c), M0, St.Ctx.N(c), St.Ctx.ds(c), u, rows, rku, wy, (%Equal.sym(Mg.Rows, u, w, eu) : Ar.All<S.Weak, h => St.FactW<St.Ctx.N(c), St.Ctx.ds(c), _, h>, wy>; wfar))},
          (%flip(c, hc) : {2147483648 == Bool.pick(U32, _, 2147483648, 0) : U32}; {==}), stamp_or(m2, g2, 4294967290, {==}, T.next_top(g, es)), (%flip(c, hc) : {Bool.or(Bool.not(U32.is_eq(S.Mask.small(), S.Mask.small())), _) == True{} : Bool}; {==}),
          St.Based.check{e, fr, (%Equal.sym(Nat, St.Nb(St.Base(u)), St.Nb(u), nb) : {wtop == U.U(1n+_) : U32}; (%Equal.sym(Mg.Rows, u, w, eu) : {wtop == U.U(1n+St.Nb(_)) : U32}; et)),
            (%Equal.sym(Nat, St.Nb(St.Base(u)), St.Nb(u), nb) : {Nat.is_le(1n+_, M0) == True{} : Bool}; (%Equal.sym(Mg.Rows, u, w, eu) : {Nat.is_le(1n+St.Nb(_), M0) == True{} : Bool}; tm)), b0, ob, dn, fd, fn, ln, de},
          St.WorldOk{
            Rf.heads_base(St.Ctx.checks(c), u, book, (%Equal.sym(Mg.Rows, u, w, eu) : Ar.All<S.Head, h => St.HeadOk<St.Ctx.checks(c), _, 1, h>, book>; hb), ob), dn, fd, fn, ln,
            Sk.defs_up(St.Ctx.N(c), St.Ctx.ds(c), St.Ctx.w0(c), St.Base(u), x1, defs, P.Pow(dn), de),
            St.Sames{sx, sy, se, ssx, ssy, sames_old(St.Ctx.N(c), St.Ctx.ds(c), St.Ctx.N(c), St.Ctx.ds(c), w, St.Base(u), m, m2, g, g2, l, sx, snear),
              Rf.factss_base(St.Ctx.checks(c), M0, St.Ctx.N(c), St.Ctx.ds(c), u, rows, rku, sy, (%Equal.sym(Mg.Rows, u, w, eu) : Ar.All<S.Same, h => St.FactS<St.Ctx.N(c), St.Ctx.ds(c), _, h>, sy>; sfar)),
              facts_at(St.Ctx.ds(c), open, wera, w2, {==}, {==}, fs)},
            so}}, {==}, {==}}
    case St.Ok{_, _, _, _, _, _, _, _, _, _, _, _, _, St.Based.read{e, _, _, _, _, _, _, _, _, _}, _}:
      tt_ff(Begun<c, defs, open, St.st(St.M{rows, heads, S.Mask.small(), weak, mark, T.Next(g), 2147483648, left, St.World{book, bm, defs, same, seen, log, 0, U32.inc(turn), mark, wtop, wera, open}})>, St.Ctx.checks(c), hc, e)

# what the check of the next def finds again does not hang on the world it begins with
def based_world(
  -c: St.Ctx, -w: Mg.Rows, -rows: Ar.Tree<S.Row>, -heads: Ar.Tree<S.Head>, -mask: U32, -weak: Ar.Tree<S.Weak>, -n: U32, -g: U32, -new: U32, -left0: U32,
  -book: Ar.Tree<S.Head>, -bm: U32, -defs: Ar.Tree<S.Def>, -same: Ar.Tree<S.Same>, -seen: Ar.Tree<U32>, -log: Ar.Tree<U32>, -logged: U32, -turn: U32, -mark: U32, -wtop: U32, -wera: U32, -open0: Bool,
  -new2: U32, -left2: U32, -logged2: U32, -turn2: U32, -open: Bool,
  ml: St.Based<c, w, St.M{rows, heads, mask, weak, n, g, new, left0, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open0}}>
) -> St.Based<c, w, St.M{rows, heads, mask, weak, n, g, new2, left2, St.World{book, bm, defs, same, seen, log, logged2, turn2, mark, wtop, wera, open}}>:
  match ml:
    case St.Based.read{e, fr, eg, zw, zs, zb, uc, mz, nc, ze}:
      St.Based.read{e, fr, eg, zw, zs, zb, uc, mz, nc, ze}
    case St.Based.check{e, fr, et, tm, b0, ob, dn, fd, fn, ln, de}:
      St.Based.check{e, fr, et, tm, b0, ob, dn, fd, fn, ln, de}

def begin_if(
  stamps: Bool, -c: St.Ctx, -w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left0: U32,
  +book: Ar.Tree<S.Head>, +bm: U32, +defs: Ar.Tree<S.Def>, +same: Ar.Tree<S.Same>, +seen: Ar.Tree<U32>, +log: Ar.Tree<U32>, +logged: U32, +turn: U32, +mark: U32, +wtop: U32, +wera: U32, +open0: Bool,
  ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left0, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open0}}>,
  +hc: {St.Ctx.checks(c) == True{} : Bool}, +open: Bool, +left: U32,
  hl: {Nat.is_le(Nat.add(U32.to_nat(mark), U32.to_nat(left)), P.Pow(St.Ctx.d(c))) == True{} : Bool},
  so: {Bool.and(St.Shut(St.Ctx.N(c)), open) == False{} : Bool}, fs: FactsAt<St.Ctx.ds(c), open, wera>, +es: {U32.is_lt(g, 4294967280) == stamps : Bool}
) -> Begun<c, defs, open, C.St.begun(stamps, (St.wo(St.World{book, bm, defs, same, seen, log, 0, U32.inc(turn), mark, wtop, wera, open}), mark), Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, left)>:
  match stamps ok:
    case True{} ok:
      begin_check(c, w, rows, heads, mask, weak, n, g, new, left0, book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open0, ok, hc, open, left, hl, so, fs, es)
    case _ St.Ok{_, _, _, _, _, _, _, _, _, _, _, _, _, St.Based.read{e, _, _, _, _, _, _, _, _, _}, _}:
      tt_ff(Begun<c, defs, open, C.St.begun(stamps, (St.wo(St.World{book, bm, defs, same, seen, log, 0, U32.inc(turn), mark, wtop, wera, open}), mark), Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, left)>, St.Ctx.checks(c), hc, e)
    case False{} St.Ok{no, x0, +d, hd2, fr2, St.Rows.Held{+u, +eu, rk2}, en, ro, hs, ws, _, gb, mk, +ml, St.WorldOk{hb2, dn2, fd2, fn2, ln2, de2, sa, _}}:
      +m : St.M = St.M{rows, heads, mask, weak, n, g, new, left0, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open0}}
      +w2 : St.World = St.World{book, bm, defs, same, seen, log, 0, U32.inc(turn), mark, wtop, wera, open}
      +m2 : St.M = St.M{rows, heads, mask, weak, n, g, 2147483648, 0, w2}
      Begun{w, m2, {==},
        St.Ok{no, x0, d, hd2, fr2, St.Rows.Held{u, eu, rk2}, en,
          (%eu : {Nat.is_le(Nat.add(St.Next(St.Ctx.checks(c), U32.to_nat(mark), _), 0n), P.Pow(d)) == True{} : Bool};
           Gr.ro_based(c, w, m, ml, U32.to_nat(mark), u, U32.to_nat(left0), 0n, P.Pow(d), (%Equal.sym(Mg.Rows, u, w, eu) : {Nat.is_le(Nat.add(St.Next(St.Ctx.checks(c), U32.to_nat(mark), _), U32.to_nat(left0)), P.Pow(d)) == True{} : Bool}; ro), K.le.of_zero(U32.to_nat(left0)))), hs,
          Sk.weaks_up(St.Ctx.N(c), St.Ctx.ds(c), w, w, Mg.Ext.same{{==}}, g, g, Sk.Stamp.same{{==}}, m, m2, or_t(Bool.not(U32.is_zero(left0)), True{}, {==}), weak, ws),
          (%flip(c, hc) : {2147483648 == Bool.pick(U32, _, 2147483648, 0) : U32}; {==}), stamp_same(m, m2, 4294967290, {==}, {==}, gb), mk,
          based_world(c, w, rows, heads, mask, weak, n, g, new, left0, book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open0, 2147483648, 0, 0, U32.inc(turn), open, ml),
          St.WorldOk{hb2, dn2, fd2, fn2, ln2, de2,
            Rf.sames_fo(St.Ctx.N(c), St.Ctx.ds(c), w, g, m2, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open0}, w2, {==}, facts_at(St.Ctx.ds(c), open, wera, w2, {==}, {==}, fs),
              Sk.sames_up(St.Ctx.N(c), St.Ctx.ds(c), w, w, Mg.Ext.same{{==}}, g, g, Sk.Stamp.same{{==}}, m, m2, or_t(Bool.not(U32.is_zero(left0)), True{}, {==}), St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open0}, sa)), so}}, {==}, {==}}

# the check of the next def begins with a good state again
def begin(
  -c: St.Ctx, -w: Mg.Rows, m: St.M, ok: St.Ok<c, w, m>, +hc: {St.Ctx.checks(c) == True{} : Bool}, +open: Bool, +left: U32,
  hl: {Nat.is_le(Nat.add(St.Mark(m), U32.to_nat(left)), P.Pow(St.Ctx.d(c))) == True{} : Bool}, so: {Bool.and(St.Shut(St.Ctx.N(c)), open) == False{} : Bool},
  fs: FactsAt<St.Ctx.ds(c), open, St.World.era(St.M.w(m))>
) -> Begun<c, St.World.defs(St.M.w(m)), open, C.St.begin(St.st(m), open, left)>:
  match m:
    case St.M{+rows, +heads, +mask, +weak, +n, +g, +new, +left0, St.World{+book, +bm, +defs, +same, +seen, +log, +logged, +turn, +mark, +wtop, +wera, +open0}}:
      begin_if(U32.is_lt(g, 4294967280), c, w, rows, heads, mask, weak, n, g, new, left0, book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open0, ok, hc, open, left, hl, so, fs, {==})

# The check of one def
# --------------------

# what the check of a book needs, and what stays while it goes on
type Fixed<-c: St.Ctx> is Data:
  Fixed{
    hc: {St.Ctx.checks(c) == True{} : Bool},
    hn: {Nat.is_le(1n+St.Nb(St.Ctx.w0(c)), P.Pow(St.Ctx.d(c))) == True{} : Bool}, ba: Sl.Base<c>,
    # no name is cut
    uc: St.Uncut(St.Ctx.N(c))}

# the def at the index i is typed in the book ds and live, and the first of its name
type Good<-ds: List<&2, Bk.Def>, -i: Nat> is Data:
  Good{
    -k: Mg.Name, T: Bk.Term, v: Bk.Term, o: Bool, at: {List.get(&2, Bk.Def, ds, i) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>},
    fi: {Lv.Book.index(ds, k) == Some{i} : Maybe<&2, Nat>}, pT: TD.TypedD<ds, Nil{}, T, Th.Term.T1()>, pv: TD.TypedD<ds, Nil{}, v, T>,
    ec: {Th.Term.is_closed(v, 0n) == True{} : Bool}, lv: {Lv.Def.is_live(ds, i, v) == True{} : Bool}}

# the byte of the reply is the 1
def Is1(b: U32) -> Bool:
  U32.is_eq(Sd.Byte.to_u32(Sd.Byte.from_u32(b)), 49)

# b says 1 only when Q holds, while there are steps
type Marks<-m: St.M, -b: U32, -Q: Data> is Data:
  Marks.no{e: {Is1(b) == False{} : Bool}}
  Marks.yes{q: St.May<m, Q>}

# D and O: the table of the defs and the flag of opaque defs, which the check keeps
type Checked<-c: St.Ctx, -D: Ar.Tree<S.Def>, -O: Bool, -r: C.Mark, -Q: Data> is Data:
  Checked{
    -w: Mg.Rows, m: St.M, us: Ar.Tree<U32>, b: U32, e: {r == C.Mark{St.st(m), Ar.arr(U32, us), b} : C.Mark}, ok: St.Ok<c, w, m>,
    fu: P.Uses<us>, q: Marks<m, b, Q>, ed: {St.World.defs(St.M.w(m)) == D : Ar.Tree<S.Def>}, eo: {St.World.open(St.M.w(m)) == O : Bool}}

# the state m2 keeps what a check keeps of m
def later_defs(-w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, l: St.Later<w, m, w2, m2>) -> {St.World.defs(St.M.w(m2)) == St.World.defs(St.M.w(m)) : Ar.Tree<S.Def>}:
  match l:
    case St.Later{_, _, _, _, ed}:
      ed

def later_open(-w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, l: St.Later<w, m, w2, m2>) -> {St.World.open(St.M.w(m2)) == St.World.open(St.M.w(m)) : Bool}:
  match l:
    case St.Later{_, _, _, eo, _}:
      eo

# a check that begins later keeps what the earlier one kept
def checked_later(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, -r: C.Mark, -Q: Data, +l: St.Later<w, m, w2, m2>,
  q: Checked<c, St.World.defs(St.M.w(m2)), St.World.open(St.M.w(m2)), r, Q>) -> Checked<c, St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), r, Q>:
  %later_defs(w, m, w2, m2, l) : Checked<c, _, St.World.open(St.M.w(m)), r, Q>
  %later_open(w, m, w2, m2, l) : Checked<c, St.World.defs(St.M.w(m2)), _, r, Q>
  q

def kept_dead(a: Bool, -b: Bool, k: St.Kept<a, b>) -> {Bool.or(Bool.not(a), b) == True{} : Bool}:
  match a k:
    case True{} St.Kept.same{e}:
      e
    case True{} St.Kept.none{e}:
      e
    case False{} _:
      {==}

def later_dead(-w: Mg.Rows, +m: St.M, -w2: Mg.Rows, -m2: St.M, l: St.Later<w, m, w2, m2>) -> Sk.Dead(m, m2):
  match l:
    case St.Later{_, dd, _, _, _}:
      kept_dead(U32.is_zero(St.M.left(m)), U32.is_zero(St.M.left(m2)), dd)

# P held before the steps from m to m2, and Q after them
def may_and(-m: St.M, -P: Data, -Q: Data, p: St.May<m, P>, q: St.May<m, Q>) -> St.May<m, Ar.Both<P, Q>>:
  match p q:
    case St.May.dead{e} _:
      St.May.dead{e}
    case _ St.May.dead{e}:
      St.May.dead{e}
    case St.May.yes{x} St.May.yes{y}:
      St.May.yes{Ar.Both{x, y}}

def if_yes(-Q: Data, q: St.If<True{}, Q>) -> Q:
  match q:
    case St.If.no{e}:
      K.ff(Q, Equal.sym(Bool, True{}, False{}, e))
    case St.If.yes{x}:
      x

def live_marks(b: Bool, -m: St.M, -P: Data, -Q: Data, p: St.May<m, P>, q: St.If<b, St.May<m, Q>>) -> Marks<m, Bool.pick(U32, b, 49, 76), Ar.Both<P, Q>>:
  match b q:
    case False{} _:
      Marks.no{{==}}
    case True{} q:
      Marks.yes{may_and(m, P, Q, p, if_yes(St.May<m, Q>, q))}

def live_mark.go(-c: St.Ctx, -w: Mg.Rows, +m: St.M, -r: L.Lived, -Q: Data, -P: Data, p: St.May<m, P>, l: Ll.Lived<c, w, m, r, Q>) -> Checked<c, St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), C.Live.mark(r), Ar.Both<P, Q>>:
  match l:
    case Ll.Lived{w2, +m2, +us2, +b, e, ok, +la, fu, q}:
      %Equal.sym(L.Lived, r, L.Lived{St.st(m2), Ar.arr(U32, us2), b}, e) : Checked<c, St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), C.Live.mark(_), Ar.Both<P, Q>>
      Checked{w2, m2, us2, Bool.pick(U32, b, 49, 76), {==}, ok, fu, live_marks(b, m2, P, Q, Sk.may_up(m, m2, later_dead(w, m, w2, m2, la), P, p), q), later_defs(w, m, w2, m2, la), later_open(w, m, w2, m2, la)}

def live_mark(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, hc: Su.Checks(c), +us: Ar.Tree<U32>, fu: P.Uses<us>, +self: U32, +v: U32, +V: Bk.Term, +i: Nat,
  pv: St.Is(c, w, v, V), cv: {St.Closed(V) == True{} : Bool}, ps: St.Placed(St.Ctx.ds(c), self, i), -P: Data, p: St.May<m, P>
) -> Checked<c, St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), C.Live.mark(L.Live.of(St.st(m), Ar.arr(U32, us), self, v)), Ar.Both<P, {Lv.Def.is_live(St.Ctx.ds(c), i, V) == True{} : Bool}>>:
  live_mark.go(c, w, m, L.Live.of(St.st(m), Ar.arr(U32, us), self, v), {Lv.Def.is_live(St.Ctx.ds(c), i, V) == True{} : Bool}, P, p,
    Ll.live(c, w, m, ok, hc, us, fu, self, v, V, i, pv, cv, ps))

def Live(-c: St.Ctx, -i: Nat, -V: Bk.Term) -> Data:
  {Lv.Def.is_live(St.Ctx.ds(c), i, V) == True{} : Bool}

# one step of the core, for any store: the check would run a store that it knows
def body_true(-s: S.St, -us: Array<U32>, -self: U32, -v: U32) -> {C.Live.mark(L.Live.of(s, us, self, v)) == C.Body.mark(True{}, s, us, self, v) : C.Mark}:
  {==}

def type_true(-s: S.St, -us: Array<U32>, -self: U32, -t: U32, -v: U32) -> {C.Body.next(Ch.Check(s, v, t), us, self, v) == C.Type.mark(True{}, s, us, self, t, v) : C.Mark}:
  {==}

def def_true(-s: S.St, -us: Array<U32>, -self: U32, -t: U32, -v: U32) -> {C.Type.next(Ch.Check(s, t, S.T1()), us, self, t, v) == C.Def.mark(True{}, s, us, self, t, v) : C.Mark}:
  {==}

# the answer of the check, and what goes on after it. R: what held before
def body_go(
  b: Bool, -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, hc: Su.Checks(c), +us: Ar.Tree<U32>, fu: P.Uses<us>, +self: U32, +v: U32, +V: Bk.Term, +i: Nat,
  pv: St.Is(c, w, v, V), cv: {St.Closed(V) == True{} : Bool}, ps: St.Placed(St.Ctx.ds(c), self, i),
  -R: Data, r: St.May<m, R>, -Q: Data, q: St.If<b, St.May<m, Q>>
) -> Checked<c, St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), C.Body.mark(b, St.st(m), Ar.arr(U32, us), self, v), Ar.Both<Ar.Both<R, Q>, Live(c, i, V)>>:
  match b q:
    case False{} _:
      Checked{w, m, us, 86, {==}, ok, fu, Marks.no{{==}}, {==}, {==}}
    case True{} q:
      %body_true(St.st(m), Ar.arr(U32, us), self, v) : Checked<c, St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), _, Ar.Both<Ar.Both<R, Q>, Live(c, i, V)>>
      live_mark(c, w, m, ok, hc, us, fu, self, v, V, i, pv, cv, ps, Ar.Both<R, Q>, may_and(m, R, Q, r, if_yes(St.May<m, Q>, q)))

def ext_of(-w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, l: St.Later<w, m, w2, m2>) -> Mg.Ext<w, w2>:
  match l:
    case St.Later{x, _, _, _, _}:
      x

def body_next(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, hc: Su.Checks(c), +us: Ar.Tree<U32>, fu: P.Uses<us>, +self: U32, +v: U32, +V: Bk.Term, +i: Nat,
  pv: St.Is(c, w, v, V), cv: {St.Closed(V) == True{} : Bool}, ps: St.Placed(St.Ctx.ds(c), self, i),
  -R: Data, r: St.May<m, R>, -Q: Data, -z: S.St & Bool, q: St.Said<c, w, m, z, Q>
) -> Checked<c, St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), C.Body.next(z, Ar.arr(U32, us), self, v), Ar.Both<Ar.Both<R, Q>, Live(c, i, V)>>:
  match q:
    case St.Said{w2, +m2, +b, e, ok, +la, q}:
      %Equal.sym(S.St & Bool, z, (St.st(m2), b), e) : Checked<c, St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), C.Body.next(_, Ar.arr(U32, us), self, v), Ar.Both<Ar.Both<R, Q>, Live(c, i, V)>>
      checked_later(c, w, m, w2, m2, C.Body.mark(b, St.st(m2), Ar.arr(U32, us), self, v), Ar.Both<Ar.Both<R, Q>, Live(c, i, V)>, la,
        body_go(b, c, w2, m2, ok, hc, us, fu, self, v, V, i, Mg.Is.up(St.Ctx.N(c), w, w2, ext_of(w, m, w2, m2, la), v, V, pv), cv, ps,
          R, Sk.may_up(m, m2, later_dead(w, m, w2, m2, la), R, r), Q, q))

def Typing(-c: St.Ctx, -T: Bk.Term) -> Data:
  TD.TypedD<St.Ctx.ds(c), Nil{}, T, Th.Term.T1()>

def Body(-c: St.Ctx, -T: Bk.Term, -V: Bk.Term) -> Data:
  TD.TypedD<St.Ctx.ds(c), Nil{}, V, T>

def type_go(
  b: Bool, +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), ba: Sl.Base<c>, +us: Ar.Tree<U32>, fu: P.Uses<us>, +self: U32,
  +t: U32, +T: Bk.Term, +v: U32, +V: Bk.Term, +i: Nat, -R: Data,
  pt: St.Is(c, w, t, T), ct: {St.Closed(T) == True{} : Bool}, +pv: St.Is(c, w, v, V), +cv: {St.Closed(V) == True{} : Bool}, ps: St.Placed(St.Ctx.ds(c), self, i),
  q: St.If<b, St.May<m, R>>
) -> Checked<c, St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), C.Type.mark(b, St.st(m), Ar.arr(U32, us), self, t, v), Ar.Both<Ar.Both<R, Body(c, T, V)>, Live(c, i, V)>>:
  match b q:
    case False{} _:
      Checked{w, m, us, 84, {==}, ok, fu, Marks.no{{==}}, {==}, {==}}
    case True{} q:
      %type_true(St.st(m), Ar.arr(U32, us), self, t, v) : Checked<c, St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), _, Ar.Both<Ar.Both<R, Body(c, T, V)>, Live(c, i, V)>>
      body_next(c, w, m, hc, us, fu, self, v, V, i, pv, cv, ps, R, if_yes(St.May<m, R>, q), Body(c, T, V), Ch.Check(St.st(m), v, t),
        Cl.check(c, w, m, ok, hc, ba, v, t, V, T, pv, pt, cv, ct))

def type_next(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +hc: Su.Checks(c), ba: Sl.Base<c>, +us: Ar.Tree<U32>, fu: P.Uses<us>, +self: U32,
  +t: U32, +T: Bk.Term, +v: U32, +V: Bk.Term, +i: Nat, -R: Data,
  pt: St.Is(c, w, t, T), ct: {St.Closed(T) == True{} : Bool}, pv: St.Is(c, w, v, V), +cv: {St.Closed(V) == True{} : Bool}, ps: St.Placed(St.Ctx.ds(c), self, i),
  -z: S.St & Bool, q: St.Said<c, w, m, z, R>
) -> Checked<c, St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), C.Type.next(z, Ar.arr(U32, us), self, t, v), Ar.Both<Ar.Both<R, Body(c, T, V)>, Live(c, i, V)>>:
  match q:
    case St.Said{w2, +m2, +b, e, ok, +la, q}:
      %Equal.sym(S.St & Bool, z, (St.st(m2), b), e) : Checked<c, St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), C.Type.next(_, Ar.arr(U32, us), self, t, v), Ar.Both<Ar.Both<R, Body(c, T, V)>, Live(c, i, V)>>
      checked_later(c, w, m, w2, m2, C.Type.mark(b, St.st(m2), Ar.arr(U32, us), self, t, v), Ar.Both<Ar.Both<R, Body(c, T, V)>, Live(c, i, V)>, la,
        type_go(b, c, w2, m2, ok, hc, ba, us, fu, self, t, T, v, V, i, R, Mg.Is.up(St.Ctx.N(c), w, w2, ext_of(w, m, w2, m2, la), t, T, pt), ct,
          Mg.Is.up(St.Ctx.N(c), w, w2, ext_of(w, m, w2, m2, la), v, V, pv), cv, ps, q))

# the state m had steps left
def Alive(-m: St.M) -> Data:
  {U32.is_zero(St.M.left(m)) == False{} : Bool}

def alive_go(a: Bool, -m: St.M, -m2: St.M, -Q: Data, ea: {U32.is_zero(St.M.left(m)) == a : Bool}, l: {Bool.or(Bool.not(a), U32.is_zero(St.M.left(m2))) == True{} : Bool}, q: St.May<m2, Q>) -> St.May<m2, Ar.Both<Q, Alive(m)>>:
  match a q:
    case _ St.May.dead{e}:
      St.May.dead{e}
    case True{} St.May.yes{_}:
      St.May.dead{l}
    case False{} St.May.yes{p}:
      St.May.yes{Ar.Both{p, ea}}

def alive_if(+m: St.M, -m2: St.M, -b: Bool, -Q: Data, l: Sk.Dead(m, m2), q: St.If<b, St.May<m2, Q>>) -> St.If<b, St.May<m2, Ar.Both<Q, Alive(m)>>>:
  match q:
    case St.If.no{e}:
      St.If.no{e}
    case St.If.yes{q}:
      St.If.yes{alive_go(U32.is_zero(St.M.left(m)), m, m2, Q, {==}, l, q)}

# an answer that means something comes from a state that had steps left
def said_alive(-c: St.Ctx, -w: Mg.Rows, +m: St.M, -z: S.St & Bool, -Q: Data, q: St.Said<c, w, m, z, Q>) -> St.Said<c, w, m, z, Ar.Both<Q, Alive(m)>>:
  match q:
    case St.Said{w2, +m2, b, e, ok, +la, q}:
      St.Said{w2, m2, b, e, ok, la, alive_if(m, m2, b, Q, later_dead(w, m, w2, m2, la), q)}

def base_t1(-c: St.Ctx, b: Sl.Base<c>) -> St.Is(c, St.Ctx.w0(c), S.T1(), Th.Term.T1()):
  match b:
    case Sl.Base{_, t1, _, _, _}:
      t1

def ok_ext(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>) -> Mg.Ext<St.Ctx.w0(c), w>:
  match ok:
    case St.Ok{_, x0, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      x0

# fresh: the def is the one of the place self
def def_go(
  fresh: Bool, +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +us: Ar.Tree<U32>, fu: P.Uses<us>, +self: U32,
  +t: U32, +T: Bk.Term, +v: U32, +V: Bk.Term, +i: Nat,
  +pt: St.Is(c, St.Ctx.w0(c), t, T), +ct: {St.Closed(T) == True{} : Bool}, pv: St.Is(c, St.Ctx.w0(c), v, V), +cv: {St.Closed(V) == True{} : Bool},
  ps: {fresh == True{} : Bool} -> St.Placed(St.Ctx.ds(c), self, i)
) -> Checked<c, St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), C.Def.mark(fresh, St.st(m), Ar.arr(U32, us), self, t, v), Ar.Both<Ar.Both<Ar.Both<Typing(c, T), Alive(m)>, Body(c, T, V)>, Live(c, i, V)>>:
  match fresh:
    case False{}:
      Checked{w, m, us, 78, {==}, ok, fu, Marks.no{{==}}, {==}, {==}}
    case True{}:
      +x = ok_ext(c, w, m, ok)
      %def_true(St.st(m), Ar.arr(U32, us), self, t, v) : Checked<c, St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), _, Ar.Both<Ar.Both<Ar.Both<Typing(c, T), Alive(m)>, Body(c, T, V)>, Live(c, i, V)>>
      type_next(c, w, m, hc, ba, us, fu, self, t, T, v, V, i, Ar.Both<Typing(c, T), Alive(m)>, Mg.Is.up(St.Ctx.N(c), St.Ctx.w0(c), w, x, t, T, pt), ct, Mg.Is.up(St.Ctx.N(c), St.Ctx.w0(c), w, x, v, V, pv), cv, ps({==}),
        Ch.Check(St.st(m), t, S.T1()),
        said_alive(c, w, m, Ch.Check(St.st(m), t, S.T1()), Typing(c, T), Cl.check(c, w, m, ok, hc, ba, t, S.T1(), T, Th.Term.T1(), Mg.Is.up(St.Ctx.N(c), St.Ctx.w0(c), w, x, t, T, pt), Mg.Is.up(St.Ctx.N(c), St.Ctx.w0(c), w, x, S.T1(), Th.Term.T1(), base_t1(c, ba)), ct, {==})))

# the def that has the place self in the book is good
type Told<-c: St.Ctx, -self: U32> is Data:
  Told{i: Nat, ps: St.Placed(St.Ctx.ds(c), self, i), g: Good<St.Ctx.ds(c), i>}

def marks_map(-m: St.M, -b: U32, -P: Data, -Q: Data, f: P -> Q, q: Marks<m, b, P>) -> Marks<m, b, Q>:
  match q:
    case Marks.no{e}:
      Marks.no{e}
    case Marks.yes{St.May.dead{e}}:
      Marks.yes{St.May.dead{e}}
    case Marks.yes{St.May.yes{p}}:
      Marks.yes{St.May.yes{f(p)}}

def checked_map(-c: St.Ctx, -D: Ar.Tree<S.Def>, -O: Bool, -r: C.Mark, -P: Data, -Q: Data, f: P -> Q, q: Checked<c, D, O, r, P>) -> Checked<c, D, O, r, Q>:
  match q:
    case Checked{w, m, us, b, e, ok, fu, q, ed, eo}:
      Checked{w, m, us, b, e, ok, fu, marks_map(m, b, P, Q, f, q), ed, eo}

def closed_body(+V: Bk.Term, h: {St.Closed(V) == True{} : Bool}) -> {Th.Term.is_closed(V, 0n) == True{} : Bool}:
  Fr.loose_closed(V, 0n,
    (%Equal.sym(Nat, Mg.Term.loose(V), 0n, K.eq.nat(Mg.Term.loose(V), 0n, K.and.l(Nat.is_eq(Mg.Term.loose(V), 0n), Mg.Term.below(V, 0n), h))) : {Nat.is_le(_, 0n) == True{} : Bool}; {==}))

# no def has the place 0
def no_place.go(+self: U32, b: Bool, +e: {U32.is_eq(0, self) == b : Bool}, h: {U32.is_zero(self) == False{} : Bool}) -> {Bool.and(U32.is_eq(0, self), Bool.not(U32.is_zero(self))) == False{} : Bool}:
  match b:
    case False{}:
      %Equal.sym(Bool, U32.is_eq(0, self), False{}, e) : {Bool.and(_, Bool.not(U32.is_zero(self))) == False{} : Bool}
      {==}
    case True{}:
      K.ff({Bool.and(U32.is_eq(0, self), Bool.not(U32.is_zero(self))) == False{} : Bool},
        Equal.sym(Bool, True{}, False{}, (%Equal.sym(U32, 0, self, Q.eq.of(0, self, e)) : {U32.is_zero(_) == False{} : Bool}; h)))

def no_place(+self: U32, z: Bool, e: {U32.is_zero(self) == z : Bool}) -> {Bool.and(U32.is_eq(0, self), Bool.not(U32.is_zero(self))) == False{} : Bool}:
  match z:
    case True{}:
      %Equal.sym(Bool, U32.is_zero(self), True{}, e) : {Bool.and(U32.is_eq(0, self), Bool.not(_)) == False{} : Bool}
      K.and.f(U32.is_eq(0, self))
    case False{}:
      no_place.go(self, U32.is_eq(0, self), {==}, e)

def told(-c: St.Ctx, -m: St.M, +i: Nat, -k: Mg.Name, +T: Bk.Term, +V: Bk.Term, +o: Bool, -self: U32, ps: St.Placed(St.Ctx.ds(c), self, i),
  at: {List.get(&2, Bk.Def, St.Ctx.ds(c), i) == Some{Bk.Def{k, T, V, o}} : Maybe<&2, Bk.Def>}, fi: {Lv.Book.index(St.Ctx.ds(c), k) == Some{i} : Maybe<&2, Nat>},
  ec: {Th.Term.is_closed(V, 0n) == True{} : Bool}, h: Ar.Both<Ar.Both<Ar.Both<Typing(c, T), Alive(m)>, Body(c, T, V)>, Live(c, i, V)>
) -> Ar.Both<Told<c, self>, Alive(m)>:
  match h:
    case Ar.Both{Ar.Both{Ar.Both{pT, al}, pv}, lv}:
      Ar.Both{Told{i, ps, Good{k, T, V, o, at, fi, pT, pv, ec, lv}}, al}

def Def.i(x: S.Def) -> U32:
  match x:
    case S.Def{i, _, _, _}:
      i

def Def.t(x: S.Def) -> U32:
  match x:
    case S.Def{_, t, _, _}:
      t

def Def.b(x: S.Def) -> U32:
  match x:
    case S.Def{_, _, b, _}:
      b

def place_here(-c: St.Ctx, +i: U32, +self: U32, -j: Nat, h: {Bool.and(U32.is_eq(i, self), Bool.not(U32.is_zero(self))) == True{} : Bool}, p: St.Placed(St.Ctx.ds(c), i, j)) -> St.Placed(St.Ctx.ds(c), self, j):
  %Q.eq.of(i, self, K.and.l(U32.is_eq(i, self), Bool.not(U32.is_zero(self)), h)) : St.Placed(St.Ctx.ds(c), _, j)
  p

def def_some(
  y: Bool, +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +us: Ar.Tree<U32>, fu: P.Uses<us>, +self: U32,
  -k: Mg.Name, +pi: U32, +t: U32, +T: Bk.Term, +b: U32, +v: Bk.Term, +op: Bool, +j: Nat, ey: {Bool.and(U32.is_eq(pi, self), Bool.not(U32.is_zero(self))) == y : Bool},
  pl: St.Placed(St.Ctx.ds(c), pi, j),
  +at: {List.get(&2, Bk.Def, St.Ctx.ds(c), j) == Some{Bk.Def{k, T, v, op}} : Maybe<&2, Bk.Def>}, +fi: {Lv.Book.index(St.Ctx.ds(c), k) == Some{j} : Maybe<&2, Nat>},
  +pt: St.Is(c, St.Ctx.w0(c), t, T), +ct: {St.Closed(T) == True{} : Bool}, pb: St.Is(c, St.Ctx.w0(c), b, v), +cv: {St.Closed(v) == True{} : Bool}
) -> Checked<c, St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), C.Def.mark(y, St.st(m), Ar.arr(U32, us), self, t, b), Ar.Both<Told<c, self>, Alive(m)>>:
  match y:
    case False{}:
      Checked{w, m, us, 78, {==}, ok, fu, Marks.no{{==}}, {==}, {==}}
    case True{}:
      +ps = place_here(c, pi, self, j, ey, pl)
      checked_map(c, St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), C.Def.mark(True{}, St.st(m), Ar.arr(U32, us), self, t, b), Ar.Both<Ar.Both<Ar.Both<Typing(c, T), Alive(m)>, Body(c, T, v)>, Live(c, j, v)>, Ar.Both<Told<c, self>, Alive(m)>,
        h => told(c, m, j, k, T, v, op, self, ps, at, fi, closed_body(v, cv), h),
        def_go(True{}, c, w, m, ok, hc, ba, us, fu, self, t, T, b, v, j, pt, ct, pb, cv, _ => ps))

def Def.open(x: S.Def) -> Bool:
  match x:
    case S.Def{_, _, _, f}:
      U32.is_eq(U32.and(f, 1), 1)

# a def with the flag has no check while the mark is there
def shut_open(-P: Data, -N: Mg.Names, -x: S.Def, -i: U32, -t: U32, -b: U32, -f: U32, sh: {St.Shut(N) == True{} : Bool}, e: {x == S.Def{i, t, b, f} : S.Def}, op: {U32.is_eq(U32.and(f, 1), 1) == True{} : Bool}, so: {Bool.and(St.Shut(N), Def.open(x)) == False{} : Bool}) -> P:
  K.ft(P, (%op : {_ == False{} : Bool}; %sh : {Bool.and(_, U32.is_eq(U32.and(f, 1), 1)) == False{} : Bool}; %e : {Bool.and(St.Shut(N), Def.open(_)) == False{} : Bool}; so))

# the name of the def x is not cut, or x has not the place self
type Meant<-N: Mg.Names, -k: U32, -x: S.Def, -self: U32> is Data:
  Meant.open{cu: {Mg.Names.cut(N, k) == False{} : Bool}, so: {Bool.and(St.Shut(N), Def.open(x)) == False{} : Bool}}
  Meant.other{e: {Bool.and(U32.is_eq(Def.i(x), self), Bool.not(U32.is_zero(self))) == False{} : Bool}}

# the def x of the table, whose place is self
def def_checked(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +us: Ar.Tree<U32>, fu: P.Uses<us>, +self: U32,
  -k: U32, +x: S.Def, o: St.DefOk<St.Ctx.N(c), St.Ctx.ds(c), St.Ctx.w0(c), k, x>, me: Meant<St.Ctx.N(c), k, x, self>
) -> Checked<c, St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), C.Def.mark(Bool.and(U32.is_eq(Def.i(x), self), Bool.not(U32.is_zero(self))), St.st(m), Ar.arr(U32, us), self, Def.t(x), Def.b(x)), Ar.Both<Told<c, self>, Alive(m)>>:
  match o me:
    case St.DefOk.none{e} _:
      %Equal.sym(S.Def, x, S.Def{0, 0, 0, 0}, e) : Checked<c, St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), C.Def.mark(Bool.and(U32.is_eq(Def.i(_), self), Bool.not(U32.is_zero(self))), St.st(m), Ar.arr(U32, us), self, Def.t(_), Def.b(_)), Ar.Both<Told<c, self>, Alive(m)>>
      %Equal.sym(Bool, Bool.and(U32.is_eq(0, self), Bool.not(U32.is_zero(self))), False{}, no_place(self, U32.is_zero(self), {==})) : Checked<c, St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), C.Def.mark(_, St.st(m), Ar.arr(U32, us), self, 0, 0), Ar.Both<Told<c, self>, Alive(m)>>
      Checked{w, m, us, 78, {==}, ok, fu, Marks.no{{==}}, {==}, {==}}
    case St.DefOk.out{kc, _, _} Meant.open{cu, so}:
      St.cut_open(Checked<c, St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), C.Def.mark(Bool.and(U32.is_eq(Def.i(x), self), Bool.not(U32.is_zero(self))), St.st(m), Ar.arr(U32, us), self, Def.t(x), Def.b(x)), Ar.Both<Told<c, self>, Alive(m)>>, Mg.Names.cut(St.Ctx.N(c), k), kc, cu)
    case St.DefOk.shut{sh, i, t, b, f, e, j, T, v, hk, nz, pl, gi, gb, gj, pt, ct, nt, op} Meant.open{cu, so}:
      shut_open(Checked<c, St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), C.Def.mark(Bool.and(U32.is_eq(Def.i(x), self), Bool.not(U32.is_zero(self))), St.st(m), Ar.arr(U32, us), self, Def.t(x), Def.b(x)), Ar.Both<Told<c, self>, Alive(m)>>, St.Ctx.N(c), x, i, t, b, f, sh, e, op, so)
    case St.DefOk.shut{sh, i, t, b, f, e0, j, T, v, hk, nz, pl, gi, gb, gj, pt, ct, nt, op} Meant.other{e}:
      %Equal.sym(Bool, Bool.and(U32.is_eq(Def.i(x), self), Bool.not(U32.is_zero(self))), False{}, e) : Checked<c, St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), C.Def.mark(_, St.st(m), Ar.arr(U32, us), self, Def.t(x), Def.b(x)), Ar.Both<Told<c, self>, Alive(m)>>
      Checked{w, m, us, 78, {==}, ok, fu, Marks.no{{==}}, {==}, {==}}
    case St.DefOk.out{kc, _, _} Meant.other{e}:
      %Equal.sym(Bool, Bool.and(U32.is_eq(Def.i(x), self), Bool.not(U32.is_zero(self))), False{}, e) : Checked<c, St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), C.Def.mark(_, St.st(m), Ar.arr(U32, us), self, Def.t(x), Def.b(x)), Ar.Both<Told<c, self>, Alive(m)>>
      Checked{w, m, us, 78, {==}, ok, fu, Marks.no{{==}}, {==}, {==}}
    case St.DefOk.some{+i, +t, +b, f, e, +j, +T, +v, +op, hk, nz, +pl, +gi, gb, +gj, pt, pb, ct, +cv, nt, nb, of, ru} _:
      %Equal.sym(S.Def, x, S.Def{i, t, b, f}, e) : Checked<c, St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), C.Def.mark(Bool.and(U32.is_eq(Def.i(_), self), Bool.not(U32.is_zero(self))), St.st(m), Ar.arr(U32, us), self, Def.t(_), Def.b(_)), Ar.Both<Told<c, self>, Alive(m)>>
      +y = Bool.and(U32.is_eq(i, self), Bool.not(U32.is_zero(self)))
      def_some(y, c, w, m, ok, hc, ba, us, fu, self, Mg.Names.get(St.Ctx.N(c), k), i, t, T, b, v, op, j, {==}, pl, gi, gj, pt, ct, pb, cv)

def check_eq(-s: S.St, x: S.Def, -us: Array<U32>, -self: U32, -steps: U32) ->
  {C.Def.mark(Bool.and(U32.is_eq(Def.i(x), self), Bool.not(U32.is_zero(self))), C.St.begin(s, Def.open(x), steps), us, self, Def.t(x), Def.b(x)) == C.Def.check(C.Found{s, x}, us, self, steps) : C.Mark}:
  match x:
    case S.Def{i, t, b, f}:
      {==}

def of_eq(m: St.M, +k: U32) -> {C.Def.of(St.st(m), k) == C.Found{St.st(m), P.At(S.Def, St.World.defs(St.M.w(m)), k)} : C.Found}:
  match m:
    case St.M{+rows, +heads, +mask, +weak, +n, +g, +new, +left, St.World{+book, +bm, +defs, +same, +seen, +log, +logged, +turn, +mark, +wtop, +wera, +open}}:
      %Equal.sym(Array<S.Def> & S.Def, Array.get(S.Def, Ar.arr(S.Def, defs), k), (Ar.arr(S.Def, defs), P.At(S.Def, defs, k)), P.get_is(S.Def, defs, k)) :
        {C.Def.got(S.World.def.at(_, Ar.arr(S.Head, book), bm, Ar.arr(S.Same, same), Ar.arr(U32, seen), Ar.arr(U32, log), logged, turn, mark, wtop, wera, open), Ar.arr(S.Row, rows), left, Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, new)
          == C.Found{St.st(St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}), P.At(S.Def, defs, k)} : C.Found}
      {==}

# the table of the defs, as the book left it
def any_def(-c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, hc: Su.Checks(c), +k: U32) -> Tp.AnyDef<St.Ctx.N(c), St.Ctx.ds(c), St.Ctx.w0(c), P.At(S.Def, St.World.defs(St.M.w(m)), k)>:
  match ok:
    case St.Ok{_, _, _, _, _, _, _, _, _, _, _, _, _, St.Based.check{e, _, _, _, _, _, +dn, fd, _, _, de}, _}:
      Tp.defs_any(St.Ctx.N(c), St.Ctx.ds(c), St.Ctx.w0(c), St.World.defs(St.M.w(m)), dn, k, fd, de)
    case St.Ok{_, _, _, _, _, _, _, _, _, _, _, _, _, St.Based.read{e, _, _, _, _, _, _, _, _, _}, _}:
      tt_ff(Tp.AnyDef<St.Ctx.N(c), St.Ctx.ds(c), St.Ctx.w0(c), P.At(S.Def, St.World.defs(St.M.w(m)), k)>, St.Ctx.checks(c), hc, e)

def fst(-A: Data, -B: Data, h: Ar.Both<A, B>) -> A:
  match h:
    case Ar.Both{a, _}:
      a

def begun_checked(+c: St.Ctx, -D: Ar.Tree<S.Def>, -O: Bool, -s: S.St, b: Begun<c, D, O, s>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +uc: St.Uncut(St.Ctx.N(c)), +us: Ar.Tree<U32>, fu: P.Uses<us>, +self: U32, +x: S.Def, a: Tp.AnyDef<St.Ctx.N(c), St.Ctx.ds(c), St.Ctx.w0(c), x>) ->
  Checked<c, D, O, C.Def.mark(Bool.and(U32.is_eq(Def.i(x), self), Bool.not(U32.is_zero(self))), s, Ar.arr(U32, us), self, Def.t(x), Def.b(x)), Told<c, self>>:
  match b a:
    case Begun{w, +m, e, ok, ed, eo} Tp.AnyDef{k, o}:
      %ed : Checked<c, _, O, C.Def.mark(Bool.and(U32.is_eq(Def.i(x), self), Bool.not(U32.is_zero(self))), s, Ar.arr(U32, us), self, Def.t(x), Def.b(x)), Told<c, self>>
      %eo : Checked<c, St.World.defs(St.M.w(m)), _, C.Def.mark(Bool.and(U32.is_eq(Def.i(x), self), Bool.not(U32.is_zero(self))), s, Ar.arr(U32, us), self, Def.t(x), Def.b(x)), Told<c, self>>
      %Equal.sym(S.St, s, St.st(m), e) : Checked<c, St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), C.Def.mark(Bool.and(U32.is_eq(Def.i(x), self), Bool.not(U32.is_zero(self))), _, Ar.arr(U32, us), self, Def.t(x), Def.b(x)), Told<c, self>>
      checked_map(c, St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), C.Def.mark(Bool.and(U32.is_eq(Def.i(x), self), Bool.not(U32.is_zero(self))), St.st(m), Ar.arr(U32, us), self, Def.t(x), Def.b(x)), Ar.Both<Told<c, self>, Alive(m)>, Told<c, self>, h => fst(Told<c, self>, Alive(m), h),
        def_checked(c, w, m, ok, hc, ba, us, fu, self, k, x, o, Meant.open{St.uncut_open(St.Ctx.N(c), k, uc), St.shut_no(St.Ctx.N(c), Def.open(x), St.uncut_shut(St.Ctx.N(c), uc))}))

# the def of any number k, for the place self
# what the facts of all defs may be when the def under the name k is checked
def FactsOf(-c: St.Ctx, -m: St.M, -k: U32) -> Data:
  FactsAt<St.Ctx.ds(c), Def.open(P.At(S.Def, St.World.defs(St.M.w(m)), k)), St.World.era(St.M.w(m))>

def def_check(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), ba: Sl.Base<c>, +uc: St.Uncut(St.Ctx.N(c)), +us: Ar.Tree<U32>, fu: P.Uses<us>, +self: U32, +k: U32, +steps: U32,
  hl: {Nat.is_le(Nat.add(St.Mark(m), U32.to_nat(steps)), P.Pow(St.Ctx.d(c))) == True{} : Bool}, fs: FactsOf(c, m, k)
) -> Checked<c, St.World.defs(St.M.w(m)), Def.open(P.At(S.Def, St.World.defs(St.M.w(m)), k)), C.Def.check(C.Def.of(St.st(m), k), Ar.arr(U32, us), self, steps), Told<c, self>>:
  +x = P.At(S.Def, St.World.defs(St.M.w(m)), k)
  %Equal.sym(C.Found, C.Def.of(St.st(m), k), C.Found{St.st(m), x}, of_eq(m, k)) : Checked<c, St.World.defs(St.M.w(m)), Def.open(P.At(S.Def, St.World.defs(St.M.w(m)), k)), C.Def.check(_, Ar.arr(U32, us), self, steps), Told<c, self>>
  %check_eq(St.st(m), x, Ar.arr(U32, us), self, steps) : Checked<c, St.World.defs(St.M.w(m)), Def.open(P.At(S.Def, St.World.defs(St.M.w(m)), k)), _, Told<c, self>>
  begun_checked(c, St.World.defs(St.M.w(m)), Def.open(x), C.St.begin(St.st(m), Def.open(x), steps), begin(c, w, m, ok, hc, Def.open(x), steps, hl, St.shut_no(St.Ctx.N(c), Def.open(x), St.uncut_shut(St.Ctx.N(c), uc)), fs), hc, ba, uc, us, fu, self, x, any_def(c, w, m, ok, hc, k))

# A check that said 1
# -------------------

# the core said 1 for the place self, from a good state. It is Data, so that a proof may look at the check again
type Run<-c: St.Ctx, -self: U32> is Data:
  Run{
    x: St.Ctx, ex: {x == c : St.Ctx}, -w: Mg.Rows, m: St.M, us: Ar.Tree<U32>, k: U32, steps: U32, m2: St.M, us2: Ar.Tree<U32>, b: U32,
    ok: St.Ok<c, w, m>, fx: Fixed<c>, fu: P.Uses<us>,
    hl: {Nat.is_le(Nat.add(St.Mark(m), U32.to_nat(steps)), P.Pow(St.Ctx.d(c))) == True{} : Bool}, fs: FactsOf(c, m, k),
    e: {C.Def.check(C.Def.of(St.st(m), k), Ar.arr(U32, us), self, steps) == C.Mark{St.st(m2), Ar.arr(U32, us2), b} : C.Mark},
    al: Alive(m2), h1: {Is1(b) == True{} : Bool}}

def run_marks(z: Bool, y: Bool, -c: St.Ctx, +x: St.Ctx, ex: {x == c : St.Ctx}, -w: Mg.Rows, +m: St.M, +us: Ar.Tree<U32>, -self: U32, +k: U32, +steps: U32, +m2: St.M, +us2: Ar.Tree<U32>, +b: U32,
  ok: St.Ok<c, w, m>, fx: Fixed<c>, fu: P.Uses<us>, hl: {Nat.is_le(Nat.add(St.Mark(m), U32.to_nat(steps)), P.Pow(St.Ctx.d(c))) == True{} : Bool}, fs: FactsOf(c, m, k),
  e: {C.Def.check(C.Def.of(St.st(m), k), Ar.arr(U32, us), self, steps) == C.Mark{St.st(m2), Ar.arr(U32, us2), b} : C.Mark},
  ez: {U32.is_zero(St.M.left(m2)) == z : Bool}, ey: {Is1(b) == y : Bool}) -> Marks<m2, b, Run<c, self>>:
  match z y:
    case True{} _:
      Marks.yes{St.May.dead{ez}}
    case False{} False{}:
      Marks.no{ey}
    case False{} True{}:
      Marks.yes{St.May.yes{Run{x, ex, w, m, us, k, steps, m2, us2, b, ok, fx, fu, hl, fs, e, ez, ey}}}

def run_of(-c: St.Ctx, +x: St.Ctx, ex: {x == c : St.Ctx}, -w: Mg.Rows, +m: St.M, +us: Ar.Tree<U32>, -self: U32, +k: U32, +steps: U32,
  ok: St.Ok<c, w, m>, fx: Fixed<c>, fu: P.Uses<us>, hl: {Nat.is_le(Nat.add(St.Mark(m), U32.to_nat(steps)), P.Pow(St.Ctx.d(c))) == True{} : Bool}, fs: FactsOf(c, m, k),
  -Q: Data, q: Checked<c, St.World.defs(St.M.w(m)), Def.open(P.At(S.Def, St.World.defs(St.M.w(m)), k)), C.Def.check(C.Def.of(St.st(m), k), Ar.arr(U32, us), self, steps), Q>) -> Checked<c, St.World.defs(St.M.w(m)), Def.open(P.At(S.Def, St.World.defs(St.M.w(m)), k)), C.Def.check(C.Def.of(St.st(m), k), Ar.arr(U32, us), self, steps), Run<c, self>>:
  match q:
    case Checked{w2, +m2, +us2, +b, +e, ok2, fu2, _, ed, eo}:
      Checked{w2, m2, us2, b, e, ok2, fu2, run_marks(U32.is_zero(St.M.left(m2)), Is1(b), c, x, ex, w, m, us, self, k, steps, m2, us2, b, ok, fx, fu, hl, fs, e, {==}, {==}), ed, eo}

# the check of a def, with the state that it began with
def def_run(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, fx: Fixed<c>, +us: Ar.Tree<U32>, +fu: P.Uses<us>, +self: U32, +k: U32, +steps: U32,
  +hl: {Nat.is_le(Nat.add(St.Mark(m), U32.to_nat(steps)), P.Pow(St.Ctx.d(c))) == True{} : Bool}, +fs: FactsOf(c, m, k)
) -> Checked<c, St.World.defs(St.M.w(m)), Def.open(P.At(S.Def, St.World.defs(St.M.w(m)), k)), C.Def.check(C.Def.of(St.st(m), k), Ar.arr(U32, us), self, steps), Run<c, self>>:
  match fx:
    case Fixed{+hc, +hn, +ba, +uc}:
      run_of(c, c, {==}, w, m, us, self, k, steps, ok, Fixed{hc, hn, ba, uc}, fu, hl, fs, Told<c, self>, def_check(c, w, m, ok, hc, ba, uc, us, fu, self, k, steps, hl, fs))

def Mark.b(r: C.Mark) -> U32:
  match r:
    case C.Mark{_, _, b}:
      b

def Mark.left(r: C.Mark) -> U32:
  match r:
    case C.Mark{S.St{_, x, _}, _, _}:
      x

def left_is(m: St.M, -us: Array<U32>, -b: U32) -> {Mark.left(C.Mark{St.st(m), us, b}) == St.M.left(m) : U32}:
  match m:
    case St.M{rows, heads, mask, weak, n, g, new, left, w}:
      {==}

# the answer 1 is that of the check: what it says holds
def marked(-c: St.Ctx, -r: C.Mark, -Q: Data, -m2: St.M, +n2: St.M, en: {n2 == m2 : St.M}, -us2: Ar.Tree<U32>, -b: U32, +e: {r == C.Mark{St.st(m2), Ar.arr(U32, us2), b} : C.Mark}, +al: Alive(m2), +h1: {Is1(b) == True{} : Bool}, -D: Ar.Tree<S.Def>, -O: Bool, q: Checked<c, D, O, r, Q>) -> Q:
  match q:
    case Checked{w, +m, us, +b1, +e1, ok, fu, Marks.no{no}, _, _}:
      +eb : {b1 == b : U32} = Equal.trans(U32, b1, Mark.b(r), b, Equal.sym(U32, Mark.b(r), b1, Equal.cong(C.Mark, U32, z => Mark.b(z), r, C.Mark{St.st(m), Ar.arr(U32, us), b1}, e1)), Equal.cong(C.Mark, U32, z => Mark.b(z), r, C.Mark{St.st(m2), Ar.arr(U32, us2), b}, e))
      tt_ff(Q, Is1(b), h1, (%eb : {Is1(_) == False{} : Bool}; no))
    case Checked{w, +m, us, +b1, +e1, ok, fu, Marks.yes{St.May.dead{de}}, _, _}:
      +e3 : {St.M.left(m) == St.M.left(m2) : U32} =
        Equal.trans(U32, St.M.left(m), Mark.left(C.Mark{St.st(m), Ar.arr(U32, us), b1}), St.M.left(m2), Equal.sym(U32, Mark.left(C.Mark{St.st(m), Ar.arr(U32, us), b1}), St.M.left(m), left_is(m, Ar.arr(U32, us), b1)),
          Equal.trans(U32, Mark.left(C.Mark{St.st(m), Ar.arr(U32, us), b1}), Mark.left(r), St.M.left(m2), Equal.sym(U32, Mark.left(r), Mark.left(C.Mark{St.st(m), Ar.arr(U32, us), b1}), Equal.cong(C.Mark, U32, z => Mark.left(z), r, C.Mark{St.st(m), Ar.arr(U32, us), b1}, e1)),
            Equal.trans(U32, Mark.left(r), Mark.left(C.Mark{St.st(m2), Ar.arr(U32, us2), b}), St.M.left(m2), Equal.cong(C.Mark, U32, z => Mark.left(z), r, C.Mark{St.st(m2), Ar.arr(U32, us2), b}, e),
              (%en : {Mark.left(C.Mark{St.st(_), Ar.arr(U32, us2), b}) == St.M.left(_) : U32}; left_is(n2, Ar.arr(U32, us2), b)))))
      tt_ff(Q, U32.is_zero(St.M.left(m2)), (%e3 : {U32.is_zero(_) == True{} : Bool}; de), al)
    case Checked{w, m, us, b1, e1, ok, fu, Marks.yes{St.May.yes{p}}, _, _}:
      p

# what the 1 says
def told_of(-c: St.Ctx, +self: U32, q: Run<c, self>) -> Told<c, self>:
  match q:
    case Run{+x, +ex, w, +m, +us, +k, +steps, +m2, us2, b, ok, Fixed{hc, hn, ba, uc}, fu, hl, fs, e, al, h1}:
      %ex : Told<_, self>
      +xe = Equal.sym(St.Ctx, x, c, ex)
      marked(x, C.Def.check(C.Def.of(St.st(m), k), Ar.arr(U32, us), self, steps), Told<x, self>, m2, m2, {==}, us2, b, e, al, h1, St.World.defs(St.M.w(m)), Def.open(P.At(S.Def, St.World.defs(St.M.w(m)), k)),
        def_check(x, w, m, (%xe : St.Ok<_, w, m>; ok), (%xe : Su.Checks(_); hc), (%xe : Sl.Base<_>; ba), (%xe : St.Uncut(St.Ctx.N(_)); uc), us, fu, self, k, steps,
          (%xe : {Nat.is_le(Nat.add(St.Mark(m), U32.to_nat(steps)), P.Pow(St.Ctx.d(_))) == True{} : Bool}; hl), (%xe : FactsOf(_, m, k); fs)))
