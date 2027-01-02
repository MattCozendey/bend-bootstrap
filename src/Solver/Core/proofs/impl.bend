import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
import ../store.bend as S
import ../check.bend as Ch
import ../live.bend as L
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
import ./store_keep.bend as Sk
import ./store_grow.bend as Gr
import ./rows_base.bend as Rs
import ./rows_facts.bend as Rf
import ./sealed.bend as Se
import ../../../Shared/proofs/split.bend as By
import ../../../Theory/proofs/act.bend as Ac
import ./check_step.bend as Che
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/proofs/u32.bend as U3
import ./terms.bend as Te

# The check of a def, and the defs one after the other
# ====================================================

# A new stamp
# -----------
#
# What a table has under a stamp up to g is old under g2.

def heads_old(-k: Bool, -w: Mg.Rows, -w2: Mg.Rows, +g: U32, +g2: U32, +l: K.Yes(St.Lt(g, g2)), -a: Ar.Tree<S.Head>, p: Ar.All<S.Head, h => St.HeadOk<k, w, g, h>, a>) -> Ar.All<S.Head, h => St.HeadOk<k, w2, g2, h>, a>:
  match p:
    case Ar.All.leaf{+x, px, e}:
      Ar.All.leaf{x, {\{St.HeadOk.old: +h2 => r => e2 => lt => St.HeadOk.old{h2, r, e2, Sk.lt_trans(h2, g, g2, lt, l)}; \{St.HeadOk.now: r => e2 => _ => St.HeadOk.old{g, r, e2, l}; \{}}} : @p2: St.HeadOk<k, w, g, x> -> St.HeadOk<k, w2, g2, x>}(px), e}
    case Ar.All.node{+xs, +ys, l1, l2, e}:
      Ar.All.node{xs, ys, heads_old(k, w, w2, g, g2, l, xs, l1), heads_old(k, w, w2, g, g2, l, ys, l2), e}

def weaks_old(-N: Mg.Names, -ds: List<&2, Bk.Def>, -N2: Mg.Names, -ds2: List<&2, Bk.Def>, -w: Mg.Rows, -w2: Mg.Rows, -m: St.M, -m2: St.M, +g: U32, +g2: U32, +l: K.Yes(St.Lt(g, g2)), -a: Ar.Tree<S.Weak>, p: Ar.All<S.Weak, h => St.WeakOk<N, ds, w, g, m, h>, a>) -> Ar.All<S.Weak, h => St.WeakOk<N2, ds2, w2, g2, m2, h>, a>:
  match p:
    case Ar.All.leaf{+x, px, e}:
      Ar.All.leaf{x, {\{St.WeakOk.old: +h2 => t => r => e2 => lt => St.WeakOk.old{h2, t, r, e2, Sk.lt_trans(h2, g, g2, lt, l)}; \{St.WeakOk.now: t => r => e2 => _ => _ => _ => _ => _ => _ => St.WeakOk.old{g, t, r, e2, l}; \{}}} : @p2: St.WeakOk<N, ds, w, g, m, x> -> St.WeakOk<N2, ds2, w2, g2, m2, x>}(px), e}
    case Ar.All.node{+xs, +ys, l1, l2, e}:
      Ar.All.node{xs, ys, weaks_old(N, ds, N2, ds2, w, w2, m, m2, g, g2, l, xs, l1), weaks_old(N, ds, N2, ds2, w, w2, m, m2, g, g2, l, ys, l2), e}

def sames_old(-N: Mg.Names, -ds: List<&2, Bk.Def>, -N2: Mg.Names, -ds2: List<&2, Bk.Def>, -w: Mg.Rows, -w2: Mg.Rows, -m: St.M, -m2: St.M, +g: U32, +g2: U32, +l: K.Yes(St.Lt(g, g2)), -a: Ar.Tree<S.Same>, p: Ar.All<S.Same, h => St.SameOk<N, ds, w, g, m, h>, a>) -> Ar.All<S.Same, h => St.SameOk<N2, ds2, w2, g2, m2, h>, a>:
  match p:
    case Ar.All.leaf{+x, px, e}:
      Ar.All.leaf{x, {\{St.SameOk.old: +h2 => a2 => b => r => e2 => lt => St.SameOk.old{h2, a2, b, r, e2, Sk.lt_trans(h2, g, g2, lt, l)}; \{St.SameOk.no: w3079 => w3080 => w3081 => w3082 => St.SameOk.no{w3079, w3080, w3081, w3082}; \{St.SameOk.now: a2 => b => r => e2 => _ => _ => _ => _ => _ => St.SameOk.old{g, a2, b, r, e2, l}; \{}}}} : @p2: St.SameOk<N, ds, w, g, m, x> -> St.SameOk<N2, ds2, w2, g2, m2, x>}(px), e}
    case Ar.All.node{+xs, +ys, l1, l2, e}:
      Ar.All.node{xs, ys, sames_old(N, ds, N2, ds2, w, w2, m, m2, g, g2, l, xs, l1), sames_old(N, ds, N2, ds2, w, w2, m, m2, g, g2, l, ys, l2), e}

# The beginning of a check
# ------------------------

# D: the table of the defs, O: whether the check opens opaque defs
type Begun<-c: St.Ctx, -D: Ar.Tree<S.Def>, -O: Bool, -r: S.St> is Data:
  Begun{-w: Mg.Rows, m: St.M, e: {r == St.st(m) : S.St}, ok: St.Ok<c, w, m>, ed: {St.World.defs(St.M.w(m)) == D : Ar.Tree<S.Def>}, eo: {St.World.open(St.M.w(m)) == O : Bool}}
def flip(-c: St.Ctx, h: K.Yes(St.Ctx.checks(c))) -> {True{} == St.Ctx.checks(c) : Bool}:
  Equal.sym(Bool, St.Ctx.checks(c), True{}, h)

def stamp_or(+m: St.M, +g: U32, +hi: U32, e: {St.M.g(m) == g : U32}, h: K.Yes(St.Lt(g, hi))) -> K.Yes(Bool.or(Bool.not(St.is_eq.small(m)), St.Lt(St.M.g(m), hi))):
  Bo.or.r(Bool.not(St.is_eq.small(m)), St.Lt(St.M.g(m), hi), (%Equal.sym(U32, St.M.g(m), g, e) : K.Yes(St.Lt(_, hi)); h))

def stamp_same(-m: St.M, -m2: St.M, -hi: U32, eg: {St.M.g(m) == St.M.g(m2) : U32}, em: {St.M.mask(m) == St.M.mask(m2) : U32}, h: K.Yes(Bool.or(Bool.not(St.is_eq.small(m)), St.Lt(St.M.g(m), hi)))) -> K.Yes(Bool.or(Bool.not(St.is_eq.small(m2)), St.Lt(St.M.g(m2), hi))):
  %eg : K.Yes(Bool.or(Bool.not(St.is_eq.small(m2)), St.Lt(_, hi)))
  %em : K.Yes(Bool.or(Bool.not(U32.is_eq(_, S.Mask.small())), St.Lt(St.M.g(m), hi)))
  h

# what the facts of all defs may be in the world of the next def: none is kept, or the book is sealed
type FactsAt<-ds: List<&2, Bk.Def>, -open: Bool, -era: U32> is Data:
  FactsAt.off{e: K.Yes(Bool.or(open, U32.is_zero(era)))}
  FactsAt.on{e: {Se.Sealed(ds) == ds : List<&2, Bk.Def>}}

def facts_at(-ds: List<&2, Bk.Def>, -open: Bool, -era: U32, -x: St.World, eo: {St.World.open(x) == open : Bool}, ee: {St.World.era(x) == era : U32}, f: FactsAt<ds, open, era>) -> St.Facts<ds, x>:
  match f:
    case FactsAt.off{e}:
      St.Facts.off{(%Equal.sym(Bool, St.World.open(x), open, eo) : K.Yes(Bool.or(_, U32.is_zero(St.World.era(x)))); %Equal.sym(U32, St.World.era(x), era, ee) : K.Yes(Bool.or(open, U32.is_zero(_))); e)}
    case FactsAt.on{e}:
      St.Facts.on{e}

# the rows of a check are gone: what stays is the rows of the book and of its arena
def begin_check(
  -c: St.Ctx, -w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left0: U32,
  +book: Ar.Tree<S.Head>, +bm: U32, +defs: Ar.Tree<S.Def>, +same: Ar.Tree<S.Same>, +seen: Ar.Tree<U32>, +log: Ar.Tree<U32>, +logged: U32, +turn: U32, +mark: U32, +wtop: U32, +wera: U32, +open0: Bool,
  ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left0, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open0}}>,
  +hc: K.Yes(St.Ctx.checks(c)), +open: Bool, +left: U32,
  hl: K.Yes(Nat.is_le(Te.add.of2(mark, left), P.Pow(St.Ctx.d(c)))),
  so: K.No(Bool.and(St.Shut(St.Ctx.N(c)), open)), fs: FactsAt<St.Ctx.ds(c), open, wera>, +es: K.Yes(U32.is_lt(g, 4294967280))
) -> Begun<c, defs, open, St.st(St.M{rows, heads, S.Mask.small(), weak, mark, T.Next(g), 2147483648, left, St.World{book, bm, defs, same, seen, log, 0, U32.inc(turn), mark, wtop, wera, open}})>:
  match ok:
    case St.Ok{no, +x0, +d, St.Room{+le, +de2}, fr2, St.Rows.Held{+u, +eu, +rk}, _, _, hs, St.Weaks{+wx, +wy, we, wsx, wsy, wnear, wfar}, _, _, _, St.Based.check{+e, +fr, +et, +tm, +b0, +ob, +dn, +fd, +fn, +ln, +de}, St.WorldOk{+hb, _, _, _, _, _, St.Sames{+sx, +sy, se, ssx, ssy, snear, sfar, _}, _}}:
      -t1 = St.Ctx.checks(c)
      +g2 = T.Next(g)
      +l = T.next_more(g, es)
      +M0 = U32.to_nat(mark)
      +m : St.M = St.M{rows, heads, mask, weak, n, g, new, left0, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open0}}
      +w2 : St.World = St.World{book, bm, defs, same, seen, log, 0, U32.inc(turn), mark, wtop, wera, open}
      +m2 : St.M = St.M{rows, heads, S.Mask.small(), weak, mark, g2, 2147483648, left, w2}
      +rku : St.Rows.Ok(t1, M0, u, u, rows) = rk
      +wb = St.Base(u)
      +x1 : Mg.Ext<St.Ctx.w0(c), St.Base(u)> = (%b0 : Mg.Ext<_, St.Base(u)>; Rf.ext_base(St.Ctx.w0(c), u, (%Equal.sym(Mg.Rows, u, w, eu) : Mg.Ext<St.Ctx.w0(c), _>; x0)))
      +nc : {St.Nc(St.Base(u)) == 0n : Nat} = Rs.nc_base(u)
      +nb : {St.Nb(St.Base(u)) == St.Nb(u) : Nat} = Rs.nb_base(u)
      Begun{St.Base(u), m2, {==},
        St.Ok{no, x1, d, St.Room{le, de2}, fr2,
          St.Rows.Held{St.Base(u), {==}, Rs.rows_base(t1, M0, u, u, rows, rku)},
          (%Equal.sym(Bool, t1, True{}, hc) : {mark == U.U(St.Next(_, M0, St.Base(u))) : U32};
           %Equal.sym(Nat, St.Nc(St.Base(u)), 0n, nc) : {mark == U.U(Nat.add(_, M0)) : U32}; Equal.sym(U32, U.U(M0), mark, U3.back(mark))),
          (%Equal.sym(Bool, t1, True{}, hc) : K.Yes(Nat.is_le(Nat.add(St.Next(_, M0, St.Base(u)), U32.to_nat(left)), P.Pow(d)));
           %Equal.sym(Nat, St.Nc(St.Base(u)), 0n, nc) : K.Yes(Nat.is_le(Nat.add(Nat.add(_, M0), U32.to_nat(left)), P.Pow(d)));
           %Equal.sym(Nat, d, St.Ctx.d(c), de2) : K.Yes(Nat.is_le(Nat.add(M0, U32.to_nat(left)), P.Pow(_))); hl),
          heads_old(t1, w, St.Base(u), g, g2, l, heads, hs),
          St.Weaks{wx, wy, we, wsx, wsy, weaks_old(St.Ctx.N(c), St.Ctx.ds(c), St.Ctx.N(c), St.Ctx.ds(c), w, St.Base(u), m, m2, g, g2, l, wx, wnear),
            Rf.factws_base(t1, M0, St.Ctx.N(c), St.Ctx.ds(c), u, rows, rku, wy, (%Equal.sym(Mg.Rows, u, w, eu) : Ar.All<S.Weak, h => St.FactW<St.Ctx.N(c), St.Ctx.ds(c), _, h>, wy>; wfar))},
          (%flip(c, hc) : {2147483648 == Bool.pick(U32, _, 2147483648, 0) : U32}; {==}), stamp_or(m2, g2, 4294967290, {==}, T.next_top(g, es)), (%flip(c, hc) : K.Yes(Bool.or(Bool.not(U32.is_eq(S.Mask.small(), S.Mask.small())), _)); {==}),
          St.Based.check{e, fr, (%Equal.sym(Nat, St.Nb(St.Base(u)), St.Nb(u), nb) : {wtop == U.U(1n+_) : U32}; (%Equal.sym(Mg.Rows, u, w, eu) : {wtop == U.U(1n+St.Nb(_)) : U32}; et)),
            (%Equal.sym(Nat, St.Nb(St.Base(u)), St.Nb(u), nb) : K.Yes(Nat.is_le(1n+_, M0)); (%Equal.sym(Mg.Rows, u, w, eu) : K.Yes(Nat.is_le(1n+St.Nb(_), M0)); tm)), b0, ob, dn, fd, fn, ln, de},
          St.WorldOk{
            Rf.heads_base(t1, u, book, (%Equal.sym(Mg.Rows, u, w, eu) : Ar.All<S.Head, h => St.HeadOk<t1, _, 1, h>, book>; hb), ob), dn, fd, fn, ln,
            Sk.defs_up(St.Ctx.N(c), St.Ctx.ds(c), St.Ctx.w0(c), St.Base(u), x1, defs, P.Pow(dn), de),
            St.Sames{sx, sy, se, ssx, ssy, sames_old(St.Ctx.N(c), St.Ctx.ds(c), St.Ctx.N(c), St.Ctx.ds(c), w, St.Base(u), m, m2, g, g2, l, sx, snear),
              Rf.factss_base(t1, M0, St.Ctx.N(c), St.Ctx.ds(c), u, rows, rku, sy, (%Equal.sym(Mg.Rows, u, w, eu) : Ar.All<S.Same, h => St.FactS<St.Ctx.N(c), St.Ctx.ds(c), _, h>, sy>; sfar)),
              facts_at(St.Ctx.ds(c), open, wera, w2, {==}, {==}, fs)},
            so}}, {==}, {==}}
    case St.Ok{_, _, _, _, _, _, _, _, _, _, _, _, _, St.Based.read{e, _, _, _, _, _, _, _, _, _}, _}:
      K.no.both(Begun<c, defs, open, St.st(St.M{rows, heads, S.Mask.small(), weak, mark, T.Next(g), 2147483648, left, St.World{book, bm, defs, same, seen, log, 0, U32.inc(turn), mark, wtop, wera, open}})>, St.Ctx.checks(c), hc, e)

def begin_if(
  stamps: Bool, -c: St.Ctx, -w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left0: U32,
  +book: Ar.Tree<S.Head>, +bm: U32, +defs: Ar.Tree<S.Def>, +same: Ar.Tree<S.Same>, +seen: Ar.Tree<U32>, +log: Ar.Tree<U32>, +logged: U32, +turn: U32, +mark: U32, +wtop: U32, +wera: U32, +open0: Bool,
  ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left0, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open0}}>,
  +hc: K.Yes(St.Ctx.checks(c)), +open: Bool, +left: U32,
  hl: K.Yes(Nat.is_le(Te.add.of2(mark, left), P.Pow(St.Ctx.d(c)))),
  so: K.No(Bool.and(St.Shut(St.Ctx.N(c)), open)), fs: FactsAt<St.Ctx.ds(c), open, wera>, +es: {U32.is_lt(g, 4294967280) == stamps : Bool}
) -> Begun<c, defs, open, C.St.begun(stamps, (St.wo(St.World{book, bm, defs, same, seen, log, 0, U32.inc(turn), mark, wtop, wera, open}), mark), Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, left)>:
  match stamps ok:
    case True{} ok:
      begin_check(c, w, rows, heads, mask, weak, n, g, new, left0, book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open0, ok, hc, open, left, hl, so, fs, es)
    case _ St.Ok{_, _, _, _, _, _, _, _, _, _, _, _, _, St.Based.read{e, _, _, _, _, _, _, _, _, _}, _}:
      K.no.both(Begun<c, defs, open, C.St.begun(stamps, (St.wo(St.World{book, bm, defs, same, seen, log, 0, U32.inc(turn), mark, wtop, wera, open}), mark), Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, left)>, St.Ctx.checks(c), hc, e)
    case False{} St.Ok{no, x0, +d, hd2, fr2, St.Rows.Held{+u, +eu, rk2}, en, ro, hs, ws, _, gb, mk, +ml, St.WorldOk{hb2, dn2, fd2, fn2, ln2, de2, sa, _}}:
      +t1 = Bo.or.r(Bool.not(U32.is_zero(left0)), True{}, {==})
      +m : St.M = St.M{rows, heads, mask, weak, n, g, new, left0, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open0}}
      +w2 : St.World = St.World{book, bm, defs, same, seen, log, 0, U32.inc(turn), mark, wtop, wera, open}
      +m2 : St.M = St.M{rows, heads, mask, weak, n, g, 2147483648, 0, w2}
      Begun{w, m2, {==},
        St.Ok{no, x0, d, hd2, fr2, St.Rows.Held{u, eu, rk2}, en,
          (%eu : K.Yes(Nat.is_le(Nat.add(St.Next(St.Ctx.checks(c), U32.to_nat(mark), _), 0n), P.Pow(d)));
           Gr.ro_based(c, w, m, ml, U32.to_nat(mark), u, U32.to_nat(left0), 0n, P.Pow(d), (%Equal.sym(Mg.Rows, u, w, eu) : K.Yes(Nat.is_le(Nat.add(St.Next(St.Ctx.checks(c), U32.to_nat(mark), _), U32.to_nat(left0)), P.Pow(d))); ro), K.le.of_zero(U32.to_nat(left0)))), hs,
          Sk.weaks_up(St.Ctx.N(c), St.Ctx.ds(c), w, w, Mg.Ext.same{{==}}, g, g, Sk.Stamp.same{{==}}, m, m2, t1, weak, ws),
          (%flip(c, hc) : {2147483648 == Bool.pick(U32, _, 2147483648, 0) : U32}; {==}), stamp_same(m, m2, 4294967290, {==}, {==}, gb), mk,
          {\{St.Based.read: w3083 => w3084 => w3085 => w3086 => w3087 => w3088 => w3089 => w3090 => w3091 => w3092 => St.Based.read{w3083, w3084, w3085, w3086, w3087, w3088, w3089, w3090, w3091, w3092}; \{St.Based.check: w3093 => w3094 => w3095 => w3096 => w3097 => w3098 => w3099 => w3100 => w3101 => w3102 => w3103 => St.Based.check{w3093, w3094, w3095, w3096, w3097, w3098, w3099, w3100, w3101, w3102, w3103}; \{}}} : @ml2: St.Based<c, w, St.M{rows, heads, mask, weak, n, g, new, left0, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open0}}> -> St.Based<c, w, St.M{rows, heads, mask, weak, n, g, 2147483648, 0, St.World{book, bm, defs, same, seen, log, 0, U32.inc(turn), mark, wtop, wera, open}}>}(ml),
          St.WorldOk{hb2, dn2, fd2, fn2, ln2, de2,
            Rf.sames_fo(St.Ctx.N(c), St.Ctx.ds(c), w, g, m2, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open0}, w2, {==}, facts_at(St.Ctx.ds(c), open, wera, w2, {==}, {==}, fs),
              Sk.sames_up(St.Ctx.N(c), St.Ctx.ds(c), w, w, Mg.Ext.same{{==}}, g, g, Sk.Stamp.same{{==}}, m, m2, t1, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open0}, sa)), so}}, {==}, {==}}

# the check of the next def begins with a good state again
def begin(
  -c: St.Ctx, -w: Mg.Rows, m: St.M, ok: St.Ok<c, w, m>, +hc: K.Yes(St.Ctx.checks(c)), +open: Bool, +left: U32,
  hl: K.Yes(Nat.is_le(Nat.add(St.Mark(m), U32.to_nat(left)), P.Pow(St.Ctx.d(c)))), so: K.No(Bool.and(St.Shut(St.Ctx.N(c)), open)),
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
    hc: K.Yes(St.Ctx.checks(c)),
    hn: K.Yes(Nat.is_le(1n+St.Nb(St.Ctx.w0(c)), P.Pow(St.Ctx.d(c)))), ba: Sl.Base<c>,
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
  Marks.no{e: K.No(Is1(b))}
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

def later_dead(-w: Mg.Rows, +m: St.M, -w2: Mg.Rows, -m2: St.M, l: St.Later<w, m, w2, m2>) -> Sk.Dead(m, m2):
  match l:
    case St.Later{_, dd, _, _, _}:
      {\{True: \{St.Kept.same: e => e; \{St.Kept.none: e => e; \{}}}; \{False: _ => {==}; \{}}} : @a2: Bool -> @k2: St.Kept<a2, U32.is_zero(St.M.left(m2))> -> K.Yes(Bool.or(Bool.not(a2), U32.is_zero(St.M.left(m2))))}(U32.is_zero(St.M.left(m)), dd)

# P held before the steps from m to m2, and Q after them
def may_and(-m: St.M, -P: Data, -Q: Data, p: St.May<m, P>, q: St.May<m, Q>) -> St.May<m, Ar.Both<P, Q>>:
  match p q:
    case St.May.dead{_} _:
      p
    case _ St.May.dead{_}:
      q
    case St.May.yes{x} St.May.yes{y}:
      St.May.yes{Ar.Both{x, y}}
def live_mark.go(-c: St.Ctx, -w: Mg.Rows, +m: St.M, -r: L.Lived, -Q: Data, -P: Data, p: St.May<m, P>, l: Ll.Lived<c, w, m, r, Q>) -> Checked<c, St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), C.Live.mark(r), Ar.Both<P, Q>>:
  match l:
    case Ll.Lived{w2, +m2, +us2, +b, e, ok, +la, fu, q}:
      %Equal.sym(L.Lived, r, L.Lived{St.st(m2), Ar.arr(U32, us2), b}, e) : Checked<c, St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), C.Live.mark(_), Ar.Both<P, Q>>
      Checked{w2, m2, us2, Bool.pick(U32, b, 49, 76), {==}, ok, fu, {\{False: _ => Marks.no{{==}}; \{True: q2 => Marks.yes{may_and(m2, P, Q, Sk.may_up(m, m2, later_dead(w, m, w2, m2, la), P, p), Che.if_get(St.May<m2, Q>, q2))}; \{}}} : @b2: Bool -> @q3: St.If<b2, St.May<m2, Q>> -> Marks<m2, Bool.pick(U32, b2, 49, 76), Ar.Both<P, Q>>}(b, q), later_defs(w, m, w2, m2, la), later_open(w, m, w2, m2, la)}

def Live(-c: St.Ctx, -i: Nat, -V: Bk.Term) -> Data:
  K.Yes(Lv.Def.is_live(St.Ctx.ds(c), i, V))

def ext_of(-w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, l: St.Later<w, m, w2, m2>) -> Mg.Ext<w, w2>:
  match l:
    case St.Later{x, _, _, _, _}:
      x

def Typing(-c: St.Ctx, -T: Bk.Term) -> Data:
  TD.TypedD<St.Ctx.ds(c), Nil{}, T, Th.Term.T1()>

def Body(-c: St.Ctx, -T: Bk.Term, -V: Bk.Term) -> Data:
  TD.TypedD<St.Ctx.ds(c), Nil{}, V, T>

def type_next(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +hc: Su.Checks(c), ba: Sl.Base<c>, +us: Ar.Tree<U32>, fu: P.Uses<us>, +self: U32,
  +t: U32, +T: Bk.Term, +v: U32, +V: Bk.Term, +i: Nat, -R: Data,
  pt: St.Is(c, w, t, T), ct: K.Yes(St.Closed(T)), +pv: St.Is(c, w, v, V), +cv: K.Yes(St.Closed(V)), ps: St.Placed(St.Ctx.ds(c), self, i),
  -z: S.St & Bool, q: St.Said<c, w, m, z, R>
) -> Checked<c, St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), C.Type.next(z, Ar.arr(U32, us), self, t, v), Ar.Both<Ar.Both<R, Body(c, T, V)>, Live(c, i, V)>>:
  match q:
    case St.Said{+w2, +m2, +b, e, +ok, +la, q}:
      -t4 = St.World.open(St.M.w(m2))
      -t3 = St.World.defs(St.M.w(m2))
      -t2 = Ch.Check(St.st(m2), v, t)
      -t1 = Ar.arr(U32, us)
      %Equal.sym(S.St & Bool, z, (St.st(m2), b), e) : Checked<c, St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), C.Type.next(_, t1, self, t, v), Ar.Both<Ar.Both<R, Body(c, T, V)>, Live(c, i, V)>>
      checked_later(c, w, m, w2, m2, C.Type.mark(b, St.st(m2), t1, self, t, v), Ar.Both<Ar.Both<R, Body(c, T, V)>, Live(c, i, V)>, la,
        {\{False: _ => Checked{w2, m2, us, 84, {==}, ok, fu, Marks.no{{==}}, {==}, {==}}; \{True: q6 => (%{{==} : {C.Body.next(t2, t1, self, v) == C.Type.mark(True{}, St.st(m2), t1, self, t, v) : C.Mark}} : Checked<c, t3, t4, _, Ar.Both<Ar.Both<R, Body(c, T, V)>, Live(c, i, V)>>; {\{St.Said: w22 => +m22 => +b3 => e2 => +ok2 => +la2 => q4 => (%Equal.sym(S.St & Bool, t2, (St.st(m22), b3), e2) : Checked<c, t3, t4, C.Body.next(_, t1, self, v), Ar.Both<Ar.Both<R, Body(c, T, V)>, Live(c, i, V)>>; checked_later(c, w2, m2, w22, m22, C.Body.mark(b3, St.st(m22), t1, self, v), Ar.Both<Ar.Both<R, Body(c, T, V)>, Live(c, i, V)>, la2, {\{False: _ => Checked{w22, m22, us, 86, {==}, ok2, fu, Marks.no{{==}}, {==}, {==}}; \{True: q2 => (%{{==} : {C.Live.mark(L.Live.of(St.st(m22), t1, self, v)) == C.Body.mark(True{}, St.st(m22), t1, self, v) : C.Mark}} : Checked<c, St.World.defs(St.M.w(m22)), St.World.open(St.M.w(m22)), _, Ar.Both<Ar.Both<R, Body(c, T, V)>, Live(c, i, V)>>; live_mark.go(c, w22, m22, L.Live.of(St.st(m22), t1, self, v), K.Yes(Lv.Def.is_live(St.Ctx.ds(c), i, V)), Ar.Both<R, Body(c, T, V)>, may_and(m22, R, Body(c, T, V), Sk.may_up(m2, m22, later_dead(w2, m2, w22, m22, la2), R, Che.if_get(St.May<m2, R>, q6)), Che.if_get(St.May<m22, Body(c, T, V)>, q2)), Ll.live(c, w22, m22, ok2, hc, us, fu, self, v, V, i, Mg.Is.up(St.Ctx.N(c), w2, w22, ext_of(w2, m2, w22, m22, la2), v, V, Mg.Is.up(St.Ctx.N(c), w, w2, ext_of(w, m, w2, m2, la), v, V, pv)), cv, ps))); \{}}} : @b2: Bool -> @q3: St.If<b2, St.May<m22, Body(c, T, V)>> -> Checked<c, St.World.defs(St.M.w(m22)), St.World.open(St.M.w(m22)), C.Body.mark(b2, St.st(m22), t1, self, v), Ar.Both<Ar.Both<R, Body(c, T, V)>, Live(c, i, V)>>}(b3, q4))); \{}} : @q5: St.Said<c, w2, m2, t2, Body(c, T, V)> -> Checked<c, t3, t4, C.Body.next(t2, t1, self, v), Ar.Both<Ar.Both<R, Body(c, T, V)>, Live(c, i, V)>>}(Cl.check(c, w2, m2, ok, hc, ba, v, t, V, T, Mg.Is.up(St.Ctx.N(c), w, w2, ext_of(w, m, w2, m2, la), v, V, pv), Mg.Is.up(St.Ctx.N(c), w, w2, ext_of(w, m, w2, m2, la), t, T, pt), cv, ct))); \{}}} : @b4: Bool -> @q7: St.If<b4, St.May<m2, R>> -> Checked<c, t3, t4, C.Type.mark(b4, St.st(m2), t1, self, t, v), Ar.Both<Ar.Both<R, Body(c, T, V)>, Live(c, i, V)>>}(b, q))

# the state m had steps left
def Alive(-m: St.M) -> Data:
  K.No(U32.is_zero(St.M.left(m)))

def alive_go(a: Bool, -m: St.M, -m2: St.M, -Q: Data, ea: {U32.is_zero(St.M.left(m)) == a : Bool}, l: K.Yes(Bool.or(Bool.not(a), U32.is_zero(St.M.left(m2)))), q: St.May<m2, Q>) -> St.May<m2, Ar.Both<Q, Alive(m)>>:
  match a q:
    case _ St.May.dead{_}:
      q
    case True{} St.May.yes{_}:
      St.May.dead{l}
    case False{} St.May.yes{p}:
      St.May.yes{Ar.Both{p, ea}}

# the def that has the place self in the book is good
type Told<-c: St.Ctx, -self: U32> is Data:
  Told{i: Nat, ps: St.Placed(St.Ctx.ds(c), self, i), g: Good<St.Ctx.ds(c), i>}

def checked_map(-c: St.Ctx, -D: Ar.Tree<S.Def>, -O: Bool, -r: C.Mark, -P: Data, -Q: Data, f: P -> Q, q: Checked<c, D, O, r, P>) -> Checked<c, D, O, r, Q>:
  match q:
    case Checked{w, m, us, b, e, ok, fu, q, ed, eo}:
      Checked{w, m, us, b, e, ok, fu, {\{Marks.no: w3106 => Marks.no{w3106}; \{Marks.yes: \{St.May.dead: w3107 => Marks.yes{St.May.dead{w3107}}; \{St.May.yes: p => Marks.yes{St.May.yes{f(p)}}; \{}}}; \{}}} : @q2: Marks<m, b, P> -> Marks<m, b, Q>}(q), ed, eo}

def no_place(+self: U32, z: Bool, e: {U32.is_zero(self) == z : Bool}) -> K.No(Te.and.of5(self)):
  match z:
    case True{}:
      %Equal.sym(Bool, U32.is_zero(self), z, e) : K.No(Bool.and(U32.is_eq(0, self), Bool.not(_)))
      K.and.f(U32.is_eq(0, self))
    case False{}:
      By.bool.of(U32.is_eq(0, self), b => K.No(Te.and.of5(self)), +e2 => K.ff(K.No(Te.and.of5(self)), Equal.sym(Bool, True{}, False{}, (%Equal.sym(U32, 0, self, Q.eq.of(0, self, e2)) : K.No(U32.is_zero(_)); e))), e2 => (%Equal.sym(Bool, U32.is_eq(0, self), False{}, e2) : K.No(Bool.and(_, Bool.not(U32.is_zero(self)))); {==}))

def Def.i(x: S.Def) -> U32:
  match x:
    case S.Def{i, _, _, _}:
      i

def and.of2(y: S.Def, +self: U32) -> Bool:
  Bool.and(U32.is_eq(Def.i(y), self), Bool.not(U32.is_zero(self)))


def Def.t(x: S.Def) -> U32:
  match x:
    case S.Def{_, t, _, _}:
      t

def Def.b(x: S.Def) -> U32:
  match x:
    case S.Def{_, _, b, _}:
      b

def place_here(-c: St.Ctx, +i: U32, +self: U32, -j: Nat, h: K.Yes(Te.and.of4(i, self)), p: St.Placed(St.Ctx.ds(c), i, j)) -> St.Placed(St.Ctx.ds(c), self, j):
  %Q.eq.of(i, self, K.and.l(U32.is_eq(i, self), Bool.not(U32.is_zero(self)), h)) : St.Placed(St.Ctx.ds(c), _, j)
  p

def Def.open(x: S.Def) -> Bool:
  match x:
    case S.Def{_, _, _, f}:
      U32.is_eq(U32.and(f, 1), 1)

def open.At(m: St.M, k: U32) -> Bool:
  Def.open(P.At(S.Def, St.World.defs(St.M.w(m)), k))


# the name of the def x is not cut, or x has not the place self
type Meant<-N: Mg.Names, -k: U32, -x: S.Def, -self: U32> is Data:
  Meant.open{cu: K.No(Mg.Names.cut(N, k)), so: K.No(Bool.and(St.Shut(N), Def.open(x)))}
  Meant.other{e: K.No(Bool.and(U32.is_eq(Def.i(x), self), Bool.not(U32.is_zero(self))))}

# the def x of the table, whose place is self
def def_checked(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +us: Ar.Tree<U32>, +fu: P.Uses<us>, +self: U32,
  -k: U32, +x: S.Def, o: St.DefOk<St.Ctx.N(c), St.Ctx.ds(c), St.Ctx.w0(c), k, x>, me: Meant<St.Ctx.N(c), k, x, self>
) -> Checked<c, St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), C.Def.mark(and.of2(x, self), St.st(m), Ar.arr(U32, us), self, Def.t(x), Def.b(x)), Ar.Both<Told<c, self>, Alive(m)>>:
  match o me:
    case St.DefOk.none{e} _:
      %Equal.sym(S.Def, x, S.Def{0, 0, 0, 0}, e) : Checked<c, St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), C.Def.mark(Bool.and(U32.is_eq(Def.i(_), self), Bool.not(U32.is_zero(self))), St.st(m), Ar.arr(U32, us), self, Def.t(_), Def.b(_)), Ar.Both<Told<c, self>, Alive(m)>>
      %Equal.sym(Bool, Te.and.of5(self), False{}, no_place(self, U32.is_zero(self), {==})) : Checked<c, St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), C.Def.mark(_, St.st(m), Ar.arr(U32, us), self, 0, 0), Ar.Both<Told<c, self>, Alive(m)>>
      Checked{w, m, us, 78, {==}, ok, fu, Marks.no{{==}}, {==}, {==}}
    case St.DefOk.out{kc, _, _} Meant.open{cu, _}:
      St.cut_open(Checked<c, St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), C.Def.mark(and.of2(x, self), St.st(m), Ar.arr(U32, us), self, Def.t(x), Def.b(x)), Ar.Both<Told<c, self>, Alive(m)>>, Mg.Names.cut(St.Ctx.N(c), k), kc, cu)
    case St.DefOk.shut{sh, +i, +t, +b, f, e, _, T, _, _, _, _, _, _, _, _, _, _, op} Meant.open{_, so}:
      K.ft(Checked<c, St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), C.Def.mark(and.of2(x, self), St.st(m), Ar.arr(U32, us), self, Def.t(x), Def.b(x)), Ar.Both<Told<c, self>, Alive(m)>>, (%op : K.No(_); %sh : K.No(Bool.and(_, U32.is_eq(U32.and(f, 1), 1))); %e : K.No(Bool.and(St.Shut(St.Ctx.N(c)), Def.open(_))); so))
    case St.DefOk.shut{_, _, _, _, _, _, _, T, _, _, _, _, _, _, _, _, _, _, _} Meant.other{e}:
      %Equal.sym(Bool, and.of2(x, self), False{}, e) : Checked<c, St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), C.Def.mark(_, St.st(m), Ar.arr(U32, us), self, Def.t(x), Def.b(x)), Ar.Both<Told<c, self>, Alive(m)>>
      Checked{w, m, us, 78, {==}, ok, fu, Marks.no{{==}}, {==}, {==}}
    case St.DefOk.out{_, _, _} Meant.other{e}:
      %Equal.sym(Bool, and.of2(x, self), False{}, e) : Checked<c, St.World.defs(St.M.w(m)), St.World.open(St.M.w(m)), C.Def.mark(_, St.st(m), Ar.arr(U32, us), self, Def.t(x), Def.b(x)), Ar.Both<Told<c, self>, Alive(m)>>
      Checked{w, m, us, 78, {==}, ok, fu, Marks.no{{==}}, {==}, {==}}
    case St.DefOk.some{+i, +t, +b, f, e, +j, +T, +v, +op, _, _, +pl, +gi, _, +gj, +pt, pb, +ct, +cv, _, _, _, _} _:
      -t5 = Ar.arr(U32, us)
      -t6 = C.Def.mark(True{}, St.st(m), t5, self, t, b)
      -t4 = Ch.Check(St.st(m), t, S.T1())
      -t3 = St.World.open(St.M.w(m))
      -t2 = St.World.defs(St.M.w(m))
      %Equal.sym(S.Def, x, S.Def{i, t, b, f}, e) : Checked<c, t2, t3, C.Def.mark(Bool.and(U32.is_eq(Def.i(_), self), Bool.not(U32.is_zero(self))), St.st(m), t5, self, Def.t(_), Def.b(_)), Ar.Both<Told<c, self>, Alive(m)>>
      +y = Te.and.of4(i, self)
      By.bool(y, y2 => @ey: {Te.and.of4(i, self) == y2 : Bool} -> Checked<c, t2, t3, C.Def.mark(y2, St.st(m), t5, self, t, b), Ar.Both<Told<c, self>, Alive(m)>>, ey => (+ps = place_here(c, i, self, j, ey, pl); checked_map(c, t2, t3, t6, Ar.Both<Ar.Both<Ar.Both<Typing(c, T), Alive(m)>, Body(c, T, v)>, Live(c, j, v)>, Ar.Both<Told<c, self>, Alive(m)>, h => {\{Ar.Both: \{Ar.Both: \{Ar.Both: pT => al => pv => lv => Ar.Both{Told{j, ps, Good{Mg.Names.get(St.Ctx.N(c), k), T, v, op, gi, gj, pT, pv, Ac.loose_closed(v, 0n, (%Equal.sym(Nat, Mg.Term.loose(v), 0n, K.eq.nat(Mg.Term.loose(v), 0n, K.and.l(Nat.is_eq(Mg.Term.loose(v), 0n), Mg.Term.below(v, 0n), cv))) : K.Yes(Nat.is_le(_, 0n)); {==})), lv}}, al}; \{}}; \{}}; \{}} : @h2: Ar.Both<Ar.Both<Ar.Both<Typing(c, T), Alive(m)>, Body(c, T, v)>, Live(c, j, v)> -> Ar.Both<Told<c, self>, Alive(m)>}(h), By.bool(True{}, fresh => @ps2: (K.Yes(fresh) -> St.Placed(St.Ctx.ds(c), self, j)) -> Checked<c, t2, t3, C.Def.mark(fresh, St.st(m), t5, self, t, b), Ar.Both<Ar.Both<Ar.Both<Typing(c, T), Alive(m)>, Body(c, T, v)>, Live(c, j, v)>>, ps2 => (+x2 = {\{St.Ok: _ => x0 => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => x0; \{}} : @ok3: St.Ok<c, w, m> -> Mg.Ext<St.Ctx.w0(c), w>}(ok); %{{==} : {C.Type.next(t4, t5, self, t, b) == t6 : C.Mark}} : Checked<c, t2, t3, _, Ar.Both<Ar.Both<Ar.Both<Typing(c, T), Alive(m)>, Body(c, T, v)>, Live(c, j, v)>>; type_next(c, w, m, hc, ba, us, fu, self, t, T, b, v, j, Ar.Both<Typing(c, T), Alive(m)>, Mg.Is.up(St.Ctx.N(c), St.Ctx.w0(c), w, x2, t, T, pt), ct, Mg.Is.up(St.Ctx.N(c), St.Ctx.w0(c), w, x2, b, v, pb), cv, ps2({==}), t4, {\{St.Said: w2 => +m2 => b2 => e2 => ok2 => +la => q4 => St.Said{w2, m2, b2, e2, ok2, la, {\{St.If.no: w3105 => St.If.no{w3105}; \{St.If.yes: q2 => St.If.yes{alive_go(U32.is_zero(St.M.left(m)), m, m2, Typing(c, T), {==}, later_dead(w, m, w2, m2, la), q2)}; \{}}} : @q3: St.If<b2, St.May<m2, Typing(c, T)>> -> St.If<b2, St.May<m2, Ar.Both<Typing(c, T), Alive(m)>>>}(q4)}; \{}} : @q5: St.Said<c, w, m, t4, Typing(c, T)> -> St.Said<c, w, m, t4, Ar.Both<Typing(c, T), Alive(m)>>}(Cl.check(c, w, m, ok, hc, ba, t, S.T1(), T, Th.Term.T1(), Mg.Is.up(St.Ctx.N(c), St.Ctx.w0(c), w, x2, t, T, pt), Mg.Is.up(St.Ctx.N(c), St.Ctx.w0(c), w, x2, S.T1(), Th.Term.T1(), {\{Sl.Base: _ => t1 => _ => _ => _ => t1; \{}} : @b3: Sl.Base<c> -> St.Is(c, St.Ctx.w0(c), S.T1(), Th.Term.T1())}(ba)), ct, {==})))), ps2 => Checked{w, m, us, 78, {==}, ok, fu, Marks.no{{==}}, {==}, {==}})(_ => ps))), ey => Checked{w, m, us, 78, {==}, ok, fu, Marks.no{{==}}, {==}, {==}})({==})

def check_eq(-s: S.St, x: S.Def, -us: Array<U32>, -self: U32, -steps: U32) ->
  {C.Def.mark(and.of2(x, self), C.St.begin(s, Def.open(x), steps), us, self, Def.t(x), Def.b(x)) == C.Def.check(C.Found{s, x}, us, self, steps) : C.Mark}:
  match x:
    case S.Def{_, _, _, _}:
      {==}

def of_eq(m: St.M, +k: U32) -> {C.Def.of(St.st(m), k) == C.Found{St.st(m), P.At(S.Def, St.World.defs(St.M.w(m)), k)} : C.Found}:
  match m:
    case St.M{+rows, +heads, +mask, +weak, +n, +g, +new, +left, St.World{+book, +bm, +defs, +same, +seen, +log, +logged, +turn, +mark, +wtop, +wera, +open}}:
      %Equal.sym(Array<S.Def> & S.Def, Array.get(S.Def, Ar.arr(S.Def, defs), k), (Ar.arr(S.Def, defs), P.At(S.Def, defs, k)), P.get_is(S.Def, defs, k)) :
        {C.Def.got(S.World.def.at(_, Ar.arr(S.Head, book), bm, Ar.arr(S.Same, same), Ar.arr(U32, seen), Ar.arr(U32, log), logged, turn, mark, wtop, wera, open), Ar.arr(S.Row, rows), left, Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, new)
          == C.Found{St.st(m), P.At(S.Def, defs, k)} : C.Found}
      {==}
# A check that said 1
# -------------------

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
    case St.M{_, _, _, _, _, _, _, _, _}:
      {==}

# the answer 1 is that of the check: what it says holds
def marked(-c: St.Ctx, -r: C.Mark, -Q: Data, -m2: St.M, +n2: St.M, en: {n2 == m2 : St.M}, -us2: Ar.Tree<U32>, -b: U32, +e: {r == C.Mark{St.st(m2), Ar.arr(U32, us2), b} : C.Mark}, +al: Alive(m2), +h1: K.Yes(Is1(b)), -D: Ar.Tree<S.Def>, -O: Bool, q: Checked<c, D, O, r, Q>) -> Q:
  match q:
    case Checked{_, +m, us, +b1, +e1, _, _, Marks.no{no}, _, _}:
      +eb : {b1 == b : U32} = Equal.trans(U32, b1, Mark.b(r), b, Equal.sym(U32, Mark.b(r), b1, (%e1 : {Mark.b(r) == Mark.b(_) : U32}; {==})), (%e : {Mark.b(r) == Mark.b(_) : U32}; {==}))
      K.no.both(Q, Is1(b), h1, (%eb : K.No(Is1(_)); no))
    case Checked{_, +m, us, +b1, +e1, _, _, Marks.yes{St.May.dead{de}}, _, _}:
      +e3 : {St.M.left(m) == St.M.left(m2) : U32} =
        %left_is(m, Ar.arr(U32, us), b1) : {_ == St.M.left(m2) : U32}
        %e1 : {Mark.left(_) == St.M.left(m2) : U32}
        Equal.trans(U32, Mark.left(r), Mark.left(C.Mark{St.st(m2), Ar.arr(U32, us2), b}), St.M.left(m2), (%e : {Mark.left(r) == Mark.left(_) : U32}; {==}),
              (%en : {Mark.left(C.Mark{St.st(_), Ar.arr(U32, us2), b}) == St.M.left(_) : U32}; left_is(n2, Ar.arr(U32, us2), b)))
      K.no.both(Q, U32.is_zero(St.M.left(m2)), (%e3 : K.Yes(U32.is_zero(_)); de), al)
    case Checked{_, _, _, _, _, _, _, Marks.yes{St.May.yes{p}}, _, _}:
      p
