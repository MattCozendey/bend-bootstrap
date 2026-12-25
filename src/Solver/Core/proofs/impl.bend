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
import ./store_keep.bend as Sk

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

def weak_old(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -w2: Mg.Rows, -m: St.M, -m2: St.M, +g: U32, +g2: U32, l: {St.Lt(g, g2) == True{} : Bool}, -x: S.Weak, p: St.WeakOk<N, ds, w, g, m, x>) -> St.WeakOk<N, ds, w2, g2, m2, x>:
  match p:
    case St.WeakOk.old{+h, t, r, e, lt}:
      St.WeakOk.old{h, t, r, e, Sk.lt_trans(h, g, g2, lt, l)}
    case St.WeakOk.now{t, r, e, _, _, _, _, _, _}:
      St.WeakOk.old{g, t, r, e, l}

def weaks_old(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -w2: Mg.Rows, -m: St.M, -m2: St.M, +g: U32, +g2: U32, +l: {St.Lt(g, g2) == True{} : Bool}, -a: Ar.Tree<S.Weak>, p: Ar.All<S.Weak, h => St.WeakOk<N, ds, w, g, m, h>, a>) -> Ar.All<S.Weak, h => St.WeakOk<N, ds, w2, g2, m2, h>, a>:
  match p:
    case Ar.All.leaf{+x, px, e}:
      Ar.All.leaf{x, weak_old(N, ds, w, w2, m, m2, g, g2, l, x, px), e}
    case Ar.All.node{+xs, +ys, l1, l2, e}:
      Ar.All.node{xs, ys, weaks_old(N, ds, w, w2, m, m2, g, g2, l, xs, l1), weaks_old(N, ds, w, w2, m, m2, g, g2, l, ys, l2), e}

def same_old(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -w2: Mg.Rows, -m: St.M, -m2: St.M, +g: U32, +g2: U32, l: {St.Lt(g, g2) == True{} : Bool}, -x: S.Same, p: St.SameOk<N, ds, w, g, m, x>) -> St.SameOk<N, ds, w2, g2, m2, x>:
  match p:
    case St.SameOk.old{+h, a, b, r, e, lt}:
      St.SameOk.old{h, a, b, r, e, Sk.lt_trans(h, g, g2, lt, l)}
    case St.SameOk.no{h, a, b, e}:
      St.SameOk.no{h, a, b, e}
    case St.SameOk.now{a, b, r, e, _, _, _, _, _}:
      St.SameOk.old{g, a, b, r, e, l}

def sames_old(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -w2: Mg.Rows, -m: St.M, -m2: St.M, +g: U32, +g2: U32, +l: {St.Lt(g, g2) == True{} : Bool}, -a: Ar.Tree<S.Same>, p: Ar.All<S.Same, h => St.SameOk<N, ds, w, g, m, h>, a>) -> Ar.All<S.Same, h => St.SameOk<N, ds, w2, g2, m2, h>, a>:
  match p:
    case Ar.All.leaf{+x, px, e}:
      Ar.All.leaf{x, same_old(N, ds, w, w2, m, m2, g, g2, l, x, px), e}
    case Ar.All.node{+xs, +ys, l1, l2, e}:
      Ar.All.node{xs, ys, sames_old(N, ds, w, w2, m, m2, g, g2, l, xs, l1), sames_old(N, ds, w, w2, m, m2, g, g2, l, ys, l2), e}

# The beginning of a check
# ------------------------

type Begun<-c: St.Ctx, -r: S.St> is Data:
  Begun{w: Mg.Rows, m: St.M, e: {r == St.st(m) : S.St}, ok: St.Ok<c, w, m>}

def tt_ff(-G: Type, -b: Bool, h: {b == True{} : Bool}, g: {b == False{} : Bool}) -> G:
  K.ff(G, Equal.trans(Bool, False{}, b, True{}, Equal.sym(Bool, b, False{}, g), h))

def room_less(+n: Nat, +l: Nat, +p: Nat, h: {Nat.is_le(Nat.add(1n+n, l), p) == True{} : Bool}) -> {Nat.is_le(Nat.add(1n+n, 0n), p) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : {Nat.is_le(1n+_, p) == True{} : Bool}
  K.le.trans(1n+n, Nat.add(1n+n, l), p, K.le.add(1n+n, l), h)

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

def begin_if(
  stamps: Bool, +c: St.Ctx, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left0: U32,
  +book: Ar.Tree<S.Head>, +bm: U32, +defs: Ar.Tree<S.Def>, +same: Ar.Tree<S.Same>, +seen: Ar.Tree<U32>, +log: Ar.Tree<U32>, +logged: U32, +turn: U32, +mark: U32, +open0: Bool,
  ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left0, St.World{book, bm, defs, same, seen, log, logged, turn, mark, open0}}>,
  +hc: {St.Ctx.checks(c) == True{} : Bool}, hd: {Nat.is_le(St.Ctx.d(c), 24n) == True{} : Bool}, +open: Bool, +left: U32,
  hl: {Nat.is_le(Nat.add(1n+List.length(&2, Mg.Ent, St.Ctx.w0(c)), U32.to_nat(left)), P.Pow(St.Ctx.d(c))) == True{} : Bool},
  +es: {U32.is_lt(g, 4294967280) == stamps : Bool}
) -> Begun<c, C.St.begun(stamps, (St.wo(St.World{book, bm, defs, same, seen, log, 0, U32.inc(turn), mark, open}), mark), Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, left)>:
  match stamps ok:
    case True{} St.Ok{no, x0, _, _, _, _, _, _, hs, ws, _, _, _, St.Based.check{+e, +fr, +em, +rk, +hb, +dn, +fd, +fn, +ln, +de}, St.WorldOk{_, _, _, _, _, _, sa}}:
      +g2 = T.Next(g)
      +l = T.next_more(g, es)
      +m : St.M = St.M{rows, heads, mask, weak, n, g, new, left0, St.World{book, bm, defs, same, seen, log, logged, turn, mark, open0}}
      +w2 : St.World = St.World{book, bm, defs, same, seen, log, 0, U32.inc(turn), mark, open}
      +m2 : St.M = St.M{rows, heads, S.Mask.small(), weak, mark, g2, 2147483648, left, w2}
      Begun{St.Ctx.w0(c), m2, {==},
        St.Ok{no, Mg.Ext.same{{==}}, St.Ctx.d(c), hd, fr, (%flip(c, hc) : St.Rows.Ok(_, St.Ctx.w0(c), St.Ctx.w0(c), rows); rk), em, hl,
          heads_old(St.Ctx.checks(c), w, St.Ctx.w0(c), g, g2, l, heads, hs),
          weaks_old(St.Ctx.N(c), St.Ctx.ds(c), w, St.Ctx.w0(c), m, m2, g, g2, l, weak, ws),
          (%flip(c, hc) : {2147483648 == Bool.pick(U32, _, 2147483648, 0) : U32}; {==}), stamp_or(m2, g2, 4294967290, {==}, T.next_top(g, es)), hc,
          St.Based.check{e, fr, em, rk, hb, dn, fd, fn, ln, de},
          St.WorldOk{(%flip(c, hc) : Ar.All<S.Head, h => St.HeadOk<_, St.Ctx.w0(c), 1, h>, book>; hb), dn, fd, fn, ln, de, sames_old(St.Ctx.N(c), St.Ctx.ds(c), w, St.Ctx.w0(c), m, m2, g, g2, l, same, sa)}}}
    case _ St.Ok{_, _, _, _, _, _, _, _, _, _, _, _, _, St.Based.read{e, _, _, _, _, _}, _}:
      tt_ff(Begun<c, C.St.begun(stamps, (St.wo(St.World{book, bm, defs, same, seen, log, 0, U32.inc(turn), mark, open}), mark), Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, left)>, St.Ctx.checks(c), hc, e)
    case False{} St.Ok{no, x0, +d, hd2, fr2, rk2, en, ro, hs, ws, _, gb, mk, St.Based.check{e, fr, em, rk, hb, dn, fd, fn, ln, de}, St.WorldOk{hb2, dn2, fd2, fn2, ln2, de2, sa}}:
      +m : St.M = St.M{rows, heads, mask, weak, n, g, new, left0, St.World{book, bm, defs, same, seen, log, logged, turn, mark, open0}}
      +w2 : St.World = St.World{book, bm, defs, same, seen, log, 0, U32.inc(turn), mark, open}
      +m2 : St.M = St.M{rows, heads, mask, weak, n, g, 2147483648, 0, w2}
      Begun{w, m2, {==},
        St.Ok{no, x0, d, hd2, fr2, rk2, en, room_less(List.length(&2, Mg.Ent, w), U32.to_nat(left0), P.Pow(d), ro), hs,
          Sk.weaks_up(St.Ctx.N(c), St.Ctx.ds(c), w, w, Mg.Ext.same{{==}}, g, g, Sk.Stamp.same{{==}}, m, m2, or_t(Bool.not(U32.is_zero(left0)), True{}, {==}), weak, ws),
          (%flip(c, hc) : {2147483648 == Bool.pick(U32, _, 2147483648, 0) : U32}; {==}), stamp_same(m, m2, 4294967290, {==}, {==}, gb), mk,
          St.Based.check{e, fr, em, rk, hb, dn, fd, fn, ln, de},
          St.WorldOk{hb2, dn2, fd2, fn2, ln2, de2,
            Sk.sames_up(St.Ctx.N(c), St.Ctx.ds(c), w, w, Mg.Ext.same{{==}}, g, g, Sk.Stamp.same{{==}}, m, m2, or_t(Bool.not(U32.is_zero(left0)), True{}, {==}), same, sa)}}}

# the check of the next def begins with a good state again
def begin(
  +c: St.Ctx, +w: Mg.Rows, m: St.M, ok: St.Ok<c, w, m>, +hc: {St.Ctx.checks(c) == True{} : Bool}, hd: {Nat.is_le(St.Ctx.d(c), 24n) == True{} : Bool}, +open: Bool, +left: U32,
  hl: {Nat.is_le(Nat.add(1n+List.length(&2, Mg.Ent, St.Ctx.w0(c)), U32.to_nat(left)), P.Pow(St.Ctx.d(c))) == True{} : Bool}
) -> Begun<c, C.St.begin(St.st(m), open, left)>:
  match m:
    case St.M{+rows, +heads, +mask, +weak, +n, +g, +new, +left0, St.World{+book, +bm, +defs, +same, +seen, +log, +logged, +turn, +mark, +open0}}:
      begin_if(U32.is_lt(g, 4294967280), c, w, rows, heads, mask, weak, n, g, new, left0, book, bm, defs, same, seen, log, logged, turn, mark, open0, ok, hc, hd, open, left, hl, {==})
