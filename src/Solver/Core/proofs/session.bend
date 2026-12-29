import Base
import ../../../Shared/leaf.bend as Lf
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
import ../store.bend as S
import ../impl.bend as C
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./top_nums.bend as T
import ./top_places.bend as Tp
import ./store_keep.bend as Sk
import ./store_grow.bend as Gr
import ./rows_base.bend as Rs
import ./rows_facts.bend as Rf
import ./sealed.bend as Se
import ./impl.bend as I
import ./part_cut.bend as Pc
import ./seal_names.bend as Sn
import ./seal_unnames.bend as Sh
import ./seal_facts.bend as Sf
import ./sealed_twice.bend as Sw
import ./part_lost.bend as Pl
import ./part_within.bend as Pw
import ../../../Theory/proofs/part_fill.bend as Pf

# The checks of a session
# =======================
#
# A def that is not opaque is checked in the book with heads (seal_told.bend, Shut), where the facts of all defs
# hold; an opaque one in the book, where no check keeps a fact. The check of the next def begins in the one or the
# other, whichever the store was in.

# What a table means in one book, it means in the other
# -----------------------------------------------------

# the books are the book and the book with heads, one way or the other
type Link<-N: Mg.Names, -ds: List<&2, Bk.Def>, -N2: Mg.Names, -ds2: List<&2, Bk.Def>> is Data:
  Link.shut{no: St.NamesOk<N>, en: {N2 == Sn.Shuts(N) : Mg.Names}, ed: {ds2 == Se.Sealed(ds) : List<&2, Bk.Def>}}
  Link.back{no: St.NamesOk<N2>, en: {N == Sn.Shuts(N2) : Mg.Names}, ed: {ds == Se.Sealed(ds2) : List<&2, Bk.Def>}}

def Link.no(-N: Mg.Names, -ds: List<&2, Bk.Def>, -N2: Mg.Names, -ds2: List<&2, Bk.Def>, l: Link<N, ds, N2, ds2>) -> St.NamesOk<N2>:
  match l:
    case Link.shut{no, en, _}:
      %Equal.sym(Mg.Names, N2, Sn.Shuts(N), en) : St.NamesOk<_>
      Sn.names_shut(N, no)
    case Link.back{no, _, _}:
      no

def Link.ic(-N: Mg.Names, -ds: List<&2, Bk.Def>, -N2: Mg.Names, -ds2: List<&2, Bk.Def>, +l: Link<N, ds, N2, ds2>, -w: Mg.Rows, +t: U32, -T: Bk.Term, p: Mg.Is<N, w, t, T>) -> Mg.Is<N2, w, t, T>:
  match l:
    case Link.shut{+no, en, _}:
      %Equal.sym(Mg.Names, N2, Sn.Shuts(N), en) : Mg.Is<_, w, t, T>
      Sn.is_shut(N, no, w, t, T, p)
    case Link.back{+no, en, _}:
      Sh.is_unshut(N2, no, w, t, T, (%en : Mg.Is<_, w, t, T>; p))

def Link.fw(-N: Mg.Names, +ds: List<&2, Bk.Def>, -N2: Mg.Names, +ds2: List<&2, Bk.Def>, +l: Link<N, ds, N2, ds2>, -w: Mg.Rows, -x: S.Weak, p: St.FactW<N, ds, w, x>) -> St.FactW<N2, ds2, w, x>:
  match l:
    case Link.shut{+no, en, ed}:
      %Equal.sym(Mg.Names, N2, Sn.Shuts(N), en) : St.FactW<_, ds2, w, x>
      %Equal.sym(List<&2, Bk.Def>, ds2, Se.Sealed(ds), ed) : St.FactW<Sn.Shuts(N), _, w, x>
      Sf.factw_shut(N, no, ds, w, x, p)
    case Link.back{+no, en, ed}:
      Sf.factw_back(N2, no, ds2, w, x, (%ed : St.FactW<Sn.Shuts(N2), _, w, x>; %en : St.FactW<_, ds, w, x>; p))

def Link.fs(-N: Mg.Names, +ds: List<&2, Bk.Def>, -N2: Mg.Names, +ds2: List<&2, Bk.Def>, +l: Link<N, ds, N2, ds2>, -w: Mg.Rows, -x: S.Same, p: St.FactS<N, ds, w, x>) -> St.FactS<N2, ds2, w, x>:
  match l:
    case Link.shut{+no, en, ed}:
      %Equal.sym(Mg.Names, N2, Sn.Shuts(N), en) : St.FactS<_, ds2, w, x>
      %Equal.sym(List<&2, Bk.Def>, ds2, Se.Sealed(ds), ed) : St.FactS<Sn.Shuts(N), _, w, x>
      Sf.facts_shut(N, no, ds, w, x, p)
    case Link.back{+no, en, ed}:
      Sf.facts_back(N2, no, ds2, w, x, (%ed : St.FactS<Sn.Shuts(N2), _, w, x>; %en : St.FactS<_, ds, w, x>; p))

# the table of the defs, as the book N2, ds2 has it
type DefsAt<-N2: Mg.Names, -ds2: List<&2, Bk.Def>, -w0: Mg.Rows, -defs: Lf.Leaf<S.Def>> is Data:
  DefsAt{
    dn: Nat, fd: P.Full(S.Def, dn, defs), fn: {Nat.is_le(dn, 24n) == True{} : Bool},
    ln: {Nat.is_le(List.length(&2, Mg.Name, N2), P.Pow(dn)) == True{} : Bool}, de: St.DefsOk(N2, ds2, w0, defs, P.Pow(dn))}

def link_w(-N: Mg.Names, +ds: List<&2, Bk.Def>, -N2: Mg.Names, +ds2: List<&2, Bk.Def>, +l: Link<N, ds, N2, ds2>, -w: Mg.Rows, -a: Lf.Leaf<S.Weak>,
  p: Ar.All<S.Weak, h => St.FactW<N, ds, w, h>, a>) -> Ar.All<S.Weak, h => St.FactW<N2, ds2, w, h>, a>:
  match p:
    case Ar.All.leaf{+x, px, e}:
      Ar.All.leaf{x, Link.fw(N, ds, N2, ds2, l, w, x, px), e}
    case Ar.All.node{+xs, +ys, l1, l2, e}:
      Ar.All.node{xs, ys, link_w(N, ds, N2, ds2, l, w, xs, l1), link_w(N, ds, N2, ds2, l, w, ys, l2), e}

def link_s(-N: Mg.Names, +ds: List<&2, Bk.Def>, -N2: Mg.Names, +ds2: List<&2, Bk.Def>, +l: Link<N, ds, N2, ds2>, -w: Mg.Rows, -a: Lf.Leaf<S.Same>,
  p: Ar.All<S.Same, h => St.FactS<N, ds, w, h>, a>) -> Ar.All<S.Same, h => St.FactS<N2, ds2, w, h>, a>:
  match p:
    case Ar.All.leaf{+x, px, e}:
      Ar.All.leaf{x, Link.fs(N, ds, N2, ds2, l, w, x, px), e}
    case Ar.All.node{+xs, +ys, l1, l2, e}:
      Ar.All.node{xs, ys, link_s(N, ds, N2, ds2, l, w, xs, l1), link_s(N, ds, N2, ds2, l, w, ys, l2), e}

# the books may also be a book and its part (part_lost.bend), one after the other
type Far<-N: Mg.Names, -ds: List<&2, Bk.Def>, -N2: Mg.Names, -ds2: List<&2, Bk.Def>> is Data:
  Far.link{l: Link<N, ds, N2, ds2>, a: List<&2, Bk.Def>, b: List<&2, Bk.Def>, ea: {a == ds : List<&2, Bk.Def>}, eb: {b == ds2 : List<&2, Bk.Def>}}
  Far.cut{no: St.NamesOk<N>, uc: St.Uncut(N), ks: Pc.Ks(), a: List<&2, Bk.Def>, ea: {a == ds : List<&2, Bk.Def>}, hw: Pw.Closed(a, ks), en: {N2 == Pc.Cuts(N, ks) : Mg.Names}, ed: {ds2 == Pf.filled(a, ks) : List<&2, Bk.Def>}}
  Far.then{N1: Mg.Names, ds1: List<&2, Bk.Def>, a: Far<N, ds, N1, ds1>, b: Far<N1, ds1, N2, ds2>}

def Far.no(-N: Mg.Names, -ds: List<&2, Bk.Def>, -N2: Mg.Names, -ds2: List<&2, Bk.Def>, f: Far<N, ds, N2, ds2>) -> St.NamesOk<N2>:
  match f:
    case Far.link{l, _, _, _, _}:
      Link.no(N, ds, N2, ds2, l)
    case Far.cut{no, _, +ks, _, _, _, en, _}:
      %Equal.sym(Mg.Names, N2, Pc.Cuts(N, ks), en) : St.NamesOk<_>
      Pc.names_cut(N, no, ks)
    case Far.then{N1, ds1, _, b}:
      Far.no(N1, ds1, N2, ds2, b)

def Far.fw(-N: Mg.Names, -ds: List<&2, Bk.Def>, -N2: Mg.Names, -ds2: List<&2, Bk.Def>, +f: Far<N, ds, N2, ds2>, -kk: Bool, +M: Nat, +w: Mg.Rows, +rows: Lf.Leaf<S.Row>, +rk: St.Rows.Ok(kk, M, w, w, rows), -x: S.Weak, p: St.FactW<N, ds, w, x>) -> St.FactW<N2, ds2, w, x>:
  match f:
    case Far.link{+l, +a, +b, ea, eb}:
      %eb : St.FactW<N2, _, w, x>
      Link.fw(N, a, N2, b, (%Equal.sym(List<&2, Bk.Def>, a, ds, ea) : Link<N, _, N2, b>; %Equal.sym(List<&2, Bk.Def>, b, ds2, eb) : Link<N, ds, N2, _>; l), w, x, (%Equal.sym(List<&2, Bk.Def>, a, ds, ea) : St.FactW<N, _, w, x>; p))
    case Far.cut{+no, +uc, +ks, +a, ea, +hw, en, ed}:
      %Equal.sym(Mg.Names, N2, Pc.Cuts(N, ks), en) : St.FactW<_, ds2, w, x>
      %Equal.sym(List<&2, Bk.Def>, ds2, Pf.filled(a, ks), ed) : St.FactW<Pc.Cuts(N, ks), _, w, x>
      Pl.factw_cut(N, no, uc, a, ks, hw, kk, M, w, rows, rk, x, (%Equal.sym(List<&2, Bk.Def>, a, ds, ea) : St.FactW<N, _, w, x>; p))
    case Far.then{N1, ds1, +a, +b}:
      Far.fw(N1, ds1, N2, ds2, b, kk, M, w, rows, rk, x, Far.fw(N, ds, N1, ds1, a, kk, M, w, rows, rk, x, p))

def Far.fs(-N: Mg.Names, -ds: List<&2, Bk.Def>, -N2: Mg.Names, -ds2: List<&2, Bk.Def>, +f: Far<N, ds, N2, ds2>, -kk: Bool, +M: Nat, +w: Mg.Rows, +rows: Lf.Leaf<S.Row>, +rk: St.Rows.Ok(kk, M, w, w, rows), -x: S.Same, p: St.FactS<N, ds, w, x>) -> St.FactS<N2, ds2, w, x>:
  match f:
    case Far.link{+l, +a, +b, ea, eb}:
      %eb : St.FactS<N2, _, w, x>
      Link.fs(N, a, N2, b, (%Equal.sym(List<&2, Bk.Def>, a, ds, ea) : Link<N, _, N2, b>; %Equal.sym(List<&2, Bk.Def>, b, ds2, eb) : Link<N, ds, N2, _>; l), w, x, (%Equal.sym(List<&2, Bk.Def>, a, ds, ea) : St.FactS<N, _, w, x>; p))
    case Far.cut{+no, +uc, +ks, +a, ea, +hw, en, ed}:
      %Equal.sym(Mg.Names, N2, Pc.Cuts(N, ks), en) : St.FactS<_, ds2, w, x>
      %Equal.sym(List<&2, Bk.Def>, ds2, Pf.filled(a, ks), ed) : St.FactS<Pc.Cuts(N, ks), _, w, x>
      Pl.facts_cut(N, no, uc, a, ks, hw, kk, M, w, rows, rk, x, (%Equal.sym(List<&2, Bk.Def>, a, ds, ea) : St.FactS<N, _, w, x>; p))
    case Far.then{N1, ds1, +a, +b}:
      Far.fs(N1, ds1, N2, ds2, b, kk, M, w, rows, rk, x, Far.fs(N, ds, N1, ds1, a, kk, M, w, rows, rk, x, p))

def far_w(-N: Mg.Names, -ds: List<&2, Bk.Def>, -N2: Mg.Names, -ds2: List<&2, Bk.Def>, +f: Far<N, ds, N2, ds2>, -kk: Bool, +M: Nat, +w: Mg.Rows, +rows: Lf.Leaf<S.Row>, +rk: St.Rows.Ok(kk, M, w, w, rows), -a: Lf.Leaf<S.Weak>,
  p: Ar.All<S.Weak, h => St.FactW<N, ds, w, h>, a>) -> Ar.All<S.Weak, h => St.FactW<N2, ds2, w, h>, a>:
  match p:
    case Ar.All.leaf{+x, px, e}:
      Ar.All.leaf{x, Far.fw(N, ds, N2, ds2, f, kk, M, w, rows, rk, x, px), e}
    case Ar.All.node{+xs, +ys, l1, l2, e}:
      Ar.All.node{xs, ys, far_w(N, ds, N2, ds2, f, kk, M, w, rows, rk, xs, l1), far_w(N, ds, N2, ds2, f, kk, M, w, rows, rk, ys, l2), e}

def far_s(-N: Mg.Names, -ds: List<&2, Bk.Def>, -N2: Mg.Names, -ds2: List<&2, Bk.Def>, +f: Far<N, ds, N2, ds2>, -kk: Bool, +M: Nat, +w: Mg.Rows, +rows: Lf.Leaf<S.Row>, +rk: St.Rows.Ok(kk, M, w, w, rows), -a: Lf.Leaf<S.Same>,
  p: Ar.All<S.Same, h => St.FactS<N, ds, w, h>, a>) -> Ar.All<S.Same, h => St.FactS<N2, ds2, w, h>, a>:
  match p:
    case Ar.All.leaf{+x, px, e}:
      Ar.All.leaf{x, Far.fs(N, ds, N2, ds2, f, kk, M, w, rows, rk, x, px), e}
    case Ar.All.node{+xs, +ys, l1, l2, e}:
      Ar.All.node{xs, ys, far_s(N, ds, N2, ds2, f, kk, M, w, rows, rk, xs, l1), far_s(N, ds, N2, ds2, f, kk, M, w, rows, rk, ys, l2), e}

# With no step left, what a check found says nothing
def weak_dead(-N: Mg.Names, -ds: List<&2, Bk.Def>, -N2: Mg.Names, -ds2: List<&2, Bk.Def>, +l: Link<N, ds, N2, ds2>, -w: Mg.Rows, -g: U32, -m: St.M, -m2: St.M,
  dz: {U32.is_zero(St.M.left(m2)) == True{} : Bool}, -x: S.Weak, p: St.WeakOk<N, ds, w, g, m, x>) -> St.WeakOk<N2, ds2, w, g, m2, x>:
  match p:
    case St.WeakOk.old{h, t, r, e, lt}:
      St.WeakOk.old{h, t, r, e, lt}
    case St.WeakOk.now{+t, +r, e, T, R, pt, pr, _, tr}:
      St.WeakOk.now{t, r, e, T, R, Link.ic(N, ds, N2, ds2, l, w, t, T, pt), Link.ic(N, ds, N2, ds2, l, w, r, R, pr), St.May.dead{dz}, tr}

def weaks_dead(-N: Mg.Names, -ds: List<&2, Bk.Def>, -N2: Mg.Names, -ds2: List<&2, Bk.Def>, +l: Link<N, ds, N2, ds2>, -w: Mg.Rows, -g: U32, -m: St.M, -m2: St.M,
  +dz: {U32.is_zero(St.M.left(m2)) == True{} : Bool}, -a: Lf.Leaf<S.Weak>, p: Ar.All<S.Weak, h => St.WeakOk<N, ds, w, g, m, h>, a>) -> Ar.All<S.Weak, h => St.WeakOk<N2, ds2, w, g, m2, h>, a>:
  match p:
    case Ar.All.leaf{+x, px, e}:
      Ar.All.leaf{x, weak_dead(N, ds, N2, ds2, l, w, g, m, m2, dz, x, px), e}
    case Ar.All.node{+xs, +ys, l1, l2, e}:
      Ar.All.node{xs, ys, weaks_dead(N, ds, N2, ds2, l, w, g, m, m2, dz, xs, l1), weaks_dead(N, ds, N2, ds2, l, w, g, m, m2, dz, ys, l2), e}

def same_dead(-N: Mg.Names, -ds: List<&2, Bk.Def>, -N2: Mg.Names, -ds2: List<&2, Bk.Def>, +l: Link<N, ds, N2, ds2>, -w: Mg.Rows, -g: U32, -m: St.M, -m2: St.M,
  dz: {U32.is_zero(St.M.left(m2)) == True{} : Bool}, -x: S.Same, p: St.SameOk<N, ds, w, g, m, x>) -> St.SameOk<N2, ds2, w, g, m2, x>:
  match p:
    case St.SameOk.old{h, a, b, r, e, lt}:
      St.SameOk.old{h, a, b, r, e, lt}
    case St.SameOk.no{h, a, b, e}:
      St.SameOk.no{h, a, b, e}
    case St.SameOk.now{+a, +b, r, e, A, B, pa, pb, _}:
      St.SameOk.now{a, b, r, e, A, B, Link.ic(N, ds, N2, ds2, l, w, a, A, pa), Link.ic(N, ds, N2, ds2, l, w, b, B, pb), St.May.dead{dz}}

def sames_dead(-N: Mg.Names, -ds: List<&2, Bk.Def>, -N2: Mg.Names, -ds2: List<&2, Bk.Def>, +l: Link<N, ds, N2, ds2>, -w: Mg.Rows, -g: U32, -m: St.M, -m2: St.M,
  +dz: {U32.is_zero(St.M.left(m2)) == True{} : Bool}, -a: Lf.Leaf<S.Same>, p: Ar.All<S.Same, h => St.SameOk<N, ds, w, g, m, h>, a>) -> Ar.All<S.Same, h => St.SameOk<N2, ds2, w, g, m2, h>, a>:
  match p:
    case Ar.All.leaf{+x, px, e}:
      Ar.All.leaf{x, same_dead(N, ds, N2, ds2, l, w, g, m, m2, dz, x, px), e}
    case Ar.All.node{+xs, +ys, l1, l2, e}:
      Ar.All.node{xs, ys, sames_dead(N, ds, N2, ds2, l, w, g, m, m2, dz, xs, l1), sames_dead(N, ds, N2, ds2, l, w, g, m, m2, dz, ys, l2), e}

# The check of the next def, in the other book
# --------------------------------------------

# with a new stamp: what this check found is old, and the facts of all defs are the same facts in the other book
def across_check(
  -k: Bool, +N: Mg.Names, +ds: List<&2, Bk.Def>, -N2: Mg.Names, +ds2: List<&2, Bk.Def>, -w0: Mg.Rows, -d0: Nat, -w: Mg.Rows,
  +rows: Lf.Leaf<S.Row>, +heads: Lf.Leaf<S.Head>, +mask: U32, +weak: Lf.Leaf<S.Weak>, +n: U32, +g: U32, +new: U32, +left0: U32,
  +book: Lf.Leaf<S.Head>, +bm: U32, +defs: Lf.Leaf<S.Def>, +same: Lf.Leaf<S.Same>, +seen: Lf.Leaf<U32>, +log: Lf.Leaf<U32>, +logged: U32, +turn: U32, +mark: U32, +wtop: U32, +wera: U32, +open0: Bool,
  ok: St.Ok<St.Ctx{k, N, ds, w0, d0}, w, St.M{rows, heads, mask, weak, n, g, new, left0, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open0}}>,
  +hc: {k == True{} : Bool}, +l: Far<N, ds, N2, ds2>, +da: DefsAt<N2, ds2, w0, defs>, +open: Bool, +left: U32,
  hl: {Nat.is_le(Nat.add(U32.to_nat(mark), U32.to_nat(left)), P.Pow(d0)) == True{} : Bool},
  so: {Bool.and(St.Shut(N2), open) == False{} : Bool}, fs: I.FactsAt<ds2, open, wera>, +es: {U32.is_lt(g, 4294967280) == True{} : Bool}
) -> I.Begun<St.Ctx{True{}, N2, ds2, w0, d0}, defs, open, St.st(St.M{rows, heads, S.Mask.small(), weak, mark, T.Next(g), 2147483648, left, St.World{book, bm, defs, same, seen, log, 0, U32.inc(turn), mark, wtop, wera, open}})>:
  match ok da:
    case St.Ok{_, +x0, +d, St.Room{+le, +de2}, fr2, St.Rows.Held{+u, +eu, +rk}, en, ro, hs, St.Weaks{+wx, +wy, we, wsx, wsy, wnear, wfar}, nw, gb, mk, St.Based.check{e, +fr, +et, +tm, +b0, +ob, _, _, _, _, _}, St.WorldOk{+hb, _, _, _, _, _, St.Sames{+sx, +sy, se, ssx, ssy, snear, sfar, _}, _}} DefsAt{+dn, +fd, +fn, +ln, +de}:
      +g2 = T.Next(g)
      +lt = T.next_more(g, es)
      +M0 = U32.to_nat(mark)
      +m : St.M = St.M{rows, heads, mask, weak, n, g, new, left0, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open0}}
      +w2 : St.World = St.World{book, bm, defs, same, seen, log, 0, U32.inc(turn), mark, wtop, wera, open}
      +m2 : St.M = St.M{rows, heads, S.Mask.small(), weak, mark, g2, 2147483648, left, w2}
      +rku : St.Rows.Ok(k, M0, u, u, rows) = rk
      +rkt : St.Rows.Ok(True{}, M0, u, u, rows) = (%hc : St.Rows.Ok(_, M0, u, u, rows); rku)
      +x1 : Mg.Ext<w0, St.Base(u)> = (%b0 : Mg.Ext<_, St.Base(u)>; Rf.ext_base(w0, u, (%Equal.sym(Mg.Rows, u, w, eu) : Mg.Ext<w0, _>; x0)))
      +nc : {St.Nc(St.Base(u)) == 0n : Nat} = Rs.nc_base(u)
      +nb : {St.Nb(St.Base(u)) == St.Nb(u) : Nat} = Rs.nb_base(u)
      I.Begun{St.Base(u), m2, {==},
        St.Ok{Far.no(N, ds, N2, ds2, l), x1, d, St.Room{le, de2}, fr2,
          St.Rows.Held{St.Base(u), {==}, Rs.rows_base(True{}, M0, u, u, rows, rkt)},
          (%Equal.sym(Nat, St.Nc(St.Base(u)), 0n, nc) : {mark == U.U(Nat.add(_, M0)) : U32}; Equal.sym(U32, U.U(M0), mark, Gr.back(mark))),
          (%Equal.sym(Nat, St.Nc(St.Base(u)), 0n, nc) : {Nat.is_le(Nat.add(Nat.add(_, M0), U32.to_nat(left)), P.Pow(d)) == True{} : Bool};
           %Equal.sym(Nat, d, d0, de2) : {Nat.is_le(Nat.add(M0, U32.to_nat(left)), P.Pow(_)) == True{} : Bool}; hl),
          (%hc : Ar.All<S.Head, h => St.HeadOk<_, St.Base(u), g2, h>, heads>; I.heads_old(k, w, St.Base(u), g, g2, lt, heads, hs)),
          St.Weaks{wx, wy, we, wsx, wsy, I.weaks_old(N, ds, N2, ds2, w, St.Base(u), m, m2, g, g2, lt, wx, wnear),
            far_w(N, ds, N2, ds2, l, k, M0, St.Base(u), rows, Rs.rows_base(k, M0, u, u, rows, rku), wy, Rf.factws_base(k, M0, N, ds, u, rows, rku, wy, (%Equal.sym(Mg.Rows, u, w, eu) : Ar.All<S.Weak, h => St.FactW<N, ds, _, h>, wy>; wfar)))},
          {==}, I.stamp_or(m2, g2, 4294967290, {==}, T.next_top(g, es)), {==},
          St.Based.check{{==}, fr, (%Equal.sym(Nat, St.Nb(St.Base(u)), St.Nb(u), nb) : {wtop == U.U(1n+_) : U32}; (%Equal.sym(Mg.Rows, u, w, eu) : {wtop == U.U(1n+St.Nb(_)) : U32}; et)),
            (%Equal.sym(Nat, St.Nb(St.Base(u)), St.Nb(u), nb) : {Nat.is_le(1n+_, M0) == True{} : Bool}; (%Equal.sym(Mg.Rows, u, w, eu) : {Nat.is_le(1n+St.Nb(_), M0) == True{} : Bool}; tm)), b0, ob, dn, fd, fn, ln, de},
          St.WorldOk{
            Rf.heads_base(True{}, u, book, (%hc : Ar.All<S.Head, h => St.HeadOk<_, u, 1, h>, book>; %Equal.sym(Mg.Rows, u, w, eu) : Ar.All<S.Head, h => St.HeadOk<k, _, 1, h>, book>; hb), ob), dn, fd, fn, ln,
            Sk.defs_up(N2, ds2, w0, St.Base(u), x1, defs, P.Pow(dn), de),
            St.Sames{sx, sy, se, ssx, ssy, I.sames_old(N, ds, N2, ds2, w, St.Base(u), m, m2, g, g2, lt, sx, snear),
              far_s(N, ds, N2, ds2, l, k, M0, St.Base(u), rows, Rs.rows_base(k, M0, u, u, rows, rku), sy, Rf.factss_base(k, M0, N, ds, u, rows, rku, sy, (%Equal.sym(Mg.Rows, u, w, eu) : Ar.All<S.Same, h => St.FactS<N, ds, _, h>, sy>; sfar))),
              I.facts_at(ds2, open, wera, w2, {==}, {==}, fs)},
            so}},
        {==}, {==}}
    case St.Ok{_, _, _, _, _, _, _, _, _, _, _, _, _, St.Based.read{e, _, _, _, _, _, _, _, _, _}, _} _:
      I.tt_ff(I.Begun<St.Ctx{True{}, N2, ds2, w0, d0}, defs, open, St.st(St.M{rows, heads, S.Mask.small(), weak, mark, T.Next(g), 2147483648, left, St.World{book, bm, defs, same, seen, log, 0, U32.inc(turn), mark, wtop, wera, open}})>, k, hc, e)

# with no stamp left there is no step, so that what the check found says nothing
def across_dead(
  -k: Bool, +N: Mg.Names, +ds: List<&2, Bk.Def>, -N2: Mg.Names, +ds2: List<&2, Bk.Def>, -w0: Mg.Rows, -d0: Nat, -w: Mg.Rows,
  +rows: Lf.Leaf<S.Row>, +heads: Lf.Leaf<S.Head>, +mask: U32, +weak: Lf.Leaf<S.Weak>, +n: U32, +g: U32, +new: U32, +left0: U32,
  +book: Lf.Leaf<S.Head>, +bm: U32, +defs: Lf.Leaf<S.Def>, +same: Lf.Leaf<S.Same>, +seen: Lf.Leaf<U32>, +log: Lf.Leaf<U32>, +logged: U32, +turn: U32, +mark: U32, +wtop: U32, +wera: U32, +open0: Bool,
  ok: St.Ok<St.Ctx{k, N, ds, w0, d0}, w, St.M{rows, heads, mask, weak, n, g, new, left0, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open0}}>,
  +hc: {k == True{} : Bool}, +l: Link<N, ds, N2, ds2>, +da: DefsAt<N2, ds2, w0, defs>, +open: Bool,
  so: {Bool.and(St.Shut(N2), open) == False{} : Bool}, fs: I.FactsAt<ds2, open, wera>
) -> I.Begun<St.Ctx{True{}, N2, ds2, w0, d0}, defs, open, St.st(St.M{rows, heads, mask, weak, n, g, 2147483648, 0, St.World{book, bm, defs, same, seen, log, 0, U32.inc(turn), mark, wtop, wera, open}})>:
  match ok da:
    case St.Ok{_, +x0, +d, St.Room{+le, +de2}, fr2, St.Rows.Held{+u, +eu, rk}, en, ro, hs, St.Weaks{+wx, +wy, we, wsx, wsy, wnear, wfar}, _, gb, mk, St.Based.check{e, +fr, +et, +tm, +b0, +ob, dn0, fd0, fn0, ln0, de0}, St.WorldOk{+hb, _, _, _, _, _, St.Sames{+sx, +sy, se, ssx, ssy, snear, sfar, _}, _}} DefsAt{+dn, +fd, +fn, +ln, +de}:
      +m : St.M = St.M{rows, heads, mask, weak, n, g, new, left0, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open0}}
      +w2 : St.World = St.World{book, bm, defs, same, seen, log, 0, U32.inc(turn), mark, wtop, wera, open}
      +m2 : St.M = St.M{rows, heads, mask, weak, n, g, 2147483648, 0, w2}
      +M0 = U32.to_nat(mark)
      +ml : St.Based<St.Ctx{k, N, ds, w0, d0}, w, m> = St.Based.check{e, fr, et, tm, b0, ob, dn0, fd0, fn0, ln0, de0}
      I.Begun{w, m2, {==},
        St.Ok{Link.no(N, ds, N2, ds2, l), x0, d, St.Room{le, de2}, fr2, (%hc : St.Rows.Held<_, M0, w, rows>; St.Rows.Held{u, eu, rk}), (%hc : {n == U.U(St.Next(_, M0, w)) : U32}; en),
          (%hc : {Nat.is_le(Nat.add(St.Next(_, M0, w), 0n), P.Pow(d)) == True{} : Bool};
           %eu : {Nat.is_le(Nat.add(St.Next(k, M0, _), 0n), P.Pow(d)) == True{} : Bool};
           Gr.ro_based(St.Ctx{k, N, ds, w0, d0}, w, m, ml, M0, u, U32.to_nat(left0), 0n, P.Pow(d), (%Equal.sym(Mg.Rows, u, w, eu) : {Nat.is_le(Nat.add(St.Next(k, M0, _), U32.to_nat(left0)), P.Pow(d)) == True{} : Bool}; ro), K.le.of_zero(U32.to_nat(left0)))),
          (%hc : Ar.All<S.Head, h => St.HeadOk<_, w, g, h>, heads>; hs),
          St.Weaks{wx, wy, we, wsx, wsy, weaks_dead(N, ds, N2, ds2, l, w, g, m, m2, {==}, wx, wnear), link_w(N, ds, N2, ds2, l, w, wy, wfar)},
          {==}, I.stamp_same(m, m2, 4294967290, {==}, {==}, gb), (%hc : {Bool.or(Bool.not(U32.is_eq(mask, S.Mask.small())), _) == True{} : Bool}; mk),
          St.Based.check{{==}, fr, et, tm, b0, ob, dn, fd, fn, ln, de},
          St.WorldOk{(%hc : Ar.All<S.Head, h => St.HeadOk<_, w, 1, h>, book>; hb), dn, fd, fn, ln, Sk.defs_up(N2, ds2, w0, w, x0, defs, P.Pow(dn), de),
            St.Sames{sx, sy, se, ssx, ssy, sames_dead(N, ds, N2, ds2, l, w, g, m, m2, {==}, sx, snear), link_s(N, ds, N2, ds2, l, w, sy, sfar), I.facts_at(ds2, open, wera, w2, {==}, {==}, fs)},
            so}},
        {==}, {==}}
    case St.Ok{_, _, _, _, _, _, _, _, _, _, _, _, _, St.Based.read{e, _, _, _, _, _, _, _, _, _}, _} _:
      I.tt_ff(I.Begun<St.Ctx{True{}, N2, ds2, w0, d0}, defs, open, St.st(St.M{rows, heads, mask, weak, n, g, 2147483648, 0, St.World{book, bm, defs, same, seen, log, 0, U32.inc(turn), mark, wtop, wera, open}})>, k, hc, e)

def across_if(
  stamps: Bool, -k: Bool, +N: Mg.Names, +ds: List<&2, Bk.Def>, -N2: Mg.Names, +ds2: List<&2, Bk.Def>, -w0: Mg.Rows, -d0: Nat, -w: Mg.Rows,
  +rows: Lf.Leaf<S.Row>, +heads: Lf.Leaf<S.Head>, +mask: U32, +weak: Lf.Leaf<S.Weak>, +n: U32, +g: U32, +new: U32, +left0: U32,
  +book: Lf.Leaf<S.Head>, +bm: U32, +defs: Lf.Leaf<S.Def>, +same: Lf.Leaf<S.Same>, +seen: Lf.Leaf<U32>, +log: Lf.Leaf<U32>, +logged: U32, +turn: U32, +mark: U32, +wtop: U32, +wera: U32, +open0: Bool,
  ok: St.Ok<St.Ctx{k, N, ds, w0, d0}, w, St.M{rows, heads, mask, weak, n, g, new, left0, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open0}}>,
  +hc: {k == True{} : Bool}, +l: Link<N, ds, N2, ds2>, +da: DefsAt<N2, ds2, w0, defs>, +open: Bool, +left: U32,
  hl: {Nat.is_le(Nat.add(U32.to_nat(mark), U32.to_nat(left)), P.Pow(d0)) == True{} : Bool},
  so: {Bool.and(St.Shut(N2), open) == False{} : Bool}, fs: I.FactsAt<ds2, open, wera>, +es: {U32.is_lt(g, 4294967280) == stamps : Bool}
) -> I.Begun<St.Ctx{True{}, N2, ds2, w0, d0}, defs, open, C.St.begun(stamps, (St.wo(St.World{book, bm, defs, same, seen, log, 0, U32.inc(turn), mark, wtop, wera, open}), mark), Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, left)>:
  match stamps:
    case True{}:
      across_check(k, N, ds, N2, ds2, w0, d0, w, rows, heads, mask, weak, n, g, new, left0, book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open0, ok, hc, Far.link{l, ds, ds2, {==}, {==}}, da, open, left, hl, so, fs, es)
    case False{}:
      across_dead(k, N, ds, N2, ds2, w0, d0, w, rows, heads, mask, weak, n, g, new, left0, book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open0, ok, hc, l, da, open, so, fs)

# the check of the next def begins in the other book
def across(
  -k: Bool, +N: Mg.Names, +ds: List<&2, Bk.Def>, -N2: Mg.Names, +ds2: List<&2, Bk.Def>, -w0: Mg.Rows, -d0: Nat, -w: Mg.Rows, m: St.M,
  ok: St.Ok<St.Ctx{k, N, ds, w0, d0}, w, m>, +hc: {k == True{} : Bool}, +l: Link<N, ds, N2, ds2>, da: DefsAt<N2, ds2, w0, St.World.defs(St.M.w(m))>, +open: Bool, +left: U32,
  hl: {Nat.is_le(Nat.add(St.Mark(m), U32.to_nat(left)), P.Pow(d0)) == True{} : Bool},
  so: {Bool.and(St.Shut(N2), open) == False{} : Bool}, fs: I.FactsAt<ds2, open, St.World.era(St.M.w(m))>
) -> I.Begun<St.Ctx{True{}, N2, ds2, w0, d0}, St.World.defs(St.M.w(m)), open, C.St.begin(St.st(m), open, left)>:
  match m:
    case St.M{+rows, +heads, +mask, +weak, +n, +g, +new, +left0, St.World{+book, +bm, +defs, +same, +seen, +log, +logged, +turn, +mark, +wtop, +wera, +open0}}:
      across_if(U32.is_lt(g, 4294967280), k, N, ds, N2, ds2, w0, d0, w, rows, heads, mask, weak, n, g, new, left0, book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open0, ok, hc, l, da, open, left, hl, so, fs, {==})
