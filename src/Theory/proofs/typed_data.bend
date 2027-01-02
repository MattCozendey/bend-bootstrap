import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../impl.bend as Th
import ./subst.bend as Sb
import ./meta_fits.bend as MF
import ./meta_conv.bend as MC
import ./meta_par.bend as MP
import ../../Shared/proofs/kit.bend as K
import ./meta_diamond.bend as Met
import ./par.bend as Par
import ./pars.bend as Par2

# Typing as Data
# ==============
#
# A hypothesis is used once in Bend, and a proof about typing uses one derivation many times: the
# type of a substituted term, once for each place of its variable. Th.Typed can not be copied,
# since Th.Fits.typ holds a function. TypedD is the same theory with a first-order rule in that
# place (AboveD, the ways in which one quantity is above another), so it is Data. The proof of a
# solver builds TypedD and calls TypedD.th once, at the end: TypedD.th gives Th.Typed. There is no
# map back, and none is needed.
#
# typed_shift.bend moves a derivation under more binders, typed_subst.bend puts terms in and
# changes the types of a context, typed_open.bend has the forms that the rules of a solver use.
# The rules and the cases are made by a script from the rules of ../impl.bend.

# Conversion and fitting
# ----------------------

# a and b reduce to one term (Th.Conv)
type ConvD<-ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term> is Data:
  ConvD{c: Bk.Term, pa: MF.Run<ds, a, c>, pb: MF.Run<ds, b, c>}

# with any terms put in, g converts with the label of Q2 where h does (MF.Above)
type AboveD<-ds: List<&2, Bk.Def>, -g: Bk.Term, -h: Bk.Term> is Data:
  AboveD.conv{c: ConvD<ds, g, h>}
  AboveD.q2{eg: {g == Th.Term.quan(Bk.Quan.Q2{}) : Bk.Term}}
  AboveD.low{q: Bk.Quan, lo: K.No(Th.Quan.is_eq(q, Bk.Quan.Q2{})), eh: {h == Th.Term.quan(q) : Bk.Term}}
  AboveD.min{a: Bk.Term, b: Bk.Term, pa: AboveD<ds, a, h>, pb: AboveD<ds, b, h>, eg: {g == Bk.Term.Min{a, b} : Bk.Term}}
  AboveD.min_a{a: Bk.Term, b: Bk.Term, pa: AboveD<ds, g, a>, eh: {h == Bk.Term.Min{a, b} : Bk.Term}}
  AboveD.min_b{a: Bk.Term, b: Bk.Term, pb: AboveD<ds, g, b>, eh: {h == Bk.Term.Min{a, b} : Bk.Term}}
  AboveD.pre{g2: Bk.Term, h2: Bk.Term, rg: MF.Run<ds, g, g2>, rh: MF.Run<ds, h, h2>, p: AboveD<ds, g2, h2>}

# U fits T (Th.Fits)
type FitsD<-ds: List<&2, Bk.Def>, -U: Bk.Term, -T: Bk.Term> is Data:
  FitsD.conv{c: ConvD<ds, U, T>}
  FitsD.typ{g: Bk.Term, h: Bk.Term, f: AboveD<ds, g, h>, eU: {U == Bk.Term.Typ{g} : Bk.Term}, eT: {T == Bk.Term.Typ{h} : Bk.Term}}
  FitsD.enu{ks: List<&2, List<&2, Word(8n)>>, js: List<&2, List<&2, Word(8n)>>, es: K.Yes(Th.Names.within(ks, js)), eU: {U == Bk.Term.Enu{ks} : Bk.Term}, eT: {T == Bk.Term.Enu{js} : Bk.Term}}
  FitsD.all{q: Bk.Quan, A: Bk.Term, B: Bk.Term, C: Bk.Term, D: Bk.Term, pA: FitsD<ds, C, A>, pB: FitsD<ds, B, D>, eU: {U == Bk.Term.All{q, A, B} : Bk.Term}, eT: {T == Bk.Term.All{q, C, D} : Bk.Term}}
  FitsD.trans{M: Bk.Term, p1: FitsD<ds, U, M>, p2: FitsD<ds, M, T>}

def ConvD.th(-ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, c: ConvD<ds, a, b>) -> Th.Conv<ds, a, b>:
  match c:
    case ConvD{m, pa, pb}:
      Th.Conv{m, MF.Run.pars(ds, a, m, pa), MF.Run.pars(ds, b, m, pb)}

def ConvD.of(-ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, c: Th.Conv<ds, a, b>) -> ConvD<ds, a, b>:
  match c:
    case Th.Conv{m, pa, pb}:
      ConvD{m, MF.Run.of(ds, a, m, pa), MF.Run.of(ds, b, m, pb)}

def ConvD.refl(-ds: List<&2, Bk.Def>, t: Bk.Term) -> ConvD<ds, t, t>:
  ConvD{t, MF.Run.refl{{==}}, MF.Run.refl{{==}}}

def ConvD.sym(-ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, c: ConvD<ds, a, b>) -> ConvD<ds, b, a>:
  match c:
    case ConvD{m, pa, pb}:
      ConvD{m, pb, pa}

def AboveD.th(+ds: List<&2, Bk.Def>, -g: Bk.Term, -h: Bk.Term, p: AboveD<ds, g, h>, +g1: Bk.Term, +h1: Bk.Term, +e1: {g == g1 : Bk.Term}, +e2: {h == h1 : Bk.Term}) -> MF.Above(ds, g1, h1):
  match p:
    case AboveD.conv{c}:
      e0 => c2 => (+e = e0; Met.conv_trans(ds, Ev.Term.subst(g1, e, 0n), Ev.Term.subst(h1, e, 0n), Th.Term.quan(Bk.Quan.Q2{}), MC.conv_subst(ds, g1, h1, (%e1 : Th.Conv<ds, _, h1>; %e2 : Th.Conv<ds, g, _>; ConvD.th(ds, g, h, c)), e, 0n), c2))
    case AboveD.q2{eg}:
      %e1 : MF.Above(ds, _, h1)
      %Equal.sym(Bk.Term, g, Th.Term.quan(Bk.Quan.Q2{}), eg) : MF.Above(ds, _, h1)
      e => c => Th.Conv{Th.Term.quan(Bk.Quan.Q2{}), Th.Pars.refl{{==}}, Th.Pars.refl{{==}}}
    case AboveD.low{+q, lo, eh}:
      -t1 = Th.Term.quan(Bk.Quan.Q2{})
      %e2 : MF.Above(ds, g1, _)
      %Equal.sym(Bk.Term, h, Th.Term.quan(q), eh) : MF.Above(ds, g1, _)
      e => c => Empty.absurd(Th.Conv<ds, Ev.Term.subst(g1, e, 0n), t1>, {\{Bk.Quan.Q0: lo2 => c2 => (%MF.pars_lab(ds, Th.Term.quan(Bk.Quan.Q0{}), t1, MF.conv_lab(ds, Th.Term.quan(Bk.Quan.Q0{}), Ev.Quan.name(Bk.Quan.Q2{}), c2), Ev.Quan.name(Bk.Quan.Q0{}), {==}) : K.is_t(Th.Term.is_quan(_, Bk.Quan.Q2{})); Unit{}); \{Bk.Quan.Q1: lo2 => c2 => (%MF.pars_lab(ds, Th.Term.quan(Bk.Quan.Q1{}), t1, MF.conv_lab(ds, Th.Term.quan(Bk.Quan.Q1{}), Ev.Quan.name(Bk.Quan.Q2{}), c2), Ev.Quan.name(Bk.Quan.Q1{}), {==}) : K.is_t(Th.Term.is_quan(_, Bk.Quan.Q2{})); Unit{}); \{Bk.Quan.Q2: lo2 => c2 => K.ft(Empty, lo2); \{}}}} : @q2: Bk.Quan -> @lo2: K.No(Th.Quan.is_eq(q2, Bk.Quan.Q2{})) -> @c2: Th.Conv<ds, Th.Term.quan(q2), t1> -> Empty}(q, lo, c))
    case AboveD.min{+a, +b, pa, pb, eg}:
      %e1 : MF.Above(ds, _, h1)
      %Equal.sym(Bk.Term, g, Bk.Term.Min{a, b}, eg) : MF.Above(ds, _, h1)
      MF.above_min(ds, a, b, h1, AboveD.th(ds, a, h, pa, a, h1, {==}, e2), AboveD.th(ds, b, h, pb, b, h1, {==}, e2))
    case AboveD.min_a{+a, +b, pa, eh}:
      %e2 : MF.Above(ds, g1, _)
      %Equal.sym(Bk.Term, h, Bk.Term.Min{a, b}, eh) : MF.Above(ds, g1, _)
      MF.above_min_a(ds, g1, a, b, AboveD.th(ds, g, a, pa, g1, a, e1, {==}))
    case AboveD.min_b{+a, +b, pb, eh}:
      %e2 : MF.Above(ds, g1, _)
      %Equal.sym(Bk.Term, h, Bk.Term.Min{a, b}, eh) : MF.Above(ds, g1, _)
      MF.above_min_b(ds, g1, a, b, AboveD.th(ds, g, b, pb, g1, b, e1, {==}))
    case AboveD.pre{+g2, +h2, rg, rh, q}:
      MF.above_pre(ds, g1, g2, h1, h2, (%e1 : Th.Pars<ds, _, g2>; MF.Run.pars(ds, g, g2, rg)), (%e2 : Th.Pars<ds, _, h2>; MF.Run.pars(ds, h, h2, rh)), AboveD.th(ds, g2, h2, q, g2, h2, {==}, {==}))

def FitsD.th(+ds: List<&2, Bk.Def>, -U: Bk.Term, -T: Bk.Term, p: FitsD<ds, U, T>) -> Th.Fits<ds, U, T>:
  match p:
    case FitsD.conv{c}:
      Th.Fits.conv{ConvD.th(ds, U, T, c)}
    case FitsD.typ{+g, +h, f, eU, eT}:
      Th.Fits.typ{g, h, AboveD.th(ds, g, h, f, g, h, {==}, {==}), eU, eT}
    case FitsD.enu{ks, js, es, eU, eT}:
      Th.Fits.enu{ks, js, es, eU, eT}
    case FitsD.all{q, +A, +B, +C, +D, pA, pB, eU, eT}:
      Th.Fits.all{q, A, B, C, D, FitsD.th(ds, C, A, pA), FitsD.th(ds, B, D, pB), eU, eT}
    case FitsD.trans{+M, p1, p2}:
      Th.Fits.trans{M, FitsD.th(ds, U, M, p1), FitsD.th(ds, M, T, p2)}

# Under more binders, and with terms put in (Lean: fits_sub)
# ----------------------------------------------------------

def Run.shift(+ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, r: MF.Run<ds, t, u>, +d: Nat, +c: Nat) -> MF.Run<ds, Ev.Term.shift(t, d, c), Ev.Term.shift(u, d, c)>:
  MF.Run.of(ds, Ev.Term.shift(t, d, c), Ev.Term.shift(u, d, c), MP.pars_shift(ds, t, u, MF.Run.pars(ds, t, u, r), d, c))

def Run.subst(+ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, r: MF.Run<ds, t, u>, +e: List<&2, Bk.Term>, +d: Nat) -> MF.Run<ds, Ev.Term.subst(t, e, d), Ev.Term.subst(u, e, d)>:
  MF.Run.of(ds, Ev.Term.subst(t, e, d), Ev.Term.subst(u, e, d), MP.pars_subst(ds, t, u, MF.Run.pars(ds, t, u, r), e, d))

def ConvD.shift(+ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, c0: ConvD<ds, a, b>, +d: Nat, +c: Nat) -> ConvD<ds, Ev.Term.shift(a, d, c), Ev.Term.shift(b, d, c)>:
  match c0:
    case ConvD{+m, pa, pb}:
      ConvD{Ev.Term.shift(m, d, c), Run.shift(ds, a, m, pa, d, c), Run.shift(ds, b, m, pb, d, c)}

def AboveD.shift(+ds: List<&2, Bk.Def>, -g: Bk.Term, -h: Bk.Term, p: AboveD<ds, g, h>, +d: Nat, +c: Nat) -> AboveD<ds, Ev.Term.shift(g, d, c), Ev.Term.shift(h, d, c)>:
  match p:
    case AboveD.conv{c1}:
      AboveD.conv{ConvD.shift(ds, g, h, c1, d, c)}
    case AboveD.q2{eg}:
      AboveD.q2{Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.shift(s, d, c), g, Th.Term.quan(Bk.Quan.Q2{}), eg)}
    case AboveD.low{+q, lo, eh}:
      AboveD.low{q, lo, (%eh : {Ev.Term.shift(h, d, c) == Ev.Term.shift(_, d, c) : Bk.Term}; {==})}
    case AboveD.min{+a, +b, pa, pb, eg}:
      AboveD.min{Ev.Term.shift(a, d, c), Ev.Term.shift(b, d, c), AboveD.shift(ds, a, h, pa, d, c), AboveD.shift(ds, b, h, pb, d, c), (%eg : {Ev.Term.shift(g, d, c) == Ev.Term.shift(_, d, c) : Bk.Term}; {==})}
    case AboveD.min_a{+a, +b, pa, eh}:
      AboveD.min_a{Ev.Term.shift(a, d, c), Ev.Term.shift(b, d, c), AboveD.shift(ds, g, a, pa, d, c), (%eh : {Ev.Term.shift(h, d, c) == Ev.Term.shift(_, d, c) : Bk.Term}; {==})}
    case AboveD.min_b{+a, +b, pb, eh}:
      AboveD.min_b{Ev.Term.shift(a, d, c), Ev.Term.shift(b, d, c), AboveD.shift(ds, g, b, pb, d, c), (%eh : {Ev.Term.shift(h, d, c) == Ev.Term.shift(_, d, c) : Bk.Term}; {==})}
    case AboveD.pre{+g2, +h2, rg, rh, q}:
      AboveD.pre{Ev.Term.shift(g2, d, c), Ev.Term.shift(h2, d, c), Run.shift(ds, g, g2, rg, d, c), Run.shift(ds, h, h2, rh, d, c), AboveD.shift(ds, g2, h2, q, d, c)}

def FitsD.shift(+ds: List<&2, Bk.Def>, -U: Bk.Term, -T: Bk.Term, p: FitsD<ds, U, T>, +d: Nat, +c: Nat) -> FitsD<ds, Ev.Term.shift(U, d, c), Ev.Term.shift(T, d, c)>:
  match p:
    case FitsD.conv{c1}:
      FitsD.conv{ConvD.shift(ds, U, T, c1, d, c)}
    case FitsD.typ{+g, +h, f, eU, eT}:
      FitsD.typ{Ev.Term.shift(g, d, c), Ev.Term.shift(h, d, c), AboveD.shift(ds, g, h, f, d, c), (%eU : {Ev.Term.shift(U, d, c) == Ev.Term.shift(_, d, c) : Bk.Term}; {==}), (%eT : {Ev.Term.shift(T, d, c) == Ev.Term.shift(_, d, c) : Bk.Term}; {==})}
    case FitsD.enu{+ks, +js, es, eU, eT}:
      FitsD.enu{ks, js, es, (%eU : {Ev.Term.shift(U, d, c) == Ev.Term.shift(_, d, c) : Bk.Term}; {==}), (%eT : {Ev.Term.shift(T, d, c) == Ev.Term.shift(_, d, c) : Bk.Term}; {==})}
    case FitsD.all{+q, +A, +B, +C, +D, pA, pB, eU, eT}:
      FitsD.all{q, Ev.Term.shift(A, d, c), Ev.Term.shift(B, d, 1n+c), Ev.Term.shift(C, d, c), Ev.Term.shift(D, d, 1n+c), FitsD.shift(ds, C, A, pA, d, c), FitsD.shift(ds, B, D, pB, d, 1n+c), (%eU : {Ev.Term.shift(U, d, c) == Ev.Term.shift(_, d, c) : Bk.Term}; {==}), (%eT : {Ev.Term.shift(T, d, c) == Ev.Term.shift(_, d, c) : Bk.Term}; {==})}
    case FitsD.trans{+M, p1, p2}:
      FitsD.trans{Ev.Term.shift(M, d, c), FitsD.shift(ds, U, M, p1, d, c), FitsD.shift(ds, M, T, p2, d, c)}

def ConvD.subst(+ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, c0: ConvD<ds, a, b>, +e: List<&2, Bk.Term>, +d: Nat) -> ConvD<ds, Ev.Term.subst(a, e, d), Ev.Term.subst(b, e, d)>:
  match c0:
    case ConvD{+m, pa, pb}:
      ConvD{Ev.Term.subst(m, e, d), Run.subst(ds, a, m, pa, e, d), Run.subst(ds, b, m, pb, e, d)}

def AboveD.subst(+ds: List<&2, Bk.Def>, -g: Bk.Term, -h: Bk.Term, p: AboveD<ds, g, h>, +e: List<&2, Bk.Term>, +d: Nat) -> AboveD<ds, Ev.Term.subst(g, e, d), Ev.Term.subst(h, e, d)>:
  match p:
    case AboveD.conv{c1}:
      AboveD.conv{ConvD.subst(ds, g, h, c1, e, d)}
    case AboveD.q2{eg}:
      AboveD.q2{Equal.cong(Bk.Term, Bk.Term, s => Ev.Term.subst(s, e, d), g, Th.Term.quan(Bk.Quan.Q2{}), eg)}
    case AboveD.low{+q, lo, eh}:
      AboveD.low{q, lo, (%eh : {Ev.Term.subst(h, e, d) == Ev.Term.subst(_, e, d) : Bk.Term}; {==})}
    case AboveD.min{+a, +b, pa, pb, eg}:
      AboveD.min{Ev.Term.subst(a, e, d), Ev.Term.subst(b, e, d), AboveD.subst(ds, a, h, pa, e, d), AboveD.subst(ds, b, h, pb, e, d), (%eg : {Ev.Term.subst(g, e, d) == Ev.Term.subst(_, e, d) : Bk.Term}; {==})}
    case AboveD.min_a{+a, +b, pa, eh}:
      AboveD.min_a{Ev.Term.subst(a, e, d), Ev.Term.subst(b, e, d), AboveD.subst(ds, g, a, pa, e, d), (%eh : {Ev.Term.subst(h, e, d) == Ev.Term.subst(_, e, d) : Bk.Term}; {==})}
    case AboveD.min_b{+a, +b, pb, eh}:
      AboveD.min_b{Ev.Term.subst(a, e, d), Ev.Term.subst(b, e, d), AboveD.subst(ds, g, b, pb, e, d), (%eh : {Ev.Term.subst(h, e, d) == Ev.Term.subst(_, e, d) : Bk.Term}; {==})}
    case AboveD.pre{+g2, +h2, rg, rh, q}:
      AboveD.pre{Ev.Term.subst(g2, e, d), Ev.Term.subst(h2, e, d), Run.subst(ds, g, g2, rg, e, d), Run.subst(ds, h, h2, rh, e, d), AboveD.subst(ds, g2, h2, q, e, d)}

def FitsD.subst(+ds: List<&2, Bk.Def>, -U: Bk.Term, -T: Bk.Term, p: FitsD<ds, U, T>, +e: List<&2, Bk.Term>, +d: Nat) -> FitsD<ds, Ev.Term.subst(U, e, d), Ev.Term.subst(T, e, d)>:
  match p:
    case FitsD.conv{c1}:
      FitsD.conv{ConvD.subst(ds, U, T, c1, e, d)}
    case FitsD.typ{+g, +h, f, eU, eT}:
      FitsD.typ{Ev.Term.subst(g, e, d), Ev.Term.subst(h, e, d), AboveD.subst(ds, g, h, f, e, d), (%eU : {Ev.Term.subst(U, e, d) == Ev.Term.subst(_, e, d) : Bk.Term}; {==}), (%eT : {Ev.Term.subst(T, e, d) == Ev.Term.subst(_, e, d) : Bk.Term}; {==})}
    case FitsD.enu{+ks, +js, es, eU, eT}:
      FitsD.enu{ks, js, es, (%eU : {Ev.Term.subst(U, e, d) == Ev.Term.subst(_, e, d) : Bk.Term}; {==}), (%eT : {Ev.Term.subst(T, e, d) == Ev.Term.subst(_, e, d) : Bk.Term}; {==})}
    case FitsD.all{+q, +A, +B, +C, +D, pA, pB, eU, eT}:
      FitsD.all{q, Ev.Term.subst(A, e, d), Ev.Term.subst(B, e, 1n+d), Ev.Term.subst(C, e, d), Ev.Term.subst(D, e, 1n+d), FitsD.subst(ds, C, A, pA, e, d), FitsD.subst(ds, B, D, pB, e, 1n+d), (%eU : {Ev.Term.subst(U, e, d) == Ev.Term.subst(_, e, d) : Bk.Term}; {==}), (%eT : {Ev.Term.subst(T, e, d) == Ev.Term.subst(_, e, d) : Bk.Term}; {==})}
    case FitsD.trans{+M, p1, p2}:
      FitsD.trans{Ev.Term.subst(M, e, d), FitsD.subst(ds, U, M, p1, e, d), FitsD.subst(ds, M, T, p2, e, d)}

# Typing
# ------

# what a rule asks of the domain A of a q binder (Th.Typed.data)
def TypedD.data(ds: List<&2, Bk.Def>, G: List<&2, Bk.Term>, q: Bk.Quan, A: Bk.Term) -> Data:
  match q:
    case Bk.Quan.Q2{}:
      TypedD<ds, G, A, Th.Term.T2()>
    case _:
      Unit

# t has the type T, under the types G of its variables, the last one first (Th.Typed)
type TypedD<-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -t: Bk.Term, -T: Bk.Term> is Data:
  TypedD.var{
    i: Nat,
    A: Bk.Term,
    eg: {Th.Ctx.get(G, i) == Some{A} : Maybe<Bk.Term>},
    et: {t == Bk.Term.Var{i} : Bk.Term},
    eT: {T == Ev.Term.shift(A, 1n+i, 0n) : Bk.Term}
  }
  # the def's type is closed, so it is each of its instances
  TypedD.ref{
    k: List<&2, Word(8n)>,
    n: List<&2, Word(8n)>,
    D: Bk.Term,
    v: Bk.Term,
    o: Bool,
    eg: {Ev.Book.get(ds, k) == Some{Bk.Def{n, D, v, o}} : Maybe<Bk.Def>},
    ec: K.Yes(Th.Term.is_closed(D, 0n)),
    et: {t == Bk.Term.Ref{k} : Bk.Term},
    eT: {T == D : Bk.Term}
  }
  TypedD.ann{
    x: Bk.Term,
    pT: TypedD<ds, G, T, Th.Term.T1()>,
    px: TypedD<ds, G, x, T>,
    et: {t == Bk.Term.Ann{x, T} : Bk.Term}
  }
  TypedD.lett{
    q: Bk.Quan,
    v: Bk.Term,
    V: Bk.Term,
    f: Bk.Term,
    pv: TypedD<ds, G, v, V>,
    pd: TypedD.data(ds, G, q, V),
    pf: TypedD<ds, G, Ev.Term.inst(f, v), T>,
    et: {t == Bk.Term.Let{q, v, f} : Bk.Term}
  }
  TypedD.typ{
    q: Bk.Term,
    pq: TypedD<ds, G, q, Bk.Term.Enu{Th.Names.quans()}>,
    et: {t == Bk.Term.Typ{q} : Bk.Term},
    eT: {T == Th.Term.T1() : Bk.Term}
  }
  TypedD.min{
    a: Bk.Term,
    b: Bk.Term,
    pa: TypedD<ds, G, a, Bk.Term.Enu{Th.Names.quans()}>,
    pb: TypedD<ds, G, b, Bk.Term.Enu{Th.Names.quans()}>,
    et: {t == Bk.Term.Min{a, b} : Bk.Term},
    eT: {T == Bk.Term.Enu{Th.Names.quans()} : Bk.Term}
  }
  TypedD.all{
    q: Bk.Quan,
    A: Bk.Term,
    B: Bk.Term,
    pA: TypedD<ds, G, A, Th.Term.kindof(q, Th.Term.T1())>,
    pB: TypedD<ds, Con{A, G}, B, Th.Term.T1()>,
    et: {t == Bk.Term.All{q, A, B} : Bk.Term},
    eT: {T == Th.Term.T1() : Bk.Term}
  }
  TypedD.lam{
    q: Bk.Quan,
    p: Bk.Quan,
    A: Bk.Term,
    B: Bk.Term,
    f: Bk.Term,
    el: K.Yes(Ev.Quan.lives_as(p, q)),
    pd: TypedD.data(ds, G, q, A),
    pf: TypedD<ds, Con{A, G}, f, B>,
    et: {t == Bk.Term.Lam{q, f} : Bk.Term},
    eT: {T == Bk.Term.All{p, A, B} : Bk.Term}
  }
  TypedD.app{
    q: Bk.Quan,
    f: Bk.Term,
    x: Bk.Term,
    A: Bk.Term,
    B: Bk.Term,
    pf: TypedD<ds, G, f, Bk.Term.All{q, A, B}>,
    px: TypedD<ds, G, x, A>,
    et: {t == Bk.Term.App{q, f, x} : Bk.Term},
    eT: {T == Ev.Term.inst(B, x) : Bk.Term}
  }
  TypedD.sig{
    q: Bk.Quan,
    A: Bk.Term,
    B: Bk.Term,
    g: Bk.Term,
    pA: TypedD<ds, G, A, Th.Term.kindof(q, Bk.Term.Typ{g})>,
    pB: TypedD<ds, Con{A, G}, B, Bk.Term.Typ{Th.Term.up(g)}>,
    et: {t == Bk.Term.Sig{q, A, B} : Bk.Term},
    eT: {T == Bk.Term.Typ{g} : Bk.Term}
  }
  TypedD.tup{
    q: Bk.Quan,
    a: Bk.Term,
    b: Bk.Term,
    A: Bk.Term,
    B: Bk.Term,
    pa: TypedD<ds, G, a, A>,
    pb: TypedD<ds, G, b, Ev.Term.inst(B, a)>,
    et: {t == Bk.Term.Tup{q, a, b} : Bk.Term},
    eT: {T == Bk.Term.Sig{q, A, B} : Bk.Term}
  }
  TypedD.prj{
    q: Bk.Quan,
    r: Bk.Quan,
    h: Bk.Term,
    A: Bk.Term,
    B: Bk.Term,
    P: Bk.Term,
    el: K.Yes(Ev.Quan.live(q)),
    ph: TypedD<ds, G, h, Bk.Term.All{Ev.Quan.fld(r, q), A, Bk.Term.All{q, B, Th.Term.at_pair(r, P)}}>,
    et: {t == Bk.Term.Prj{h} : Bk.Term},
    eT: {T == Bk.Term.All{q, Bk.Term.Sig{r, A, B}, P} : Bk.Term}
  }
  TypedD.enu{
    ks: List<&2, List<&2, Word(8n)>>,
    et: {t == Bk.Term.Enu{ks} : Bk.Term},
    eT: {T == Th.Term.T2() : Bk.Term}
  }
  TypedD.lab{
    k: List<&2, Word(8n)>,
    ks: List<&2, List<&2, Word(8n)>>,
    ek: K.Yes(Th.Names.has(ks, k)),
    et: {t == Bk.Term.Lab{k} : Bk.Term},
    eT: {T == Bk.Term.Enu{ks} : Bk.Term}
  }
  TypedD.mat{
    q: Bk.Quan,
    k: List<&2, Word(8n)>,
    ks: List<&2, List<&2, Word(8n)>>,
    h: Bk.Term,
    m: Bk.Term,
    P: Bk.Term,
    el: K.Yes(Ev.Quan.live(q)),
    ek: K.Yes(Th.Names.has(ks, k)),
    ph: TypedD<ds, G, h, Ev.Term.inst(P, Bk.Term.Lab{k})>,
    pm: TypedD<ds, G, m, Bk.Term.All{q, Bk.Term.Enu{Th.Names.erase(ks, k)}, P}>,
    et: {t == Bk.Term.Mat{k, h, m} : Bk.Term},
    eT: {T == Bk.Term.All{q, Bk.Term.Enu{ks}, P} : Bk.Term}
  }
  TypedD.efq{
    q: Bk.Quan,
    P: Bk.Term,
    el: K.Yes(Ev.Quan.live(q)),
    et: {t == Bk.Term.Efq{} : Bk.Term},
    eT: {T == Bk.Term.All{q, Bk.Term.Enu{Nil{}}, P} : Bk.Term}
  }
  TypedD.eql{
    a: Bk.Term,
    b: Bk.Term,
    A: Bk.Term,
    pA: TypedD<ds, G, A, Th.Term.T1()>,
    pa: TypedD<ds, G, a, A>,
    pb: TypedD<ds, G, b, A>,
    et: {t == Bk.Term.Eql{a, b, A} : Bk.Term},
    eT: {T == Th.Term.T2() : Bk.Term}
  }
  TypedD.rfl{
    a: Bk.Term,
    b: Bk.Term,
    A: Bk.Term,
    c: ConvD<ds, a, b>,
    et: {t == Bk.Term.Rfl{} : Bk.Term},
    eT: {T == Bk.Term.Eql{a, b, A} : Bk.Term}
  }
  # J: P binds x, then h : {a == x}
  TypedD.rwt{
    e: Bk.Term,
    P: Bk.Term,
    f: Bk.Term,
    a: Bk.Term,
    b: Bk.Term,
    A: Bk.Term,
    pe: TypedD<ds, G, e, Bk.Term.Eql{a, b, A}>,
    pP: TypedD<ds, Con{Bk.Term.Eql{Th.Term.up(a), Bk.Term.Var{0n}, Th.Term.up(A)}, Con{A, G}}, P, Th.Term.T1()>,
    pt: FitsD<ds, Ev.Term.inst(Ev.Term.inst(P, Th.Term.up(e)), b), T>,
    pf: TypedD<ds, G, f, Ev.Term.inst(Ev.Term.inst(P, Bk.Term.Rfl{}), a)>,
    et: {t == Bk.Term.Rwt{e, P, f} : Bk.Term}
  }
  TypedD.conv{U: Bk.Term, p: TypedD<ds, G, t, U>, c: FitsD<ds, U, T>}

# A derivation of the theory
# --------------------------

# the derivation of the theory
def TypedD.th(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -t: Bk.Term, -T: Bk.Term, p: TypedD<ds, G, t, T>) -> Th.Typed<ds, G, t, T>:
  match p:
    case TypedD.var{+i, +A, +eg, +et, +eT}:
      Th.Typed.var{i, A, eg, et, eT}
    case TypedD.ref{+k, +n, +D, +v, +o, +eg, _, +et, +eT}:
      Th.Typed.ref{k, n, D, v, o, Nil{}, eg, et, (%Sb.subst_nil(D, 0n) : {T == _ : Bk.Term}; eT)}
    case TypedD.ann{+x, +pT, +px, +et}:
      Th.Typed.ann{x, TypedD.th(ds, G, T, Th.Term.T1(), pT), TypedD.th(ds, G, x, T, px), et}
    case TypedD.lett{Bk.Quan.Q0{}, +v, +V, +f, +pv, _, +pf, +et}:
      Th.Typed.lett{Bk.Quan.Q0{}, v, V, f, TypedD.th(ds, G, v, V, pv), Unit{}, TypedD.th(ds, G, Ev.Term.inst(f, v), T, pf), et}
    case TypedD.lett{Bk.Quan.Q1{}, +v, +V, +f, +pv, _, +pf, +et}:
      Th.Typed.lett{Bk.Quan.Q1{}, v, V, f, TypedD.th(ds, G, v, V, pv), Unit{}, TypedD.th(ds, G, Ev.Term.inst(f, v), T, pf), et}
    case TypedD.lett{Bk.Quan.Q2{}, +v, +V, +f, +pv, +pd, +pf, +et}:
      Th.Typed.lett{Bk.Quan.Q2{}, v, V, f, TypedD.th(ds, G, v, V, pv), TypedD.th(ds, G, V, Th.Term.T2(), pd), TypedD.th(ds, G, Ev.Term.inst(f, v), T, pf), et}
    case TypedD.typ{+q, +pq, +et, +eT}:
      Th.Typed.typ{q, TypedD.th(ds, G, q, Bk.Term.Enu{Th.Names.quans()}, pq), et, eT}
    case TypedD.min{+a, +b, +pa, +pb, +et, +eT}:
      Th.Typed.min{a, b, TypedD.th(ds, G, a, Bk.Term.Enu{Th.Names.quans()}, pa), TypedD.th(ds, G, b, Bk.Term.Enu{Th.Names.quans()}, pb), et, eT}
    case TypedD.all{+q, +A, +B, +pA, +pB, +et, +eT}:
      Th.Typed.all{q, A, B, TypedD.th(ds, G, A, Th.Term.kindof(q, Th.Term.T1()), pA), TypedD.th(ds, Con{A, G}, B, Th.Term.T1(), pB), et, eT}
    case TypedD.lam{Bk.Quan.Q0{}, +p, +A, +B, +f, +el, _, +pf, +et, +eT}:
      Th.Typed.lam{Bk.Quan.Q0{}, p, A, B, f, el, Unit{}, TypedD.th(ds, Con{A, G}, f, B, pf), et, eT}
    case TypedD.lam{Bk.Quan.Q1{}, +p, +A, +B, +f, +el, _, +pf, +et, +eT}:
      Th.Typed.lam{Bk.Quan.Q1{}, p, A, B, f, el, Unit{}, TypedD.th(ds, Con{A, G}, f, B, pf), et, eT}
    case TypedD.lam{Bk.Quan.Q2{}, +p, +A, +B, +f, +el, +pd, +pf, +et, +eT}:
      Th.Typed.lam{Bk.Quan.Q2{}, p, A, B, f, el, TypedD.th(ds, G, A, Th.Term.T2(), pd), TypedD.th(ds, Con{A, G}, f, B, pf), et, eT}
    case TypedD.app{+q, +f, +x, +A, +B, +pf, +px, +et, +eT}:
      Th.Typed.app{q, f, x, A, B, TypedD.th(ds, G, f, Bk.Term.All{q, A, B}, pf), TypedD.th(ds, G, x, A, px), et, eT}
    case TypedD.sig{+q, +A, +B, +g, +pA, +pB, +et, +eT}:
      Th.Typed.sig{q, A, B, g, TypedD.th(ds, G, A, Th.Term.kindof(q, Bk.Term.Typ{g}), pA), TypedD.th(ds, Con{A, G}, B, Bk.Term.Typ{Th.Term.up(g)}, pB), et, eT}
    case TypedD.tup{+q, +a, +b, +A, +B, +pa, +pb, +et, +eT}:
      Th.Typed.tup{q, a, b, A, B, TypedD.th(ds, G, a, A, pa), TypedD.th(ds, G, b, Ev.Term.inst(B, a), pb), et, eT}
    case TypedD.prj{+q, +r, +h, +A, +B, +P, +el, +ph, +et, +eT}:
      Th.Typed.prj{q, r, h, A, B, P, el, TypedD.th(ds, G, h, Bk.Term.All{Ev.Quan.fld(r, q), A, Bk.Term.All{q, B, Th.Term.at_pair(r, P)}}, ph), et, eT}
    case TypedD.enu{+ks, +et, +eT}:
      Th.Typed.enu{ks, et, eT}
    case TypedD.lab{+k, +ks, +ek, +et, +eT}:
      Th.Typed.lab{k, ks, ek, et, eT}
    case TypedD.mat{+q, +k, +ks, +h, +m, +P, +el, +ek, +ph, +pm, +et, +eT}:
      Th.Typed.mat{q, k, ks, h, m, P, el, ek, TypedD.th(ds, G, h, Ev.Term.inst(P, Bk.Term.Lab{k}), ph), TypedD.th(ds, G, m, Bk.Term.All{q, Bk.Term.Enu{Th.Names.erase(ks, k)}, P}, pm), et, eT}
    case TypedD.efq{+q, +P, +el, +et, +eT}:
      Th.Typed.efq{q, P, el, et, eT}
    case TypedD.eql{+a, +b, +A, +pA, +pa, +pb, +et, +eT}:
      Th.Typed.eql{a, b, A, TypedD.th(ds, G, A, Th.Term.T1(), pA), TypedD.th(ds, G, a, A, pa), TypedD.th(ds, G, b, A, pb), et, eT}
    case TypedD.rfl{+a, +b, +A, +c, +et, +eT}:
      Th.Typed.rfl{a, b, A, ConvD.th(ds, a, b, c), et, eT}
    case TypedD.rwt{+e, +P, +f, +a, +b, +A, +pe, +pP, +pt, +pf, +et}:
      Th.Typed.rwt{e, P, f, a, b, A, TypedD.th(ds, G, e, Bk.Term.Eql{a, b, A}, pe), TypedD.th(ds, Con{Bk.Term.Eql{Th.Term.up(a), Bk.Term.Var{0n}, Th.Term.up(A)}, Con{A, G}}, P, Th.Term.T1(), pP), FitsD.th(ds, Ev.Term.inst(Ev.Term.inst(P, Th.Term.up(e)), b), T, pt), TypedD.th(ds, G, f, Ev.Term.inst(Ev.Term.inst(P, Bk.Term.Rfl{}), a), pf), et}
    case TypedD.conv{+U, +p, +c}:
      Th.Typed.conv{U, TypedD.th(ds, G, t, U, p), FitsD.th(ds, U, T, c)}
