import Base
import ../../../Book/impl.bend as Bk
import ../store.bend as S
import ./array.bend as Ar
import ./meaning.bend as Mg
import ./state.bend as St
import ../solver_laws.bend as Lw
import ./part_cut.bend as Pc
import ./rows_base.bend as Rs
import ./part_within.bend as Pw
import ../../../Theory/proofs/part_fill.bend as Pf
import ./rows_facts.bend as Rf
import ../../../Shared/proofs/split.bend as By
import ./carry.bend as Ca
import ../../../Shared/proofs/kit.bend as Ki
import ./sealed.bend as Sea
import ./seal_fill.bend as Sea2
import ../../../Theory/proofs/meta_fits.bend as Met
import ../../../Theory/proofs/typed_data.bend as Typ
import ./terms.bend as Te

# The facts of all defs, in a part of the book
# ============================================
#
# A fact whose term names only defs of the part ks is a fact of the part (part_within.bend); the others are of
# terms that mean nothing there: under them is a Ref of a name that the part cuts

# What names only defs of ks
# --------------------------
# A leaf without meaning
# ----------------------

type LeafLost<-N: Mg.Names, -k: Nat, -t: U32> is Data:
  LeafLost{k3: {k == 3n : Nat}, hk: Ki.Yes(Mg.Names.has(N, S.Ref.at(t))), cu: Ki.Yes(Mg.Names.cut(N, S.Ref.at(t)))}

def no_leaf(-N: Mg.Names, -k: Nat, -t: U32, h: Ki.No(True{})) -> LeafLost<N, k, t>:
  Ki.ff(LeafLost<N, k, t>, Equal.sym(Bool, True{}, False{}, h))

def leaf_lost(k: Nat, -N: Mg.Names, +s: Pc.Split<N>, +ks: Pc.Ks(), +t: U32, ok: Ki.Yes(Mg.Leaf.ok(N, k, t)), nt: Ki.No(Mg.Ref.is_new(t)), h: Ki.No(Lw.Term.within(Mg.Leaf(N, k, S.Ref.at(t)), ks))) -> LeafLost<Pc.Cuts(N, ks), k, t>:
  match k:
    case 3n:
      +hn = Ki.and.r(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t)), Ki.and.r(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t))), ok))
      LeafLost{{==}, Pc.has_cut(N, s, ks, S.Ref.at(t), hn), Pc.cut_yes(N, s, ks, S.Ref.at(t), hn, h)}
    case 16n:
      Ki.no.both(LeafLost<Pc.Cuts(N, ks), 16n, t>, Mg.Ref.is_new(t), Ki.and.r(S.Ref.is_closed(t), Mg.Ref.is_new(t), ok), nt)
    case 0n:
      no_leaf(Pc.Cuts(N, ks), 0n, t, h)
    case 1n:
      no_leaf(Pc.Cuts(N, ks), 1n, t, h)
    case 2n:
      no_leaf(Pc.Cuts(N, ks), 2n, t, h)
    case 4n:
      no_leaf(Pc.Cuts(N, ks), 4n, t, h)
    case 5n:
      no_leaf(Pc.Cuts(N, ks), 5n, t, h)
    case 6n:
      no_leaf(Pc.Cuts(N, ks), 6n, t, h)
    case 7n:
      no_leaf(Pc.Cuts(N, ks), 7n, t, h)
    case 8n:
      no_leaf(Pc.Cuts(N, ks), 8n, t, h)
    case 9n:
      no_leaf(Pc.Cuts(N, ks), 9n, t, h)
    case 10n:
      no_leaf(Pc.Cuts(N, ks), 10n, t, h)
    case 11n:
      no_leaf(Pc.Cuts(N, ks), 11n, t, h)
    case 12n:
      no_leaf(Pc.Cuts(N, ks), 12n, t, h)
    case 13n:
      no_leaf(Pc.Cuts(N, ks), 13n, t, h)
    case 14n:
      no_leaf(Pc.Cuts(N, ks), 14n, t, h)
    case 15n:
      no_leaf(Pc.Cuts(N, ks), 15n, t, h)
    case 17n:
      no_leaf(Pc.Cuts(N, ks), 17n, t, h)
    case 18n:
      no_leaf(Pc.Cuts(N, ks), 18n, t, h)
    case 19n:
      no_leaf(Pc.Cuts(N, ks), 19n, t, h)
    case 20n:
      no_leaf(Pc.Cuts(N, ks), 20n, t, h)
    case 21n:
      no_leaf(Pc.Cuts(N, ks), 21n, t, h)
    case 22n:
      no_leaf(Pc.Cuts(N, ks), 22n, t, h)
    case 23n:
      no_leaf(Pc.Cuts(N, ks), 23n, t, h)
    case 24n+j:
      no_leaf(Pc.Cuts(N, ks), 24n+j, t, h)

# one part: it names a def out of ks

# of two parts, one names a def out of ks

# a term that names a def out of ks means nothing in the part, when it is of the rows that stay
# of two parts, one names a def out of ks
def either(a: Bool, -b: Bool, -G: Type, h: Ki.No(Bool.and(a, b)), l: Ki.No(a) -> G, r: Ki.No(b) -> G) -> G:
  match a:
    case True{}:
      r(h)
    case False{}:
      l({==})

def unmeant_cut(
  -N: Mg.Names, +s: Pc.Split<N>, +ks: Pc.Ks(), -kk: Bool, +M: Nat, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +rk: St.Rows.Ok(kk, M, w, w, rows), -t: U32, -T: Bk.Term, p: Mg.Is<N, w, t, T>, +lt: Mg.Live<t>,
  nt: Ki.No(Mg.Ref.is_new(t)), h: Ki.No(Lw.Term.within(T, ks))
) -> Mg.Unmeant<Pc.Cuts(N, ks), w, t>:
  match p:
    case Mg.Is.leaf{f, ok, eq, _}:
      {\{LeafLost: k3 => hk => cu => Mg.Unmeant.leaf{f, k3, hk, cu}; \{}} : @l2: LeafLost<Pc.Cuts(N, ks), Mg.Knd(t), t> -> Mg.Unmeant<Pc.Cuts(N, ks), w, t>}(
        Mg.live(t, lt, t => Ki.Yes(Mg.Leaf.ok(N, Mg.Knd(t), t)) -> Ki.No(Mg.Ref.is_new(t)) -> Ki.No(Lw.Term.within(Mg.Leaf(N, Mg.Knd(t), S.Ref.at(t)), ks)) -> LeafLost<Pc.Cuts(N, ks), Mg.Knd(t), t>, v => leaf_lost(Mg.Knd(v), N, s, ks, v))(ok, nt, (%eq : Ki.No(Lw.Term.within(_, ks)); h)))
    case Mg.Is.a{+m, +a, +b, +c, +X, +f, +r, px, +eq}:
      +i = Mg.Rowed.in(w, t, m, a, b, c, T, r)
      +o = Rs.in_old_l(kk, M, w, rows, rk, t, lt, m, a, b, c, i, nt)
      +h1 : Ki.No(Lw.Term.within(X, ks)) = Mg.live(t, lt, t => Ki.No(Lw.Term.within(Mg.Made1(N, Mg.Knd(t), m, a, X), ks)) -> Ki.No(Lw.Term.within(X, ks)), v => h => (%Ca.made1_in(Mg.Knd(v), N, m, a, X, ks) : Ki.No(_); h))((%eq : Ki.No(Lw.Term.within(_, ks)); h))
      Mg.Unmeant.part{m, a, b, c, i, 0n, a, (%Equal.sym(Nat, Mg.Form(Mg.Knd(t)), 1n, f) : {List.get(&2, U32, Mg.Parts(_, a, b, c), 0n) == Some{a} : Maybe<&2, U32>}; {==}), unmeant_cut(N, s, ks, kk, M, w, rows, rk, a, X, px, Mg.Live{a, {==}}, Rs.Old.na(a, b, c, 0, o), h1)}
    case Mg.Is.b{+m, +a, +b, +c, +X, +f, +r, px, _, +eq}:
      +i = Mg.Rowed.in(w, t, m, a, b, c, T, r)
      +o = Rs.in_old_l(kk, M, w, rows, rk, t, lt, m, a, b, c, i, nt)
      +h1 : Ki.No(Lw.Term.within(X, ks)) = Mg.live(t, lt, t => Ki.No(Lw.Term.within(Mg.Made1(N, Mg.Knd(t), m, a, X), ks)) -> Ki.No(Lw.Term.within(X, ks)), v => h => (%Ca.made1_in(Mg.Knd(v), N, m, a, X, ks) : Ki.No(_); h))((%eq : Ki.No(Lw.Term.within(_, ks)); h))
      Mg.Unmeant.part{m, a, b, c, i, 0n, b, (%Equal.sym(Nat, Mg.Form(Mg.Knd(t)), 2n, f) : {List.get(&2, U32, Mg.Parts(_, a, b, c), 0n) == Some{b} : Maybe<&2, U32>}; {==}), unmeant_cut(N, s, ks, kk, M, w, rows, rk, b, X, px, Mg.Live{b, {==}}, Rs.Old.nb(a, b, c, 0, o), h1)}
    case Mg.Is.ab{+m, +a, +b, +c, +X, +Y, +f, +r, px, py, _, +eq}:
      +i = Mg.Rowed.in(w, t, m, a, b, c, T, r)
      +o = Rs.in_old_l(kk, M, w, rows, rk, t, lt, m, a, b, c, i, nt)
      +h1 : Ki.No(Te.and.within(X, ks, Y)) = Mg.live(t, lt, t => Ki.No(Lw.Term.within(Mg.Made2(N, Mg.Knd(t), m, a, X, Y), ks)) -> Ki.No(Te.and.within(X, ks, Y)), v => h => (%Ca.made2_in(Mg.Knd(v), N, m, a, X, Y, ks) : Ki.No(_); h))((%eq : Ki.No(Lw.Term.within(_, ks)); h))
      either(Lw.Term.within(X, ks), Lw.Term.within(Y, ks), Mg.Unmeant<Pc.Cuts(N, ks), w, t>, h1, hx0 => Mg.Unmeant.part{m, a, b, c, i, 0n, a, (%Equal.sym(Nat, Mg.Form(Mg.Knd(t)), 3n, f) : {List.get(&2, U32, Mg.Parts(_, a, b, c), 0n) == Some{a} : Maybe<&2, U32>}; {==}), unmeant_cut(N, s, ks, kk, M, w, rows, rk, a, X, px, Mg.Live{a, {==}}, Rs.Old.na(a, b, c, 0, o), hx0)}, hx1 => Mg.Unmeant.part{m, a, b, c, i, 1n, b, (%Equal.sym(Nat, Mg.Form(Mg.Knd(t)), 3n, f) : {List.get(&2, U32, Mg.Parts(_, a, b, c), 1n) == Some{b} : Maybe<&2, U32>}; {==}), unmeant_cut(N, s, ks, kk, M, w, rows, rk, b, Y, py, Mg.Live{b, {==}}, Rs.Old.nb(a, b, c, 0, o), hx1)})
    case Mg.Is.bc{+m, +a, +b, +c, +X, +Y, +f, +r, px, py, _, +eq}:
      +i = Mg.Rowed.in(w, t, m, a, b, c, T, r)
      +o = Rs.in_old_l(kk, M, w, rows, rk, t, lt, m, a, b, c, i, nt)
      +h1 : Ki.No(Te.and.within(X, ks, Y)) = Mg.live(t, lt, t => Ki.No(Lw.Term.within(Mg.Made2(N, Mg.Knd(t), m, a, X, Y), ks)) -> Ki.No(Te.and.within(X, ks, Y)), v => h => (%Ca.made2_in(Mg.Knd(v), N, m, a, X, Y, ks) : Ki.No(_); h))((%eq : Ki.No(Lw.Term.within(_, ks)); h))
      either(Lw.Term.within(X, ks), Lw.Term.within(Y, ks), Mg.Unmeant<Pc.Cuts(N, ks), w, t>, h1, hx0 => Mg.Unmeant.part{m, a, b, c, i, 0n, b, (%Equal.sym(Nat, Mg.Form(Mg.Knd(t)), 4n, f) : {List.get(&2, U32, Mg.Parts(_, a, b, c), 0n) == Some{b} : Maybe<&2, U32>}; {==}), unmeant_cut(N, s, ks, kk, M, w, rows, rk, b, X, px, Mg.Live{b, {==}}, Rs.Old.nb(a, b, c, 0, o), hx0)}, hx1 => Mg.Unmeant.part{m, a, b, c, i, 1n, c, (%Equal.sym(Nat, Mg.Form(Mg.Knd(t)), 4n, f) : {List.get(&2, U32, Mg.Parts(_, a, b, c), 1n) == Some{c} : Maybe<&2, U32>}; {==}), unmeant_cut(N, s, ks, kk, M, w, rows, rk, c, Y, py, Mg.Live{c, {==}}, Rs.Old.nc(a, b, c, 0, o), hx1)})
    case Mg.Is.abc{+m, +a, +b, +c, +X, +Y, +Z, +f, +r, px, py, pz, +eq}:
      -t1 = Ki.No(Bool.and(Te.and.within(X, ks, Y), Lw.Term.within(Z, ks)))
      +i = Mg.Rowed.in(w, t, m, a, b, c, T, r)
      +o = Rs.in_old_l(kk, M, w, rows, rk, t, lt, m, a, b, c, i, nt)
      +h1 : t1 = Mg.live(t, lt, t => Ki.No(Lw.Term.within(Mg.Made3(Mg.Knd(t), X, Y, Z), ks)) -> t1, v => h => (%Ca.made3_in(Mg.Knd(v), X, Y, Z, ks) : Ki.No(_); h))((%eq : Ki.No(Lw.Term.within(_, ks)); h))
      either(Te.and.within(X, ks, Y), Lw.Term.within(Z, ks), Mg.Unmeant<Pc.Cuts(N, ks), w, t>, h1, h2 => either(Lw.Term.within(X, ks), Lw.Term.within(Y, ks), Mg.Unmeant<Pc.Cuts(N, ks), w, t>, h2, hx0 => Mg.Unmeant.part{m, a, b, c, i, 0n, a, (%Equal.sym(Nat, Mg.Form(Mg.Knd(t)), 5n, f) : {List.get(&2, U32, Mg.Parts(_, a, b, c), 0n) == Some{a} : Maybe<&2, U32>}; {==}), unmeant_cut(N, s, ks, kk, M, w, rows, rk, a, X, px, Mg.Live{a, {==}}, Rs.Old.na(a, b, c, 0, o), hx0)}, hx1 => Mg.Unmeant.part{m, a, b, c, i, 1n, b, (%Equal.sym(Nat, Mg.Form(Mg.Knd(t)), 5n, f) : {List.get(&2, U32, Mg.Parts(_, a, b, c), 1n) == Some{b} : Maybe<&2, U32>}; {==}), unmeant_cut(N, s, ks, kk, M, w, rows, rk, b, Y, py, Mg.Live{b, {==}}, Rs.Old.nb(a, b, c, 0, o), hx1)}), hx2 => Mg.Unmeant.part{m, a, b, c, i, 2n, c, (%Equal.sym(Nat, Mg.Form(Mg.Knd(t)), 5n, f) : {List.get(&2, U32, Mg.Parts(_, a, b, c), 2n) == Some{c} : Maybe<&2, U32>}; {==}), unmeant_cut(N, s, ks, kk, M, w, rows, rk, c, Z, pz, Mg.Live{c, {==}}, Rs.Old.nc(a, b, c, 0, o), hx2)})
    case Mg.Is.labs{_, _, _, _, eq}:
      Ki.ff(Mg.Unmeant<Pc.Cuts(N, ks), w, t>, Equal.sym(Bool, True{}, False{}, (%eq : Ki.No(Lw.Term.within(_, ks)); h)))

# no term means nothing where no name is cut
def unmeant_uncut(-N: Mg.Names, +uc: St.Uncut(N), -w: Mg.Rows, -t: U32, u: Mg.Unmeant<N, w, t>, +lt: Mg.Live<t>) -> Empty:
  match u lt:
    case Mg.Unmeant.leaf{_, _, _, cu} Mg.Live{+x, +e}:
      Ki.no.both(Empty, Mg.Names.cut(N, S.Ref.at(t)), cu, (%e : Ki.No(Mg.Names.cut(N, S.Ref.at(_))); St.uncut_open(N, S.Ref.at(x), uc)))
    case Mg.Unmeant.part{_, _, _, _, _, _, +x, _, u} _:
      unmeant_uncut(N, uc, w, x, u, Mg.Live{x, {==}})

# a fact of the book, in the part: of its terms, or of a term that means nothing there
def factw_cut(-N: Mg.Names, +no: St.NamesOk<N>, +uc: St.Uncut(N), +ds: List<&2, Bk.Def>, +ks: Pc.Ks(), +hw: Pw.Closed(ds, ks), -kk: Bool, +M: Nat, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +rk: St.Rows.Ok(kk, M, w, w, rows), -h: S.Weak, p: St.FactW<N, ds, w, h>) -> St.FactW<Pc.Cuts(N, ks), Pf.filled(ds, ks), w, h>:
  match p:
    case St.FactW.none{_}:
      p
    case St.FactW.is{+s, +t, +r, +e, +nz, +T, +R, +pt, pr, q, +q2, tr, +nn}:
      By.bool.of(Lw.Term.within(T, ks), x => St.FactW<Pc.Cuts(N, ks), Pf.filled(ds, ks), w, h>, +ex => St.FactW.is{s, t, r, e, nz, T, R, Pc.is_cut(N, no, ks, w, t, T, pt, ex), Pc.is_cut(N, no, ks, w, r, R, pr, Pw.within_run(ds, ks, hw, T, R, q2, ex)), (%Equal.sym(List<&2, Bk.Def>, Sea.Sealed(Pf.filled(ds, ks)), Pf.filled(Sea.Sealed(ds), ks), Sea2.seal_filled(ds, ks)) : Met.Run<_, T, R>; Pw.filled_run(Sea.Sealed(ds), ks, Pw.sealed_in(ds, ks, hw), T, R, q, ex)), Pw.filled_run(ds, ks, hw, T, R, q2, ex), tr, nn}, ex => St.FactW.lost{s, t, r, e, nz, unmeant_cut(N, Pc.split(N, no), ks, kk, M, w, rows, rk, t, T, pt, Mg.Live{t, {==}}, Rf.Old2.na(t, r, Rf.old2(t, r, nn)), ex), nn})
    case St.FactW.lost{_, +t, _, _, _, u, _}:
      Empty.absurd(St.FactW<Pc.Cuts(N, ks), Pf.filled(ds, ks), w, h>, unmeant_uncut(N, uc, w, t, u, Mg.Live{t, {==}}))

def facts_cut(-N: Mg.Names, +no: St.NamesOk<N>, +uc: St.Uncut(N), +ds: List<&2, Bk.Def>, +ks: Pc.Ks(), +hw: Pw.Closed(ds, ks), -kk: Bool, +M: Nat, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +rk: St.Rows.Ok(kk, M, w, w, rows), -h: S.Same, p: St.FactS<N, ds, w, h>) -> St.FactS<Pc.Cuts(N, ks), Pf.filled(ds, ks), w, h>:
  match p:
    case St.FactS.none{_}:
      p
    case St.FactS.is{+s, +a, +b, +r, +e, +nz, +A, +B, +pa, +pb, q, q2, +nn}:
      -t1 = Pf.filled(ds, ks)
      By.bool.of(Lw.Term.within(A, ks), x => St.FactS<Pc.Cuts(N, ks), t1, w, h>, +ex => By.bool.of(Lw.Term.within(B, ks), y => St.FactS<Pc.Cuts(N, ks), t1, w, h>, +ey => St.FactS.is{s, a, b, r, e, nz, A, B, Pc.is_cut(N, no, ks, w, a, A, pa, ex), Pc.is_cut(N, no, ks, w, b, B, pb, ey), (%Equal.sym(List<&2, Bk.Def>, Sea.Sealed(t1), Pf.filled(Sea.Sealed(ds), ks), Sea2.seal_filled(ds, ks)) : Typ.ConvD<_, A, B>; Pw.filled_conv(Sea.Sealed(ds), ks, Pw.sealed_in(ds, ks, hw), A, B, q, ex, ey)), Pw.filled_conv(ds, ks, hw, A, B, q2, ex, ey), nn}, ey => St.FactS.lost_b{s, a, b, r, e, nz, unmeant_cut(N, Pc.split(N, no), ks, kk, M, w, rows, rk, b, B, pb, Mg.Live{b, {==}}, Rf.Old2.nb(a, b, Rf.old2(a, b, nn)), ey), nn}), +ex => By.bool.of(Lw.Term.within(B, ks), y => St.FactS<Pc.Cuts(N, ks), t1, w, h>, ey => St.FactS.lost{s, a, b, r, e, nz, unmeant_cut(N, Pc.split(N, no), ks, kk, M, w, rows, rk, a, A, pa, Mg.Live{a, {==}}, Rf.Old2.na(a, b, Rf.old2(a, b, nn)), ex), nn}, ey => St.FactS.lost{s, a, b, r, e, nz, unmeant_cut(N, Pc.split(N, no), ks, kk, M, w, rows, rk, a, A, pa, Mg.Live{a, {==}}, Rf.Old2.na(a, b, Rf.old2(a, b, nn)), ex), nn}))
    case St.FactS.lost{_, +a, _, _, _, _, u, _}:
      Empty.absurd(St.FactS<Pc.Cuts(N, ks), Pf.filled(ds, ks), w, h>, unmeant_uncut(N, uc, w, a, u, Mg.Live{a, {==}}))
    case St.FactS.lost_b{_, _, +b, _, _, _, u, _}:
      Empty.absurd(St.FactS<Pc.Cuts(N, ks), Pf.filled(ds, ks), w, h>, unmeant_uncut(N, uc, w, b, u, Mg.Live{b, {==}}))
