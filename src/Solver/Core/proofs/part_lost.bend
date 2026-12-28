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
import ./impl.bend as I
import ../laws.bend as La
import ../../spec.bend as D
import ./top_data.bend as Da
import ./top_over.bend as Ov
import ./known_terms.bend as Kt
import ./read_rel.bend as Rr
import ./read_freeze.bend as Fz
import ../../../Compiler/Prims/proofs/kit.bend as Pr
import ./store_mk.bend as Mk
import ./store_is.bend as Si
import ./store_bits.bend as B
import ./store_grow.bend as Gr
import ./store_two.bend as Tw
import ./read_named.bend as Rn
import ../solver_laws.bend as Lw
import ./part_cut.bend as Pc
import ./rows_base.bend as Rs
import ./part_within.bend as Pw
import ../../../Theory/proofs/part_fill.bend as Pf
import ./sealed.bend as Se
import ../../../Theory/proofs/meta_fits.bend as MF
import ./rows_facts.bend as Rf

# The facts of all defs, in a part of the book
# ============================================
#
# A fact whose term names only defs of the part ks is a fact of the part (part_within.bend); the others are of
# terms that mean nothing there: under them is a Ref of a name that the part cuts

# What names only defs of ks
# --------------------------

def up_sucs(n: Nat, -s: Mg.Name, -u: Mg.Name, -X: Bk.Term, -ks: Pc.Ks(), h: {Lw.Term.within(X, ks) == True{} : Bool}) -> {Lw.Term.within(Mg.Sucs(n, s, u, X), ks) == True{} : Bool}:
  match n:
    case 0n:
      h
    case 1n+p:
      (%Equal.sym(Bool, Lw.Term.within(Mg.Sucs(p, s, u, X), ks), True{}, up_sucs(p, s, u, X, ks, h)) : {Bool.and(_, True{}) == True{} : Bool}; {==})

def up_one(k: Nat, -N: Mg.Names, -m: U32, +a: U32, -X: Bk.Term, -ks: Pc.Ks(), h: {Lw.Term.within(X, ks) == True{} : Bool}) -> {Lw.Term.within(Mg.Made1(N, k, m, a, X), ks) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n:
      h
    case 2n:
      h
    case 3n:
      h
    case 4n:
      h
    case 5n:
      h
    case 6n:
      h
    case 7n:
      h
    case 8n:
      h
    case 9n:
      h
    case 10n:
      h
    case 11n:
      h
    case 12n:
      h
    case 13n:
      h
    case 14n:
      up_sucs(U32.to_nat(a), Mg.Names.get(N, 5), Mg.Names.get(N, 4), X, ks, h)
    case 15n+j:
      h

def up_two(k: Nat, -N: Mg.Names, -m: U32, -a: U32, -X: Bk.Term, -Y: Bk.Term, -ks: Pc.Ks(), h: {Bool.and(Lw.Term.within(X, ks), Lw.Term.within(Y, ks)) == True{} : Bool}) -> {Lw.Term.within(Mg.Made2(N, k, m, a, X, Y), ks) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n:
      h
    case 2n:
      h
    case 3n:
      h
    case 4n:
      h
    case 5n:
      h
    case 6n:
      h
    case 7n:
      h
    case 8n:
      h
    case 9n:
      h
    case 10n:
      h
    case 11n:
      h
    case 12n:
      h
    case 13n:
      h
    case 14n:
      h
    case 15n:
      h
    case 16n:
      h
    case 17n:
      h
    case 18n+j:
      h

def up_three(k: Nat, -X: Bk.Term, -Y: Bk.Term, -Z: Bk.Term, -ks: Pc.Ks(), h: {Bool.and(Bool.and(Lw.Term.within(X, ks), Lw.Term.within(Y, ks)), Lw.Term.within(Z, ks)) == True{} : Bool}) -> {Lw.Term.within(Mg.Made3(k, X, Y, Z), ks) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n:
      h
    case 2n:
      h
    case 3n:
      h
    case 4n:
      h
    case 5n:
      h
    case 6n:
      h
    case 7n:
      h
    case 8n+j:
      h

def no_both(a: Bool, b: Bool, ha: {a == True{} : Bool}, hb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case False{} _:
      ha
    case True{} False{}:
      hb

def tf(-G: Type, -b: Bool, h: {b == True{} : Bool}, g: {b == False{} : Bool}) -> G:
  Ar.no(G, Equal.trans(Bool, False{}, b, True{}, Equal.sym(Bool, b, False{}, g), h))

# A leaf without meaning
# ----------------------

type LeafLost<-N: Mg.Names, -k: Nat, -t: U32> is Data:
  LeafLost{k3: {k == 3n : Nat}, hk: {Mg.Names.has(N, S.Ref.at(t)) == True{} : Bool}, cu: {Mg.Names.cut(N, S.Ref.at(t)) == True{} : Bool}}

def leaf_lost(k: Nat, -N: Mg.Names, +s: Pc.Split<N>, +ks: Pc.Ks(), +t: U32, ok: {Mg.Leaf.ok(N, k, t) == True{} : Bool}, nt: {Mg.Ref.is_new(t) == False{} : Bool}, h: {Lw.Term.within(Mg.Leaf(N, k, S.Ref.at(t)), ks) == False{} : Bool}) -> LeafLost<Pc.Cuts(N, ks), k, t>:
  match k:
    case 3n:
      +hn = Mk.and_r(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t)), Mk.and_r(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t))), ok))
      LeafLost{{==}, Pc.has_cut(N, s, ks, S.Ref.at(t), hn), Pc.cut_yes(N, s, ks, S.Ref.at(t), hn, h)}
    case 16n:
      tf(LeafLost<Pc.Cuts(N, ks), 16n, t>, Mg.Ref.is_new(t), Mk.and_r(S.Ref.is_closed(t), Mg.Ref.is_new(t), ok), nt)
    case 0n:
      Ar.no(LeafLost<Pc.Cuts(N, ks), 0n, t>, Equal.sym(Bool, Lw.Term.within(Mg.Leaf(N, 0n, S.Ref.at(t)), ks), False{}, h))
    case 1n:
      Ar.no(LeafLost<Pc.Cuts(N, ks), 1n, t>, Equal.sym(Bool, Lw.Term.within(Mg.Leaf(N, 1n, S.Ref.at(t)), ks), False{}, h))
    case 2n:
      Ar.no(LeafLost<Pc.Cuts(N, ks), 2n, t>, Equal.sym(Bool, Lw.Term.within(Mg.Leaf(N, 2n, S.Ref.at(t)), ks), False{}, h))
    case 4n:
      Ar.no(LeafLost<Pc.Cuts(N, ks), 4n, t>, Equal.sym(Bool, Lw.Term.within(Mg.Leaf(N, 4n, S.Ref.at(t)), ks), False{}, h))
    case 5n:
      Ar.no(LeafLost<Pc.Cuts(N, ks), 5n, t>, Equal.sym(Bool, Lw.Term.within(Mg.Leaf(N, 5n, S.Ref.at(t)), ks), False{}, h))
    case 6n:
      Ar.no(LeafLost<Pc.Cuts(N, ks), 6n, t>, Equal.sym(Bool, Lw.Term.within(Mg.Leaf(N, 6n, S.Ref.at(t)), ks), False{}, h))
    case 7n:
      Ar.no(LeafLost<Pc.Cuts(N, ks), 7n, t>, Equal.sym(Bool, Lw.Term.within(Mg.Leaf(N, 7n, S.Ref.at(t)), ks), False{}, h))
    case 8n:
      Ar.no(LeafLost<Pc.Cuts(N, ks), 8n, t>, Equal.sym(Bool, Lw.Term.within(Mg.Leaf(N, 8n, S.Ref.at(t)), ks), False{}, h))
    case 9n:
      Ar.no(LeafLost<Pc.Cuts(N, ks), 9n, t>, Equal.sym(Bool, Lw.Term.within(Mg.Leaf(N, 9n, S.Ref.at(t)), ks), False{}, h))
    case 10n:
      Ar.no(LeafLost<Pc.Cuts(N, ks), 10n, t>, Equal.sym(Bool, Lw.Term.within(Mg.Leaf(N, 10n, S.Ref.at(t)), ks), False{}, h))
    case 11n:
      Ar.no(LeafLost<Pc.Cuts(N, ks), 11n, t>, Equal.sym(Bool, Lw.Term.within(Mg.Leaf(N, 11n, S.Ref.at(t)), ks), False{}, h))
    case 12n:
      Ar.no(LeafLost<Pc.Cuts(N, ks), 12n, t>, Equal.sym(Bool, Lw.Term.within(Mg.Leaf(N, 12n, S.Ref.at(t)), ks), False{}, h))
    case 13n:
      Ar.no(LeafLost<Pc.Cuts(N, ks), 13n, t>, Equal.sym(Bool, Lw.Term.within(Mg.Leaf(N, 13n, S.Ref.at(t)), ks), False{}, h))
    case 14n:
      Ar.no(LeafLost<Pc.Cuts(N, ks), 14n, t>, Equal.sym(Bool, Lw.Term.within(Mg.Leaf(N, 14n, S.Ref.at(t)), ks), False{}, h))
    case 15n:
      Ar.no(LeafLost<Pc.Cuts(N, ks), 15n, t>, Equal.sym(Bool, Lw.Term.within(Mg.Leaf(N, 15n, S.Ref.at(t)), ks), False{}, h))
    case 17n:
      Ar.no(LeafLost<Pc.Cuts(N, ks), 17n, t>, Equal.sym(Bool, Lw.Term.within(Mg.Leaf(N, 17n, S.Ref.at(t)), ks), False{}, h))
    case 18n:
      Ar.no(LeafLost<Pc.Cuts(N, ks), 18n, t>, Equal.sym(Bool, Lw.Term.within(Mg.Leaf(N, 18n, S.Ref.at(t)), ks), False{}, h))
    case 19n:
      Ar.no(LeafLost<Pc.Cuts(N, ks), 19n, t>, Equal.sym(Bool, Lw.Term.within(Mg.Leaf(N, 19n, S.Ref.at(t)), ks), False{}, h))
    case 20n:
      Ar.no(LeafLost<Pc.Cuts(N, ks), 20n, t>, Equal.sym(Bool, Lw.Term.within(Mg.Leaf(N, 20n, S.Ref.at(t)), ks), False{}, h))
    case 21n:
      Ar.no(LeafLost<Pc.Cuts(N, ks), 21n, t>, Equal.sym(Bool, Lw.Term.within(Mg.Leaf(N, 21n, S.Ref.at(t)), ks), False{}, h))
    case 22n:
      Ar.no(LeafLost<Pc.Cuts(N, ks), 22n, t>, Equal.sym(Bool, Lw.Term.within(Mg.Leaf(N, 22n, S.Ref.at(t)), ks), False{}, h))
    case 23n:
      Ar.no(LeafLost<Pc.Cuts(N, ks), 23n, t>, Equal.sym(Bool, Lw.Term.within(Mg.Leaf(N, 23n, S.Ref.at(t)), ks), False{}, h))
    case 24n+j:
      Ar.no(LeafLost<Pc.Cuts(N, ks), 24n+j, t>, Equal.sym(Bool, Lw.Term.within(Mg.Leaf(N, 24n+j, S.Ref.at(t)), ks), False{}, h))



def leaf_of(-N2: Mg.Names, -w: Mg.Rows, -t: U32, f: {Mg.Form(Mg.Knd(t)) == 0n : Nat}, l: LeafLost<N2, Mg.Knd(t), t>) -> Mg.Unmeant<N2, w, t>:
  match l:
    case LeafLost{k3, hk, cu}:
      Mg.Unmeant.leaf{f, k3, hk, cu}

# one part: it names a def out of ks
def lost1(x: Bool, -X: Bk.Term, -ks: Pc.Ks(), ex: {Lw.Term.within(X, ks) == x : Bool}, -T1: Bk.Term, up: {Lw.Term.within(X, ks) == True{} : Bool} -> {Lw.Term.within(T1, ks) == True{} : Bool},
  h: {Lw.Term.within(T1, ks) == False{} : Bool}, -U: Data, g: {Lw.Term.within(X, ks) == False{} : Bool} -> U) -> U:
  match x:
    case True{}:
      tf(U, Lw.Term.within(T1, ks), up(ex), h)
    case False{}:
      g(ex)

# of two parts, one names a def out of ks
def lost2(x: Bool, y: Bool, +X: Bk.Term, +Y: Bk.Term, +ks: Pc.Ks(), ex: {Lw.Term.within(X, ks) == x : Bool}, ey: {Lw.Term.within(Y, ks) == y : Bool}, -T1: Bk.Term,
  up: {Bool.and(Lw.Term.within(X, ks), Lw.Term.within(Y, ks)) == True{} : Bool} -> {Lw.Term.within(T1, ks) == True{} : Bool},
  h: {Lw.Term.within(T1, ks) == False{} : Bool}, -U: Data, g1: {Lw.Term.within(X, ks) == False{} : Bool} -> U, g2: {Lw.Term.within(Y, ks) == False{} : Bool} -> U) -> U:
  match x y:
    case True{} True{}:
      tf(U, Lw.Term.within(T1, ks), up(no_both(Lw.Term.within(X, ks), Lw.Term.within(Y, ks), ex, ey)), h)
    case False{} _:
      g1(ex)
    case True{} False{}:
      g2(ey)

def lost3(x: Bool, y: Bool, z: Bool, +X: Bk.Term, +Y: Bk.Term, +Z: Bk.Term, +ks: Pc.Ks(), ex: {Lw.Term.within(X, ks) == x : Bool}, ey: {Lw.Term.within(Y, ks) == y : Bool}, ez: {Lw.Term.within(Z, ks) == z : Bool}, -T1: Bk.Term,
  up: {Bool.and(Bool.and(Lw.Term.within(X, ks), Lw.Term.within(Y, ks)), Lw.Term.within(Z, ks)) == True{} : Bool} -> {Lw.Term.within(T1, ks) == True{} : Bool},
  h: {Lw.Term.within(T1, ks) == False{} : Bool}, -U: Data, g1: {Lw.Term.within(X, ks) == False{} : Bool} -> U, g2: {Lw.Term.within(Y, ks) == False{} : Bool} -> U, g3: {Lw.Term.within(Z, ks) == False{} : Bool} -> U) -> U:
  match x y z:
    case True{} True{} True{}:
      tf(U, Lw.Term.within(T1, ks), up(no_both(Bool.and(Lw.Term.within(X, ks), Lw.Term.within(Y, ks)), Lw.Term.within(Z, ks), no_both(Lw.Term.within(X, ks), Lw.Term.within(Y, ks), ex, ey), ez)), h)
    case False{} _ _:
      g1(ex)
    case True{} False{} _:
      g2(ey)
    case True{} True{} False{}:
      g3(ez)

def in_l(-w: Mg.Rows, -t: U32, -u: U32, e: {u == t : U32}, -m: U32, -a: U32, -b: U32, -c: U32, i: Mg.In<w, Mg.Ent{Mg.Idx(t), m, a, b, c}>) -> Mg.In<w, Mg.Ent{Mg.Idx(u), m, a, b, c}>:
  (%Equal.sym(U32, u, t, e) : Mg.In<w, Mg.Ent{Mg.Idx(_), m, a, b, c}>; i)

# a term that names a def out of ks means nothing in the part, when it is of the rows that stay
def unmeant_cut(
  -N: Mg.Names, +s: Pc.Split<N>, +ks: Pc.Ks(), -kk: Bool, +M: Nat, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +rk: St.Rows.Ok(kk, M, w, w, rows), -t: U32, -T: Bk.Term, p: Mg.Is<N, w, t, T>, +lt: Pc.Live<t>,
  nt: {Mg.Ref.is_new(t) == False{} : Bool}, h: {Lw.Term.within(T, ks) == False{} : Bool}
) -> Mg.Unmeant<Pc.Cuts(N, ks), w, t>:
  match p lt:
    case Mg.Is.leaf{f, ok, eq, cu} Pc.Live{+u, +e}:
      +eu = Equal.sym(U32, u, t, e)
      leaf_of(Pc.Cuts(N, ks), w, t, f, (%e : LeafLost<Pc.Cuts(N, ks), Mg.Knd(_), _>; leaf_lost(Mg.Knd(u), N, s, ks, u, (%eu : {Mg.Leaf.ok(N, Mg.Knd(_), _) == True{} : Bool}; ok), (%eu : {Mg.Ref.is_new(_) == False{} : Bool}; nt),
        (%eu : {Lw.Term.within(Mg.Leaf(N, Mg.Knd(_), S.Ref.at(_)), ks) == False{} : Bool}; (%eq : {Lw.Term.within(_, ks) == False{} : Bool}; h)))))
    case Mg.Is.a{+m, +a, +b, +c, +X, +f, +r, px, +eq} Pc.Live{+u, +e}:
      +eu = Equal.sym(U32, u, t, e)
      +h1 : {Lw.Term.within(Mg.Made1(N, Mg.Knd(u), m, a, X), ks) == False{} : Bool} = (%eu : {Lw.Term.within(Mg.Made1(N, Mg.Knd(_), m, a, X), ks) == False{} : Bool}; (%eq : {Lw.Term.within(_, ks) == False{} : Bool}; h))
      +o = Rs.in_old(kk, M, w, rows, rk, u, m, a, b, c, in_l(w, t, u, e, m, a, b, c, Mg.Rowed.in(w, t, m, a, b, c, T, r)), (%eu : {Mg.Ref.is_new(_) == False{} : Bool}; nt))
      lost1(Lw.Term.within(X, ks), X, ks, {==}, Mg.Made1(N, Mg.Knd(u), m, a, X), hx => up_one(Mg.Knd(u), N, m, a, X, ks, hx), h1, Mg.Unmeant<Pc.Cuts(N, ks), w, t>, hx => Mg.Unmeant.a{m, a, b, c, f, Mg.Rowed.in(w, t, m, a, b, c, T, r), unmeant_cut(N, s, ks, kk, M, w, rows, rk, a, X, px, Pc.Live{a, {==}}, Rs.Old.na(a, b, c, 0, o), hx)})
    case Mg.Is.b{+m, +a, +b, +c, +X, +f, +r, px, ok, +eq} Pc.Live{+u, +e}:
      +eu = Equal.sym(U32, u, t, e)
      +h1 : {Lw.Term.within(Mg.Made1(N, Mg.Knd(u), m, a, X), ks) == False{} : Bool} = (%eu : {Lw.Term.within(Mg.Made1(N, Mg.Knd(_), m, a, X), ks) == False{} : Bool}; (%eq : {Lw.Term.within(_, ks) == False{} : Bool}; h))
      +o = Rs.in_old(kk, M, w, rows, rk, u, m, a, b, c, in_l(w, t, u, e, m, a, b, c, Mg.Rowed.in(w, t, m, a, b, c, T, r)), (%eu : {Mg.Ref.is_new(_) == False{} : Bool}; nt))
      lost1(Lw.Term.within(X, ks), X, ks, {==}, Mg.Made1(N, Mg.Knd(u), m, a, X), hx => up_one(Mg.Knd(u), N, m, a, X, ks, hx), h1, Mg.Unmeant<Pc.Cuts(N, ks), w, t>, hx => Mg.Unmeant.b{m, a, b, c, f, Mg.Rowed.in(w, t, m, a, b, c, T, r), unmeant_cut(N, s, ks, kk, M, w, rows, rk, b, X, px, Pc.Live{b, {==}}, Rs.Old.nb(a, b, c, 0, o), hx)})
    case Mg.Is.ab{+m, +a, +b, +c, +X, +Y, +f, +r, px, py, ok, +eq} Pc.Live{+u, +e}:
      +eu = Equal.sym(U32, u, t, e)
      +h1 : {Lw.Term.within(Mg.Made2(N, Mg.Knd(u), m, a, X, Y), ks) == False{} : Bool} = (%eu : {Lw.Term.within(Mg.Made2(N, Mg.Knd(_), m, a, X, Y), ks) == False{} : Bool}; (%eq : {Lw.Term.within(_, ks) == False{} : Bool}; h))
      +o = Rs.in_old(kk, M, w, rows, rk, u, m, a, b, c, in_l(w, t, u, e, m, a, b, c, Mg.Rowed.in(w, t, m, a, b, c, T, r)), (%eu : {Mg.Ref.is_new(_) == False{} : Bool}; nt))
      lost2(Lw.Term.within(X, ks), Lw.Term.within(Y, ks), X, Y, ks, {==}, {==}, Mg.Made2(N, Mg.Knd(u), m, a, X, Y), hx => up_two(Mg.Knd(u), N, m, a, X, Y, ks, hx), h1, Mg.Unmeant<Pc.Cuts(N, ks), w, t>, hx => Mg.Unmeant.ab_a{m, a, b, c, f, Mg.Rowed.in(w, t, m, a, b, c, T, r), unmeant_cut(N, s, ks, kk, M, w, rows, rk, a, X, px, Pc.Live{a, {==}}, Rs.Old.na(a, b, c, 0, o), hx)}, hx => Mg.Unmeant.ab_b{m, a, b, c, f, Mg.Rowed.in(w, t, m, a, b, c, T, r), unmeant_cut(N, s, ks, kk, M, w, rows, rk, b, Y, py, Pc.Live{b, {==}}, Rs.Old.nb(a, b, c, 0, o), hx)})
    case Mg.Is.bc{+m, +a, +b, +c, +X, +Y, +f, +r, px, py, ok, +eq} Pc.Live{+u, +e}:
      +eu = Equal.sym(U32, u, t, e)
      +h1 : {Lw.Term.within(Mg.Made2(N, Mg.Knd(u), m, a, X, Y), ks) == False{} : Bool} = (%eu : {Lw.Term.within(Mg.Made2(N, Mg.Knd(_), m, a, X, Y), ks) == False{} : Bool}; (%eq : {Lw.Term.within(_, ks) == False{} : Bool}; h))
      +o = Rs.in_old(kk, M, w, rows, rk, u, m, a, b, c, in_l(w, t, u, e, m, a, b, c, Mg.Rowed.in(w, t, m, a, b, c, T, r)), (%eu : {Mg.Ref.is_new(_) == False{} : Bool}; nt))
      lost2(Lw.Term.within(X, ks), Lw.Term.within(Y, ks), X, Y, ks, {==}, {==}, Mg.Made2(N, Mg.Knd(u), m, a, X, Y), hx => up_two(Mg.Knd(u), N, m, a, X, Y, ks, hx), h1, Mg.Unmeant<Pc.Cuts(N, ks), w, t>, hx => Mg.Unmeant.bc_b{m, a, b, c, f, Mg.Rowed.in(w, t, m, a, b, c, T, r), unmeant_cut(N, s, ks, kk, M, w, rows, rk, b, X, px, Pc.Live{b, {==}}, Rs.Old.nb(a, b, c, 0, o), hx)}, hx => Mg.Unmeant.bc_c{m, a, b, c, f, Mg.Rowed.in(w, t, m, a, b, c, T, r), unmeant_cut(N, s, ks, kk, M, w, rows, rk, c, Y, py, Pc.Live{c, {==}}, Rs.Old.nc(a, b, c, 0, o), hx)})
    case Mg.Is.abc{+m, +a, +b, +c, +X, +Y, +Z, +f, +r, px, py, pz, +eq} Pc.Live{+u, +e}:
      +eu = Equal.sym(U32, u, t, e)
      +h1 : {Lw.Term.within(Mg.Made3(Mg.Knd(u), X, Y, Z), ks) == False{} : Bool} = (%eu : {Lw.Term.within(Mg.Made3(Mg.Knd(_), X, Y, Z), ks) == False{} : Bool}; (%eq : {Lw.Term.within(_, ks) == False{} : Bool}; h))
      +o = Rs.in_old(kk, M, w, rows, rk, u, m, a, b, c, in_l(w, t, u, e, m, a, b, c, Mg.Rowed.in(w, t, m, a, b, c, T, r)), (%eu : {Mg.Ref.is_new(_) == False{} : Bool}; nt))
      lost3(Lw.Term.within(X, ks), Lw.Term.within(Y, ks), Lw.Term.within(Z, ks), X, Y, Z, ks, {==}, {==}, {==}, Mg.Made3(Mg.Knd(u), X, Y, Z), hx => up_three(Mg.Knd(u), X, Y, Z, ks, hx), h1, Mg.Unmeant<Pc.Cuts(N, ks), w, t>, hx => Mg.Unmeant.abc_a{m, a, b, c, f, Mg.Rowed.in(w, t, m, a, b, c, T, r), unmeant_cut(N, s, ks, kk, M, w, rows, rk, a, X, px, Pc.Live{a, {==}}, Rs.Old.na(a, b, c, 0, o), hx)}, hx => Mg.Unmeant.abc_b{m, a, b, c, f, Mg.Rowed.in(w, t, m, a, b, c, T, r), unmeant_cut(N, s, ks, kk, M, w, rows, rk, b, Y, py, Pc.Live{b, {==}}, Rs.Old.nb(a, b, c, 0, o), hx)}, hx => Mg.Unmeant.abc_c{m, a, b, c, f, Mg.Rowed.in(w, t, m, a, b, c, T, r), unmeant_cut(N, s, ks, kk, M, w, rows, rk, c, Z, pz, Pc.Live{c, {==}}, Rs.Old.nc(a, b, c, 0, o), hx)})
    case Mg.Is.labs{ls, f, ok, lp, eq} _:
      Ar.no(Mg.Unmeant<Pc.Cuts(N, ks), w, t>, Equal.sym(Bool, True{}, False{}, (%eq : {Lw.Term.within(_, ks) == False{} : Bool}; h)))

# no term means nothing where no name is cut
def unmeant_uncut(-N: Mg.Names, +uc: St.Uncut(N), -w: Mg.Rows, -t: U32, u: Mg.Unmeant<N, w, t>, +lt: Pc.Live<t>) -> Empty:
  match u lt:
    case Mg.Unmeant.leaf{f, k3, hk, cu} Pc.Live{+x, +e}:
      tf(Empty, Mg.Names.cut(N, S.Ref.at(t)), cu, (%e : {Mg.Names.cut(N, S.Ref.at(_)) == False{} : Bool}; St.uncut_open(N, S.Ref.at(x), uc)))
    case Mg.Unmeant.a{+m, +a, +b, +c, f, i, u} _:
      unmeant_uncut(N, uc, w, a, u, Pc.Live{a, {==}})
    case Mg.Unmeant.b{+m, +a, +b, +c, f, i, u} _:
      unmeant_uncut(N, uc, w, b, u, Pc.Live{b, {==}})
    case Mg.Unmeant.ab_a{+m, +a, +b, +c, f, i, u} _:
      unmeant_uncut(N, uc, w, a, u, Pc.Live{a, {==}})
    case Mg.Unmeant.ab_b{+m, +a, +b, +c, f, i, u} _:
      unmeant_uncut(N, uc, w, b, u, Pc.Live{b, {==}})
    case Mg.Unmeant.bc_b{+m, +a, +b, +c, f, i, u} _:
      unmeant_uncut(N, uc, w, b, u, Pc.Live{b, {==}})
    case Mg.Unmeant.bc_c{+m, +a, +b, +c, f, i, u} _:
      unmeant_uncut(N, uc, w, c, u, Pc.Live{c, {==}})
    case Mg.Unmeant.abc_a{+m, +a, +b, +c, f, i, u} _:
      unmeant_uncut(N, uc, w, a, u, Pc.Live{a, {==}})
    case Mg.Unmeant.abc_b{+m, +a, +b, +c, f, i, u} _:
      unmeant_uncut(N, uc, w, b, u, Pc.Live{b, {==}})
    case Mg.Unmeant.abc_c{+m, +a, +b, +c, f, i, u} _:
      unmeant_uncut(N, uc, w, c, u, Pc.Live{c, {==}})

# The facts of all defs, in the part
# ----------------------------------

def factw_in(x: Bool, -N: Mg.Names, +no: St.NamesOk<N>, +ds: List<&2, Bk.Def>, +ks: Pc.Ks(), +hw: Pw.Closed(ds, ks), -kk: Bool, +M: Nat, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +rk: St.Rows.Ok(kk, M, w, w, rows), +s: U32, +t: U32, +r: U32, -h: S.Weak, e: {h == S.Weak{s, t, r} : S.Weak}, nz: {U32.is_zero(s) == False{} : Bool},
  +T: Bk.Term, +R: Bk.Term, pt: Mg.Is<N, w, t, T>, pr: Mg.Is<N, w, r, R>, q: MF.Run<Se.Sealed(ds), T, R>, +q2: MF.Run<ds, T, R>, tr: {Mg.Term.loose(R) == 0n : Nat}, +nn: {Mg.Ref.is_new(U32.or(t, r)) == False{} : Bool},
  +ex: {Lw.Term.within(T, ks) == x : Bool}) -> St.FactW<Pc.Cuts(N, ks), Pf.filled(ds, ks), w, h>:
  match x:
    case True{}:
      St.FactW.is{s, t, r, e, nz, T, R, Pc.is_cut(N, no, ks, w, t, T, pt, ex), Pc.is_cut(N, no, ks, w, r, R, pr, Pw.run_within(ds, ks, hw, T, R, q2, ex)),
        Pw.run_sealed_filled(ds, ks, hw, T, R, q, ex), Pw.run_filled(ds, ks, hw, T, R, q2, ex), tr, nn}
    case False{}:
      St.FactW.lost{s, t, r, e, nz, unmeant_cut(N, Pc.split(N, no), ks, kk, M, w, rows, rk, t, T, pt, Pc.Live{t, {==}}, Rf.Old2.na(t, r, Rf.old2(t, r, nn)), ex), nn}

# a fact of the book, in the part: of its terms, or of a term that means nothing there
def factw_cut(-N: Mg.Names, +no: St.NamesOk<N>, +uc: St.Uncut(N), +ds: List<&2, Bk.Def>, +ks: Pc.Ks(), +hw: Pw.Closed(ds, ks), -kk: Bool, +M: Nat, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +rk: St.Rows.Ok(kk, M, w, w, rows), -h: S.Weak, p: St.FactW<N, ds, w, h>) -> St.FactW<Pc.Cuts(N, ks), Pf.filled(ds, ks), w, h>:
  match p:
    case St.FactW.none{e}:
      St.FactW.none{e}
    case St.FactW.is{+s, +t, +r, e, nz, +T, +R, pt, pr, q, +q2, tr, +nn}:
      factw_in(Lw.Term.within(T, ks), N, no, ds, ks, hw, kk, M, w, rows, rk, s, t, r, h, e, nz, T, R, pt, pr, q, q2, tr, nn, {==})
    case St.FactW.lost{s, +t, r, e, nz, u, nn}:
      Empty.absurd(St.FactW<Pc.Cuts(N, ks), Pf.filled(ds, ks), w, h>, unmeant_uncut(N, uc, w, t, u, Pc.Live{t, {==}}))

def facts_in(x: Bool, y: Bool, -N: Mg.Names, +no: St.NamesOk<N>, +ds: List<&2, Bk.Def>, +ks: Pc.Ks(), +hw: Pw.Closed(ds, ks), -kk: Bool, +M: Nat, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +rk: St.Rows.Ok(kk, M, w, w, rows), +s: U32, +a: U32, +b: U32, +r: U32, -h: S.Same, e: {h == S.Same{s, a, b, r} : S.Same}, nz: {U32.is_zero(s) == False{} : Bool},
  +A: Bk.Term, +B: Bk.Term, pa: Mg.Is<N, w, a, A>, pb: Mg.Is<N, w, b, B>, q: TD.ConvD<Se.Sealed(ds), A, B>, q2: TD.ConvD<ds, A, B>, +nn: {Mg.Ref.is_new(U32.or(a, b)) == False{} : Bool},
  +ex: {Lw.Term.within(A, ks) == x : Bool}, +ey: {Lw.Term.within(B, ks) == y : Bool}) -> St.FactS<Pc.Cuts(N, ks), Pf.filled(ds, ks), w, h>:
  match x y:
    case True{} True{}:
      St.FactS.is{s, a, b, r, e, nz, A, B, Pc.is_cut(N, no, ks, w, a, A, pa, ex), Pc.is_cut(N, no, ks, w, b, B, pb, ey),
        Pw.conv_sealed_filled(ds, ks, hw, A, B, q, ex, ey), Pw.conv_filled(ds, ks, hw, A, B, q2, ex, ey), nn}
    case False{} _:
      St.FactS.lost{s, a, b, r, e, nz, unmeant_cut(N, Pc.split(N, no), ks, kk, M, w, rows, rk, a, A, pa, Pc.Live{a, {==}}, Rf.Old2.na(a, b, Rf.old2(a, b, nn)), ex), nn}
    case True{} False{}:
      St.FactS.lost_b{s, a, b, r, e, nz, unmeant_cut(N, Pc.split(N, no), ks, kk, M, w, rows, rk, b, B, pb, Pc.Live{b, {==}}, Rf.Old2.nb(a, b, Rf.old2(a, b, nn)), ey), nn}

def facts_cut(-N: Mg.Names, +no: St.NamesOk<N>, +uc: St.Uncut(N), +ds: List<&2, Bk.Def>, +ks: Pc.Ks(), +hw: Pw.Closed(ds, ks), -kk: Bool, +M: Nat, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +rk: St.Rows.Ok(kk, M, w, w, rows), -h: S.Same, p: St.FactS<N, ds, w, h>) -> St.FactS<Pc.Cuts(N, ks), Pf.filled(ds, ks), w, h>:
  match p:
    case St.FactS.none{e}:
      St.FactS.none{e}
    case St.FactS.is{+s, +a, +b, +r, e, nz, +A, +B, pa, pb, q, q2, +nn}:
      facts_in(Lw.Term.within(A, ks), Lw.Term.within(B, ks), N, no, ds, ks, hw, kk, M, w, rows, rk, s, a, b, r, h, e, nz, A, B, pa, pb, q, q2, nn, {==}, {==})
    case St.FactS.lost{s, +a, b, r, e, nz, u, nn}:
      Empty.absurd(St.FactS<Pc.Cuts(N, ks), Pf.filled(ds, ks), w, h>, unmeant_uncut(N, uc, w, a, u, Pc.Live{a, {==}}))
    case St.FactS.lost_b{s, a, +b, r, e, nz, u, nn}:
      Empty.absurd(St.FactS<Pc.Cuts(N, ks), Pf.filled(ds, ks), w, h>, unmeant_uncut(N, uc, w, b, u, Pc.Live{b, {==}}))
