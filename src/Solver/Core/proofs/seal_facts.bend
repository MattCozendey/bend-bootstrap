import Base
import ../../../Shared/leaf.bend as Lf
import ../../../Book/impl.bend as Bk
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Theory/proofs/meta_fits.bend as MF
import ../store.bend as S
import ./array.bend as Ar
import ./meaning.bend as Mg
import ./state.bend as St
import ./sealed.bend as Se
import ./seal_names.bend as Sn
import ./heads_typed.bend as Hd
import ./seal_unnames.bend as Sh
import ./sealed_twice.bend as Sw
import ./part_cut.bend as Pc

# The facts of all defs, as the book with heads has them
# ======================================================
#
# A fact holds of the sealed book and of the book. With heads (Sn.Shuts, Se.Sealed) it is the same fact: the sealed book
# sealed again is the sealed book, and what holds of the sealed book holds of the book (Hd)

# a leaf of a cut name is one in the book with heads, and back
def leaf_shut(-N: Mg.Names, s: Pc.Split<N>, -t: U32, lt: Pc.Live<t>, hk: {Mg.Names.has(N, S.Ref.at(t)) == True{} : Bool}, cu: {Mg.Names.cut(N, S.Ref.at(t)) == True{} : Bool}) -> {Mg.Names.cut(Sn.Shuts(N), S.Ref.at(t)) == True{} : Bool}:
  match lt:
    case Pc.Live{+x, +e}:
      %e : {Mg.Names.cut(Sn.Shuts(N), S.Ref.at(_)) == True{} : Bool}
      Equal.trans(Bool, Mg.Names.cut(Sn.Shuts(N), S.Ref.at(x)), Mg.Names.cut(N, S.Ref.at(x)), True{}, Sn.cut_shut(N, s, S.Ref.at(x), (%Equal.sym(U32, x, t, e) : {Mg.Names.has(N, S.Ref.at(_)) == True{} : Bool}; hk)), (%Equal.sym(U32, x, t, e) : {Mg.Names.cut(N, S.Ref.at(_)) == True{} : Bool}; cu))

def leaf_unshut(-N: Mg.Names, s: Pc.Split<N>, -t: U32, lt: Pc.Live<t>, hk: {Mg.Names.has(N, S.Ref.at(t)) == True{} : Bool}, cu: {Mg.Names.cut(Sn.Shuts(N), S.Ref.at(t)) == True{} : Bool}) -> {Mg.Names.cut(N, S.Ref.at(t)) == True{} : Bool}:
  match lt:
    case Pc.Live{+x, +e}:
      %e : {Mg.Names.cut(N, S.Ref.at(_)) == True{} : Bool}
      Equal.trans(Bool, Mg.Names.cut(N, S.Ref.at(x)), Mg.Names.cut(Sn.Shuts(N), S.Ref.at(x)), True{}, Equal.sym(Bool, Mg.Names.cut(Sn.Shuts(N), S.Ref.at(x)), Mg.Names.cut(N, S.Ref.at(x)), Sn.cut_shut(N, s, S.Ref.at(x), (%Equal.sym(U32, x, t, e) : {Mg.Names.has(N, S.Ref.at(_)) == True{} : Bool}; hk))), (%Equal.sym(U32, x, t, e) : {Mg.Names.cut(Sn.Shuts(N), S.Ref.at(_)) == True{} : Bool}; cu))

def unmeant_shut(-N: Mg.Names, +s: Pc.Split<N>, -w: Mg.Rows, -t: U32, u: Mg.Unmeant<N, w, t>, +lt: Pc.Live<t>) -> Mg.Unmeant<Sn.Shuts(N), w, t>:
  match u:
    case Mg.Unmeant.leaf{f, k3, +hk, cu}:
      Mg.Unmeant.leaf{f, k3, Sn.has_shut(N, s, S.Ref.at(t), hk), leaf_shut(N, s, t, lt, hk, cu)}
    case Mg.Unmeant.a{+m, +a, +b, +c, f, i, u}:
      Mg.Unmeant.a{m, a, b, c, f, i, unmeant_shut(N, s, w, a, u, Pc.Live{a, {==}})}
    case Mg.Unmeant.b{+m, +a, +b, +c, f, i, u}:
      Mg.Unmeant.b{m, a, b, c, f, i, unmeant_shut(N, s, w, b, u, Pc.Live{b, {==}})}
    case Mg.Unmeant.ab_a{+m, +a, +b, +c, f, i, u}:
      Mg.Unmeant.ab_a{m, a, b, c, f, i, unmeant_shut(N, s, w, a, u, Pc.Live{a, {==}})}
    case Mg.Unmeant.ab_b{+m, +a, +b, +c, f, i, u}:
      Mg.Unmeant.ab_b{m, a, b, c, f, i, unmeant_shut(N, s, w, b, u, Pc.Live{b, {==}})}
    case Mg.Unmeant.bc_b{+m, +a, +b, +c, f, i, u}:
      Mg.Unmeant.bc_b{m, a, b, c, f, i, unmeant_shut(N, s, w, b, u, Pc.Live{b, {==}})}
    case Mg.Unmeant.bc_c{+m, +a, +b, +c, f, i, u}:
      Mg.Unmeant.bc_c{m, a, b, c, f, i, unmeant_shut(N, s, w, c, u, Pc.Live{c, {==}})}
    case Mg.Unmeant.abc_a{+m, +a, +b, +c, f, i, u}:
      Mg.Unmeant.abc_a{m, a, b, c, f, i, unmeant_shut(N, s, w, a, u, Pc.Live{a, {==}})}
    case Mg.Unmeant.abc_b{+m, +a, +b, +c, f, i, u}:
      Mg.Unmeant.abc_b{m, a, b, c, f, i, unmeant_shut(N, s, w, b, u, Pc.Live{b, {==}})}
    case Mg.Unmeant.abc_c{+m, +a, +b, +c, f, i, u}:
      Mg.Unmeant.abc_c{m, a, b, c, f, i, unmeant_shut(N, s, w, c, u, Pc.Live{c, {==}})}

def unmeant_back(-N: Mg.Names, +s: Pc.Split<N>, -w: Mg.Rows, -t: U32, u: Mg.Unmeant<Sn.Shuts(N), w, t>, +lt: Pc.Live<t>) -> Mg.Unmeant<N, w, t>:
  match u:
    case Mg.Unmeant.leaf{f, k3, hk, cu}:
      +hn : {Mg.Names.has(N, S.Ref.at(t)) == True{} : Bool} = Sh.has_unshut(N, s, S.Ref.at(t), hk)
      Mg.Unmeant.leaf{f, k3, hn, leaf_unshut(N, s, t, lt, hn, cu)}
    case Mg.Unmeant.a{+m, +a, +b, +c, f, i, u}:
      Mg.Unmeant.a{m, a, b, c, f, i, unmeant_back(N, s, w, a, u, Pc.Live{a, {==}})}
    case Mg.Unmeant.b{+m, +a, +b, +c, f, i, u}:
      Mg.Unmeant.b{m, a, b, c, f, i, unmeant_back(N, s, w, b, u, Pc.Live{b, {==}})}
    case Mg.Unmeant.ab_a{+m, +a, +b, +c, f, i, u}:
      Mg.Unmeant.ab_a{m, a, b, c, f, i, unmeant_back(N, s, w, a, u, Pc.Live{a, {==}})}
    case Mg.Unmeant.ab_b{+m, +a, +b, +c, f, i, u}:
      Mg.Unmeant.ab_b{m, a, b, c, f, i, unmeant_back(N, s, w, b, u, Pc.Live{b, {==}})}
    case Mg.Unmeant.bc_b{+m, +a, +b, +c, f, i, u}:
      Mg.Unmeant.bc_b{m, a, b, c, f, i, unmeant_back(N, s, w, b, u, Pc.Live{b, {==}})}
    case Mg.Unmeant.bc_c{+m, +a, +b, +c, f, i, u}:
      Mg.Unmeant.bc_c{m, a, b, c, f, i, unmeant_back(N, s, w, c, u, Pc.Live{c, {==}})}
    case Mg.Unmeant.abc_a{+m, +a, +b, +c, f, i, u}:
      Mg.Unmeant.abc_a{m, a, b, c, f, i, unmeant_back(N, s, w, a, u, Pc.Live{a, {==}})}
    case Mg.Unmeant.abc_b{+m, +a, +b, +c, f, i, u}:
      Mg.Unmeant.abc_b{m, a, b, c, f, i, unmeant_back(N, s, w, b, u, Pc.Live{b, {==}})}
    case Mg.Unmeant.abc_c{+m, +a, +b, +c, f, i, u}:
      Mg.Unmeant.abc_c{m, a, b, c, f, i, unmeant_back(N, s, w, c, u, Pc.Live{c, {==}})}

def factw_shut(-N: Mg.Names, +no: St.NamesOk<N>, +ds: List<&2, Bk.Def>, -w: Mg.Rows, -x: S.Weak, p: St.FactW<N, ds, w, x>) -> St.FactW<Sn.Shuts(N), Se.Sealed(ds), w, x>:
  match p:
    case St.FactW.none{e}:
      St.FactW.none{e}
    case St.FactW.is{s, +t, +r, e, nz, +T, +R, pt, pr, +q, q2, tr, nn}:
      St.FactW.is{s, t, r, e, nz, T, R, Sn.is_shut(N, no, w, t, T, pt), Sn.is_shut(N, no, w, r, R, pr), (%Equal.sym(List<&2, Bk.Def>, Se.Sealed(Se.Sealed(ds)), Se.Sealed(ds), Sw.sealed_twice(ds)) : MF.Run<_, T, R>; q), q, tr, nn}
    case St.FactW.lost{s, +t, r, e, nz, u, nn}:
      St.FactW.lost{s, t, r, e, nz, unmeant_shut(N, Pc.split(N, no), w, t, u, Pc.Live{t, {==}}), nn}

def facts_shut(-N: Mg.Names, +no: St.NamesOk<N>, +ds: List<&2, Bk.Def>, -w: Mg.Rows, -x: S.Same, p: St.FactS<N, ds, w, x>) -> St.FactS<Sn.Shuts(N), Se.Sealed(ds), w, x>:
  match p:
    case St.FactS.none{e}:
      St.FactS.none{e}
    case St.FactS.is{s, +a, +b, r, e, nz, +A, +B, pa, pb, +q, q2, nn}:
      St.FactS.is{s, a, b, r, e, nz, A, B, Sn.is_shut(N, no, w, a, A, pa), Sn.is_shut(N, no, w, b, B, pb), (%Equal.sym(List<&2, Bk.Def>, Se.Sealed(Se.Sealed(ds)), Se.Sealed(ds), Sw.sealed_twice(ds)) : TD.ConvD<_, A, B>; q), q, nn}
    case St.FactS.lost{s, +a, b, r, e, nz, u, nn}:
      St.FactS.lost{s, a, b, r, e, nz, unmeant_shut(N, Pc.split(N, no), w, a, u, Pc.Live{a, {==}}), nn}
    case St.FactS.lost_b{s, a, +b, r, e, nz, u, nn}:
      St.FactS.lost_b{s, a, b, r, e, nz, unmeant_shut(N, Pc.split(N, no), w, b, u, Pc.Live{b, {==}}), nn}

def factw_back(-N: Mg.Names, +no: St.NamesOk<N>, +ds: List<&2, Bk.Def>, -w: Mg.Rows, -x: S.Weak, p: St.FactW<Sn.Shuts(N), Se.Sealed(ds), w, x>) -> St.FactW<N, ds, w, x>:
  match p:
    case St.FactW.none{e}:
      St.FactW.none{e}
    case St.FactW.is{s, +t, +r, e, nz, +T, +R, pt, pr, q, +q2, tr, nn}:
      St.FactW.is{s, t, r, e, nz, T, R, Sh.is_unshut(N, no, w, t, T, pt), Sh.is_unshut(N, no, w, r, R, pr), q2, Hd.run(Se.Sealed(ds), ds, Se.own_heads(ds), T, R, q2), tr, nn}
    case St.FactW.lost{s, +t, r, e, nz, u, nn}:
      St.FactW.lost{s, t, r, e, nz, unmeant_back(N, Pc.split(N, no), w, t, u, Pc.Live{t, {==}}), nn}

def facts_back(-N: Mg.Names, +no: St.NamesOk<N>, +ds: List<&2, Bk.Def>, -w: Mg.Rows, -x: S.Same, p: St.FactS<Sn.Shuts(N), Se.Sealed(ds), w, x>) -> St.FactS<N, ds, w, x>:
  match p:
    case St.FactS.none{e}:
      St.FactS.none{e}
    case St.FactS.is{s, +a, +b, r, e, nz, +A, +B, pa, pb, q, +q2, nn}:
      St.FactS.is{s, a, b, r, e, nz, A, B, Sh.is_unshut(N, no, w, a, A, pa), Sh.is_unshut(N, no, w, b, B, pb), q2, Hd.convs(Se.Sealed(ds), ds, Se.own_heads(ds), A, B, q2), nn}
    case St.FactS.lost{s, +a, b, r, e, nz, u, nn}:
      St.FactS.lost{s, a, b, r, e, nz, unmeant_back(N, Pc.split(N, no), w, a, u, Pc.Live{a, {==}}), nn}
    case St.FactS.lost_b{s, a, +b, r, e, nz, u, nn}:
      St.FactS.lost_b{s, a, b, r, e, nz, unmeant_back(N, Pc.split(N, no), w, b, u, Pc.Live{b, {==}}), nn}

def factws_shut(-N: Mg.Names, +no: St.NamesOk<N>, +ds: List<&2, Bk.Def>, -w: Mg.Rows, -a: Lf.Leaf<S.Weak>, p: Ar.All<S.Weak, h => St.FactW<N, ds, w, h>, a>) -> Ar.All<S.Weak, h => St.FactW<Sn.Shuts(N), Se.Sealed(ds), w, h>, a>:
  match p:
    case Ar.All.leaf{+x, px, e}:
      Ar.All.leaf{x, factw_shut(N, no, ds, w, x, px), e}
    case Ar.All.node{+xs, +ys, l1, l2, e}:
      Ar.All.node{xs, ys, factws_shut(N, no, ds, w, xs, l1), factws_shut(N, no, ds, w, ys, l2), e}

def factss_shut(-N: Mg.Names, +no: St.NamesOk<N>, +ds: List<&2, Bk.Def>, -w: Mg.Rows, -a: Lf.Leaf<S.Same>, p: Ar.All<S.Same, h => St.FactS<N, ds, w, h>, a>) -> Ar.All<S.Same, h => St.FactS<Sn.Shuts(N), Se.Sealed(ds), w, h>, a>:
  match p:
    case Ar.All.leaf{+x, px, e}:
      Ar.All.leaf{x, facts_shut(N, no, ds, w, x, px), e}
    case Ar.All.node{+xs, +ys, l1, l2, e}:
      Ar.All.node{xs, ys, factss_shut(N, no, ds, w, xs, l1), factss_shut(N, no, ds, w, ys, l2), e}

def factws_back(-N: Mg.Names, +no: St.NamesOk<N>, +ds: List<&2, Bk.Def>, -w: Mg.Rows, -a: Lf.Leaf<S.Weak>, p: Ar.All<S.Weak, h => St.FactW<Sn.Shuts(N), Se.Sealed(ds), w, h>, a>) -> Ar.All<S.Weak, h => St.FactW<N, ds, w, h>, a>:
  match p:
    case Ar.All.leaf{+x, px, e}:
      Ar.All.leaf{x, factw_back(N, no, ds, w, x, px), e}
    case Ar.All.node{+xs, +ys, l1, l2, e}:
      Ar.All.node{xs, ys, factws_back(N, no, ds, w, xs, l1), factws_back(N, no, ds, w, ys, l2), e}

def factss_back(-N: Mg.Names, +no: St.NamesOk<N>, +ds: List<&2, Bk.Def>, -w: Mg.Rows, -a: Lf.Leaf<S.Same>, p: Ar.All<S.Same, h => St.FactS<Sn.Shuts(N), Se.Sealed(ds), w, h>, a>) -> Ar.All<S.Same, h => St.FactS<N, ds, w, h>, a>:
  match p:
    case Ar.All.leaf{+x, px, e}:
      Ar.All.leaf{x, facts_back(N, no, ds, w, x, px), e}
    case Ar.All.node{+xs, +ys, l1, l2, e}:
      Ar.All.node{xs, ys, factss_back(N, no, ds, w, xs, l1), factss_back(N, no, ds, w, ys, l2), e}
