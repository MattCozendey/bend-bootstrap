import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Theory/proofs/meta_fits.bend as MF
import ../store.bend as S
import ./meaning.bend as Mg
import ./state.bend as St
import ./sealed.bend as Se
import ./seal_names.bend as Sn
import ./heads_typed.bend as Hd
import ./seal_unnames.bend as Sh
import ./sealed_twice.bend as Sw
import ./part_cut.bend as Pc
import ./carry.bend as Ca

# The facts of all defs, as the book with heads has them
# ======================================================
#
# A fact holds of the sealed book and of the book. With heads (Sn.Shuts, Se.Sealed) it is the same fact: the sealed book
# sealed again is the sealed book, and what holds of the sealed book holds of the book (Hd)

# a leaf of a cut name is one in the book with heads, and back

def factw_shut(-N: Mg.Names, +no: St.NamesOk<N>, +ds: List<&2, Bk.Def>, -w: Mg.Rows, -x: S.Weak, p: St.FactW<N, ds, w, x>) -> St.FactW<Sn.Shuts(N), Se.Sealed(ds), w, x>:
  match p:
    case St.FactW.none{_}:
      p
    case St.FactW.is{s, +t, +r, e, nz, +T, +R, pt, pr, +q, _, tr, nn}:
      St.FactW.is{s, t, r, e, nz, T, R, Sn.is_shut(N, no, w, t, T, pt), Sn.is_shut(N, no, w, r, R, pr), (%Equal.sym(List<&2, Bk.Def>, Se.Sealed(Se.Sealed(ds)), Se.Sealed(ds), Sw.sealed_twice(ds)) : MF.Run<_, T, R>; q), q, tr, nn}
    case St.FactW.lost{s, +t, r, e, nz, u, nn}:
      St.FactW.lost{s, t, r, e, nz, Ca.unmeant(N, Sn.Shuts(N), Sn.carried(N, Pc.split(N, no)), w, t, u, Mg.Live{t, {==}}), nn}

def facts_shut(-N: Mg.Names, +no: St.NamesOk<N>, +ds: List<&2, Bk.Def>, -w: Mg.Rows, -x: S.Same, p: St.FactS<N, ds, w, x>) -> St.FactS<Sn.Shuts(N), Se.Sealed(ds), w, x>:
  match p:
    case St.FactS.none{_}:
      p
    case St.FactS.is{s, +a, +b, r, e, nz, +A, +B, pa, pb, +q, _, nn}:
      St.FactS.is{s, a, b, r, e, nz, A, B, Sn.is_shut(N, no, w, a, A, pa), Sn.is_shut(N, no, w, b, B, pb), (%Equal.sym(List<&2, Bk.Def>, Se.Sealed(Se.Sealed(ds)), Se.Sealed(ds), Sw.sealed_twice(ds)) : TD.ConvD<_, A, B>; q), q, nn}
    case St.FactS.lost{s, +a, b, r, e, nz, u, nn}:
      St.FactS.lost{s, a, b, r, e, nz, Ca.unmeant(N, Sn.Shuts(N), Sn.carried(N, Pc.split(N, no)), w, a, u, Mg.Live{a, {==}}), nn}
    case St.FactS.lost_b{s, a, +b, r, e, nz, u, nn}:
      St.FactS.lost_b{s, a, b, r, e, nz, Ca.unmeant(N, Sn.Shuts(N), Sn.carried(N, Pc.split(N, no)), w, b, u, Mg.Live{b, {==}}), nn}

def factw_back(-N: Mg.Names, +no: St.NamesOk<N>, +ds: List<&2, Bk.Def>, -w: Mg.Rows, -x: S.Weak, p: St.FactW<Sn.Shuts(N), Se.Sealed(ds), w, x>) -> St.FactW<N, ds, w, x>:
  match p:
    case St.FactW.none{_}:
      p
    case St.FactW.is{s, +t, +r, e, nz, +T, +R, pt, pr, _, +q2, tr, nn}:
      St.FactW.is{s, t, r, e, nz, T, R, Sh.is_unshut(N, no, w, t, T, pt), Sh.is_unshut(N, no, w, r, R, pr), q2, Hd.run_in(~Hd.Heads, ~Hd.got, Se.Sealed(ds), ds, Se.own_heads(ds), T, R, q2), tr, nn}
    case St.FactW.lost{s, +t, r, e, nz, u, nn}:
      St.FactW.lost{s, t, r, e, nz, Ca.unmeant(Sn.Shuts(N), N, Sh.carried(N, Pc.split(N, no)), w, t, u, Mg.Live{t, {==}}), nn}

def facts_back(-N: Mg.Names, +no: St.NamesOk<N>, +ds: List<&2, Bk.Def>, -w: Mg.Rows, -x: S.Same, p: St.FactS<Sn.Shuts(N), Se.Sealed(ds), w, x>) -> St.FactS<N, ds, w, x>:
  match p:
    case St.FactS.none{_}:
      p
    case St.FactS.is{s, +a, +b, r, e, nz, +A, +B, pa, pb, _, +q2, nn}:
      St.FactS.is{s, a, b, r, e, nz, A, B, Sh.is_unshut(N, no, w, a, A, pa), Sh.is_unshut(N, no, w, b, B, pb), q2, Hd.convs_in(~Hd.Heads, ~Hd.got, Se.Sealed(ds), ds, Se.own_heads(ds), A, B, q2), nn}
    case St.FactS.lost{s, +a, b, r, e, nz, u, nn}:
      St.FactS.lost{s, a, b, r, e, nz, Ca.unmeant(Sn.Shuts(N), N, Sh.carried(N, Pc.split(N, no)), w, a, u, Mg.Live{a, {==}}), nn}
    case St.FactS.lost_b{s, a, +b, r, e, nz, u, nn}:
      St.FactS.lost_b{s, a, b, r, e, nz, Ca.unmeant(Sn.Shuts(N), N, Sh.carried(N, Pc.split(N, no)), w, b, u, Mg.Live{b, {==}}), nn}
