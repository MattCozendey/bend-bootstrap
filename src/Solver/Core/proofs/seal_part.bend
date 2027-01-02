import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/sums.bend as U
import ../../../Shared/proofs/numop.bend as Q
import ../store.bend as S
import ../impl.bend as C
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./impl.bend as I
import ./known_terms.bend as Kt
import ./top_nums.bend as T
import ./top_places.bend as Tp
import ./part_cut.bend as Pc
import ./seal_fill.bend as Sf2
import ./both.bend as Bo
import ./part_ran.bend as Pr
import ./part_run.bend as Rc
import ./part_told.bend as Pd
import ./read_named.bend as Rn
import ./seal_names.bend as Sn
import ./seal_book.bend as Sb
import ./sealed.bend as Se
import ./seal_told.bend as Tl
import ./part_proof.bend as Pp
import ./laws.bend as Lp
import ./top_core.bend as Co
import ../laws.bend as La
import ../../spec.bend as D
import ./heads.bend as He
import ./heads_typed.bend as Hd
import ./heads_live.bend as Hl
import ../../../Theory/proofs/part_fill.bend as Pf
import ../../../Theory/proofs/part_book.bend as Pb
import ../../../Shared/proofs/num.bend as N
import ./live_theory.bend as Liv

# The answer of a check, in a part with a head for each opaque def
# ================================================================
#
# This has both changes: first the part (part_told.bend), then the heads (seal_told.bend).

# The sealed part
# ---------------

# The def
# -------

def two_asked(+ds: Sf2.Defs(), +ks: Pc.Ks(), +i: U32, +hn: K.Yes(N.fits(32n, List.length(&2, Bk.Def, ds))), -c: St.Ctx, +ed: {St.Ctx.ds(Bo.Both(c, ks)) == Se.Sealed(Pf.filled(ds, ks)) : Sf2.Defs()}, +k: Pb.Name(), +T: Bk.Term, +v: Bk.Term,
  +hk: K.Yes(Th.Names.has(ks, k)), +at: {List.get(&2, Bk.Def, ds, U32.to_nat(i)) == Some{Bk.Def{k, T, v, False{}}} : Maybe<&2, Bk.Def>}, +j: Nat, +ps: St.Placed(ds, Co.Self.U(ds, i), j), +g: I.Good<ds, j>,
  f: Tl.Plain<ds, Co.Self.U(ds, i)> -> Rc.Asked<ds, ks, Co.Self.U(ds, i)> -> I.Told<Bo.Both(c, ks), Co.Self.U(ds, i)>) -> Pp.Two<Se.Sealed(Pf.filled(ds, ks)), T, v>:
  +t1 = Co.Self.U(ds, i)
  +e : {U32.to_nat(i) == j : Nat} = Pp.self_at(ds, U.U(List.length(&2, Bk.Def, ds)), i, j, N.fits.le(32n, j, List.length(&2, Bk.Def, ds), K.lt.weak(j, List.length(&2, Bk.Def, ds), Lp.good_lt(ds, j, g, ds, {==})), hn), List.length(&2, Bk.Def, ds), {==}, {==}, ps)
  +pi : St.Placed(ds, t1, U32.to_nat(i)) = Pp.place_of(ds, ks, t1, U32.to_nat(i), j, e, ps)
  {\{I.Told: +i2 => ps2 => g2 => (+F = Pf.filled(ds, ks); +j2 = Pf.shift(ds, ks, U32.to_nat(i)); Pp.two_of(Se.Sealed(F), j2, k, T, v, False{}, Sb.get_sealed(F, j2, Bk.Def{k, T, v, False{}}, Pf.at_filled(ds, ks, U32.to_nat(i), k, T, v, False{}, hk, at)), (%Rc.one_index(Se.Sealed(F), t1, i2, j2, (%ed : St.Placed(_, t1, i2); ps2), Tl.placed(F, t1, j2, Rc.place_cut(ds, U32.to_nat(i), ks, t1, k, T, v, False{}, hk, at, pi))) : I.Good<Se.Sealed(F), _>; (%ed : I.Good<_, i2>; g2)))); \{}} : @t2: I.Told<Bo.Both(c, ks), t1> -> Pp.Two<Se.Sealed(Pf.filled(ds, ks)), T, v>}(f(Tl.Plain{U32.to_nat(i), k, T, v, pi, at}, Pp.asked_at(ds, ks, i, hn, k, T, v, False{}, at, hk, j, ps, g)))

# a def that is not opaque is typed in the part with heads
def two_found(+ds: Sf2.Defs(), +ks: Pc.Ks(), +hw: Rc.Closed.in(ds, ks), -n: Nat, +k: Pb.Name(), +T: Bk.Term, +v: Bk.Term, +hk: K.Yes(Th.Names.has(ks, k)), +at: {List.get(&2, Bk.Def, ds, n) == Some{Bk.Def{k, T, v, False{}}} : Maybe<&2, Bk.Def>},
  q: Lp.Ran<ds, n>) -> Pp.Two<Se.Sealed(D.Defs.keep(ds, ks)), T, v>:
  match q:
    case Lp.Ran{+i, +en, +x, +ex, nb, t}:
      +t1 = Co.Self.U(ds, i)
      +self = t1
      +t2 : Co.Ran<x, t1> = (%ex : Co.Ran<x, Co.Self(U.U(List.length(&2, Bk.Def, _)), i)>; t)
      +xe = Equal.sym(Sf2.Defs(), St.Ctx.ds(x), ds, ex)
      %Equal.sym(Sf2.Defs(), Se.Sealed(D.Defs.keep(ds, ks)), D.Defs.keep(Se.Sealed(ds), ks), Se.seal_keep(ds, ks)) : Pp.Two<_, T, v>
      Pp.two_part(Se.Sealed(ds), ks, T, v, (%Sf2.seal_filled(ds, ks) : Pp.Two<_, T, v>; {\{I.Told: +j => ps => g => two_asked(ds, ks, i, (%ex : K.Yes(N.fits(32n, List.length(&2, Bk.Def, _))); nb), x, {\{Pp.Held: x3 => e => (%ex : {St.Ctx.ds(Bo.Both(x, ks)) == Se.Sealed(Pf.filled(_, ks)) : Sf2.Defs()}; %e : {St.Ctx.ds(Bo.Both(_, ks)) == Se.Sealed(Pf.filled(St.Ctx.ds(_), ks)) : Sf2.Defs()}; {\{St.Ctx: _ => _ => _ => _ => _ => {==}; \{}} : @x2: St.Ctx -> {St.Ctx.ds(Bo.Both(x2, ks)) == Se.Sealed(Pf.filled(St.Ctx.ds(x2), ks)) : Sf2.Defs()}}(x3)); \{}} : @h2: Pp.Held<x> -> {St.Ctx.ds(Bo.Both(x, ks)) == Se.Sealed(Pf.filled(ds, ks)) : Sf2.Defs()}}(Pp.Held{x, {==}}), k, T, v, hk, (%en : {List.get(&2, Bk.Def, ds, _) == Some{Bk.Def{k, T, v, False{}}} : Maybe<&2, Bk.Def>}; at), j, (%ex : St.Placed(_, t1, j); ps), (%ex : I.Good<_, j>; g), a => b => Pr.psealed_plain(x, ks, self, (%xe : Tl.Plain<_, t1>; a), Liv.snd(I.Told<Pd.Cut(x, ks), self>, Pr.PSealed<x, ks, self>, Pr.ran_part(x, ks, (%xe : Rc.Closed.in(_, ks); hw), self, (%xe : Rc.Asked<_, ks, t1>; b), t2)))); \{}} : @t3: I.Told<x, t1> -> Pp.Two<Se.Sealed(Pf.filled(ds, ks)), T, v>}(Co.told_ran(x, self, t2))))

# what is good, and typed behind the heads, is good behind the heads
def good_two(+X: Sf2.Defs(), +r: Nat, +k: Pb.Name(), +T: Bk.Term, +v: Bk.Term, +at: {List.get(&2, Bk.Def, X, r) == Some{Bk.Def{k, T, v, False{}}} : Maybe<&2, Bk.Def>}, t: Pp.Two<Se.Sealed(X), T, v>, l: Ar.Both<K.Yes(Th.Term.is_closed(v, 0n)), K.Yes(Lv.Def.is_live(X, r, v))>, g: I.Good<X, r>) ->
  I.Good<Se.Sealed(X), r>:
  match t l g:
    case Pp.Two{pT, pv} Ar.Both{ec, lv} I.Good{+k1, +T1, +v1, +o1, at1, fi, _, _, _, _}:
      +hd = Se.own_heads(X)
      +ek : {k1 == k : Pb.Name()} = Equal.cong(Maybe<&2, Bk.Def>, Pb.Name(), m => {\{Some: \{Bk.Def: k2 => _ => _ => _ => k2; \{}}; \{None: Nil{}; \{}}} : @m2: Maybe<&2, Bk.Def> -> Pb.Name()}(m), Some{Bk.Def{k1, T1, v1, o1}}, Some{Bk.Def{k, T, v, False{}}},
        (%at1 : {_ == Some{Bk.Def{k, T, v, False{}}} : Maybe<&2, Bk.Def>}; at))
      I.Good{k, T, v, False{}, Sb.get_sealed(X, r, Bk.Def{k, T, v, False{}}, at),
        (%Sb.index_sealed(X, k) : {_ == Some{r} : Maybe<&2, Nat>}; %ek : {Lv.Book.index(X, _) == Some{r} : Maybe<&2, Nat>}; fi), pT, pv, ec,
        (%lv : {Lv.Def.is_live(Se.Sealed(X), r, v) == _ : Bool}; Hl.is_live(Se.Sealed(X), X, hd, r, v))}
