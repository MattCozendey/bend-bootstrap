import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/shared/wasm/numop.bend as Q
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
import ../../../Compiler/shared/wasm/num.bend as N

# The answer of a check, in a part with a head for each opaque def
# ================================================================
#
# This has both changes: first the part (part_told.bend), then the heads (seal_told.bend).

# The sealed part
# ---------------

# The def
# -------

def ds_both(x: St.Ctx, -ks: Pc.Ks()) -> {St.Ctx.ds(Bo.Both(x, ks)) == Se.Sealed(Pf.filled(St.Ctx.ds(x), ks)) : Sf2.Defs()}:
  match x:
    case St.Ctx{_, _, _, _, _}:
      {==}

def ds_boths(-c: St.Ctx, -ds: Sf2.Defs(), -ks: Pc.Ks(), ex: {St.Ctx.ds(c) == ds : Sf2.Defs()}, h: Pp.Held<c>) -> {St.Ctx.ds(Bo.Both(c, ks)) == Se.Sealed(Pf.filled(ds, ks)) : Sf2.Defs()}:
  match h:
    case Pp.Held{x, e}:
      %ex : {St.Ctx.ds(Bo.Both(c, ks)) == Se.Sealed(Pf.filled(_, ks)) : Sf2.Defs()}
      %e : {St.Ctx.ds(Bo.Both(_, ks)) == Se.Sealed(Pf.filled(St.Ctx.ds(_), ks)) : Sf2.Defs()}
      ds_both(x, ks)

def two_part(+ds: Sf2.Defs(), +ks: Pc.Ks(), +T: Bk.Term, +v: Bk.Term, t: Pp.Two<Se.Sealed(Pf.filled(ds, ks)), T, v>) -> Pp.Two<Se.Sealed(D.Defs.keep(ds, ks)), T, v>:
  %Equal.sym(Sf2.Defs(), Se.Sealed(D.Defs.keep(ds, ks)), D.Defs.keep(Se.Sealed(ds), ks), Se.seal_keep(ds, ks)) : Pp.Two<_, T, v>
  Pp.two_part(Se.Sealed(ds), ks, T, v, (%Sf2.seal_filled(ds, ks) : Pp.Two<_, T, v>; t))

def two_ran(+ds: Sf2.Defs(), +ks: Pc.Ks(), +self: U32, -c: St.Ctx, +ed: {St.Ctx.ds(Bo.Both(c, ks)) == Se.Sealed(Pf.filled(ds, ks)) : Sf2.Defs()}, +n: Nat, pn: St.Placed(ds, self, n), +k: Pb.Name(), +T: Bk.Term, +v: Bk.Term, +hk: {Th.Names.has(ks, k) == True{} : Bool},
  +at: {List.get(&2, Bk.Def, ds, n) == Some{Bk.Def{k, T, v, False{}}} : Maybe<&2, Bk.Def>}, t: I.Told<Bo.Both(c, ks), self>) -> Pp.Two<Se.Sealed(Pf.filled(ds, ks)), T, v>:
  match t:
    case I.Told{+i, ps, g}:
      +F = Pf.filled(ds, ks)
      +j = Pf.shift(ds, ks, n)
      Pp.two_of(Se.Sealed(F), j, k, T, v, False{}, Sb.get_sealed(F, j, Bk.Def{k, T, v, False{}}, Pf.at_filled(ds, ks, n, k, T, v, False{}, hk, at)),
        (%Rc.one_index(Se.Sealed(F), self, i, j, (%ed : St.Placed(_, self, i); ps), Tl.placed(F, self, j, Rc.place_cut(ds, n, ks, self, k, T, v, False{}, hk, at, pn))) : I.Good<Se.Sealed(F), _>; (%ed : I.Good<_, i>; g)))

def two_asked(+ds: Sf2.Defs(), +ks: Pc.Ks(), +i: U32, +hn: {N.fits(32n, List.length(&2, Bk.Def, ds)) == True{} : Bool}, -c: St.Ctx, ed: {St.Ctx.ds(Bo.Both(c, ks)) == Se.Sealed(Pf.filled(ds, ks)) : Sf2.Defs()}, +k: Pb.Name(), +T: Bk.Term, +v: Bk.Term,
  +hk: {Th.Names.has(ks, k) == True{} : Bool}, +at: {List.get(&2, Bk.Def, ds, U32.to_nat(i)) == Some{Bk.Def{k, T, v, False{}}} : Maybe<&2, Bk.Def>}, +j: Nat, +ps: St.Placed(ds, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i), j), +g: I.Good<ds, j>,
  f: Tl.Plain<ds, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i)> -> Rc.Asked<ds, ks, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i)> -> I.Told<Bo.Both(c, ks), Co.Self(U.U(List.length(&2, Bk.Def, ds)), i)>) -> Pp.Two<Se.Sealed(Pf.filled(ds, ks)), T, v>:
  +e : {U32.to_nat(i) == j : Nat} = Pp.self_at(ds, U.U(List.length(&2, Bk.Def, ds)), i, j, N.fits.le(32n, j, List.length(&2, Bk.Def, ds), K.lt.weak(j, List.length(&2, Bk.Def, ds), Lp.good_lt(ds, j, g, ds, {==})), hn), List.length(&2, Bk.Def, ds), {==}, {==}, ps)
  +pi : St.Placed(ds, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i), U32.to_nat(i)) = Pp.place_of(ds, ks, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i), U32.to_nat(i), j, e, ps)
  two_ran(ds, ks, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i), c, ed, U32.to_nat(i), pi, k, T, v, hk, at, f(Tl.Plain{U32.to_nat(i), k, T, v, pi, at}, Pp.asked_at(ds, ks, i, hn, k, T, v, False{}, at, hk, j, ps, g)))

def two_first(+ds: Sf2.Defs(), +ks: Pc.Ks(), +i: U32, +hn: {N.fits(32n, List.length(&2, Bk.Def, ds)) == True{} : Bool}, -c: St.Ctx, +ex: {St.Ctx.ds(c) == ds : Sf2.Defs()}, ed: {St.Ctx.ds(Bo.Both(c, ks)) == Se.Sealed(Pf.filled(ds, ks)) : Sf2.Defs()},
  +k: Pb.Name(), +T: Bk.Term, +v: Bk.Term, +hk: {Th.Names.has(ks, k) == True{} : Bool}, +at: {List.get(&2, Bk.Def, ds, U32.to_nat(i)) == Some{Bk.Def{k, T, v, False{}}} : Maybe<&2, Bk.Def>}, t: I.Told<c, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i)>,
  f: Tl.Plain<ds, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i)> -> Rc.Asked<ds, ks, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i)> -> I.Told<Bo.Both(c, ks), Co.Self(U.U(List.length(&2, Bk.Def, ds)), i)>) -> Pp.Two<Se.Sealed(Pf.filled(ds, ks)), T, v>:
  match t:
    case I.Told{+j, ps, g}:
      two_asked(ds, ks, i, hn, c, ed, k, T, v, hk, at, j, (%ex : St.Placed(_, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i), j); ps), (%ex : I.Good<_, j>; g), f)

# a def that is not opaque is typed in the part with heads
def two_found(+ds: Sf2.Defs(), +ks: Pc.Ks(), +hw: Rc.Closed.in(ds, ks), -n: Nat, +k: Pb.Name(), +T: Bk.Term, +v: Bk.Term, +hk: {Th.Names.has(ks, k) == True{} : Bool}, +at: {List.get(&2, Bk.Def, ds, n) == Some{Bk.Def{k, T, v, False{}}} : Maybe<&2, Bk.Def>},
  q: Lp.Ran<ds, n>) -> Pp.Two<Se.Sealed(D.Defs.keep(ds, ks)), T, v>:
  match q:
    case Lp.Ran{+i, +en, +x, +ex, nb, t}:
      +self = Co.Self(U.U(List.length(&2, Bk.Def, ds)), i)
      +t2 : Co.Ran<x, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i)> = (%ex : Co.Ran<x, Co.Self(U.U(List.length(&2, Bk.Def, _)), i)>; t)
      +xe = Equal.sym(Sf2.Defs(), St.Ctx.ds(x), ds, ex)
      two_part(ds, ks, T, v,
        two_first(ds, ks, i, (%ex : {N.fits(32n, List.length(&2, Bk.Def, _)) == True{} : Bool}; nb), x, ex, ds_boths(x, ds, ks, ex, Pp.Held{x, {==}}), k, T, v, hk,
          (%en : {List.get(&2, Bk.Def, ds, _) == Some{Bk.Def{k, T, v, False{}}} : Maybe<&2, Bk.Def>}; at), Co.told_ran(x, self, t2),
          a => b => Pr.told_both_ran(x, ks, (%xe : Rc.Closed.in(_, ks); hw), self, (%xe : Tl.Plain<_, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i)>; a), (%xe : Rc.Asked<_, ks, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i)>; b), t2)))

def Got.name(m: Maybe<&2, Bk.Def>) -> Pb.Name():
  match m:
    case Some{Bk.Def{k, _, _, _}}:
      k
    case None{}:
      Nil{}

# what is good, and typed behind the heads, is good behind the heads
def good_two(+X: Sf2.Defs(), +r: Nat, +k: Pb.Name(), +T: Bk.Term, +v: Bk.Term, +at: {List.get(&2, Bk.Def, X, r) == Some{Bk.Def{k, T, v, False{}}} : Maybe<&2, Bk.Def>}, t: Pp.Two<Se.Sealed(X), T, v>, l: Ar.Both<{Th.Term.is_closed(v, 0n) == True{} : Bool}, {Lv.Def.is_live(X, r, v) == True{} : Bool}>, g: I.Good<X, r>) ->
  I.Good<Se.Sealed(X), r>:
  match t l g:
    case Pp.Two{pT, pv} Ar.Both{ec, lv} I.Good{+k1, +T1, +v1, +o1, at1, fi, _, _, _, _}:
      +hd = Se.own_heads(X)
      +ek : {k1 == k : Pb.Name()} = Equal.cong(Maybe<&2, Bk.Def>, Pb.Name(), m => Got.name(m), Some{Bk.Def{k1, T1, v1, o1}}, Some{Bk.Def{k, T, v, False{}}},
        Equal.trans(Maybe<&2, Bk.Def>, Some{Bk.Def{k1, T1, v1, o1}}, List.get(&2, Bk.Def, X, r), Some{Bk.Def{k, T, v, False{}}}, Equal.sym(Maybe<&2, Bk.Def>, List.get(&2, Bk.Def, X, r), Some{Bk.Def{k1, T1, v1, o1}}, at1), at))
      I.Good{k, T, v, False{}, Sb.get_sealed(X, r, Bk.Def{k, T, v, False{}}, at),
        (%Sb.index_sealed(X, k) : {_ == Some{r} : Maybe<&2, Nat>}; %ek : {Lv.Book.index(X, _) == Some{r} : Maybe<&2, Nat>}; fi), pT, pv, ec,
        Equal.trans(Bool, Lv.Def.is_live(Se.Sealed(X), r, v), Lv.Def.is_live(X, r, v), True{}, Hl.is_live(Se.Sealed(X), X, hd, r, v), lv)}

# What the core says 1 of, when it is not opaque, is good in a closed part of the book with a head for each opaque def
def sealed_good(+bs: Sf2.Defs(), +j: Nat, +ks: Pc.Ks(), +closed: Rc.Closed.in(bs, ks), +k: Pb.Name(), +T: Bk.Term, +v: Bk.Term, +hk: {Th.Names.has(ks, k) == True{} : Bool}, +at: {List.get(&2, Bk.Def, bs, j) == Some{Bk.Def{k, T, v, False{}}} : Maybe<&2, Bk.Def>},
  +r: Nat, +at2: {List.get(&2, Bk.Def, D.Defs.keep(bs, ks), r) == Some{Bk.Def{k, T, v, False{}}} : Maybe<&2, Bk.Def>}, +g: I.Good<D.Defs.keep(bs, ks), r>, f: La.Found<bs, j>) -> I.Good<Se.Sealed(D.Defs.keep(bs, ks)), r>:
  good_two(D.Defs.keep(bs, ks), r, k, T, v, at2, two_found(bs, ks, closed, j, k, T, v, hk, at, Lp.found_ran(bs, j, f)), Pp.live_of(D.Defs.keep(bs, ks), r, k, T, v, False{}, at2, g), g)
