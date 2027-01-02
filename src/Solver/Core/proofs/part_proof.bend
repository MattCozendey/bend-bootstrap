import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Theory/proofs/part_book.bend as Pb
import ../../../Theory/proofs/part_fill.bend as Pf
import ../../../Theory/proofs/part_typed.bend as Pt
import ../../../Theory/proofs/part.bend as Pa
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/sums.bend as U
import ../../spec.bend as D
import ../laws.bend as La
import ../read.bend as R
import ./array.bend as Ar
import ./state.bend as St
import ./impl.bend as I
import ./top_core.bend as Co
import ./laws.bend as Lp
import ./part_cut.bend as Pc
import ./part_run.bend as Rc
import ./part_told.bend as Pd
import ./part_ran.bend as Pr

# The proof of Law.Part
# =====================
#
# The check that answered 1 for a def of the part is also a check of a book that has the defs of the part alone
# (part_told.bend). So this def is typed in the part. The walk of the live terms is the one of the whole book.

# A def of the part
# -----------------

type Mine<-ds: List<&2, Bk.Def>, -ks: Pc.Ks(), -i: Nat, -T: Bk.Term, -v: Bk.Term> is Data:
  Mine{pT: TD.TypedD<D.Defs.keep(ds, ks), Nil{}, T, Th.Term.T1()>, pv: TD.TypedD<D.Defs.keep(ds, ks), Nil{}, v, T>, ec: {Th.Term.is_closed(v, 0n) == True{} : Bool}, lv: {Lv.Def.is_live(ds, i, v) == True{} : Bool}}

def self_at(-ds: List<&2, Bk.Def>, +n: U32, +i: U32, +j: Nat, +hj: {N.fits(32n, j) == True{} : Bool}, +m: Nat, en: {n == U.U(m) : U32}, em: {m == List.length(&2, Bk.Def, ds) : Nat}, +p: St.Placed(ds, Co.Self(n, i), j)) -> {U32.to_nat(i) == j : Nat}:
  Lp.place_index(16777216, R.DEFS(), m, i, j, {==}, hj,
    (%en : {Nat.add(U32.to_nat(U32.sub(R.DEFS(), U32.sub(U32.sub(_, 1), i))), m) == Nat.add(j, St.Whole(16777216, j)) : Nat};
     %Equal.sym(Nat, m, List.length(&2, Bk.Def, ds), em) : {Nat.add(U32.to_nat(U32.sub(R.DEFS(), U32.sub(U32.sub(n, 1), i))), _) == Nat.add(j, St.Whole(16777216, j)) : Nat};
     p))

# the place of the def that the core was asked for
def asked_at(+ds: List<&2, Bk.Def>, +ks: Pc.Ks(), +i: U32, +hn: {N.fits(32n, List.length(&2, Bk.Def, ds)) == True{} : Bool}, -k: Pb.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, at: {List.get(&2, Bk.Def, ds, U32.to_nat(i)) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>},
  hk: {Th.Names.has(ks, k) == True{} : Bool}, +j: Nat, +ps: St.Placed(ds, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i), j), g: I.Good<ds, j>) -> Rc.Asked<ds, ks, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i)>:
  +e : {U32.to_nat(i) == j : Nat} = self_at(ds, U.U(List.length(&2, Bk.Def, ds)), i, j, N.fits.le(32n, j, List.length(&2, Bk.Def, ds), K.lt.weak(j, List.length(&2, Bk.Def, ds), Lp.good_lt(ds, j, g, ds, {==})), hn), List.length(&2, Bk.Def, ds), {==}, {==}, ps)
  Rc.Asked{U32.to_nat(i), k, T, v, o, (%Equal.sym(Nat, U32.to_nat(i), j, e) : St.Placed(ds, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i), _); ps), at, hk}

type Two<-ds: List<&2, Bk.Def>, -T: Bk.Term, -v: Bk.Term> is Data:
  Two{pT: TD.TypedD<ds, Nil{}, T, Th.Term.T1()>, pv: TD.TypedD<ds, Nil{}, v, T>}

def two_of(-ds: List<&2, Bk.Def>, -i: Nat, -k: Pb.Name(), +T: Bk.Term, +v: Bk.Term, -o: Bool, at: {List.get(&2, Bk.Def, ds, i) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, g: I.Good<ds, i>) -> Two<ds, T, v>:
  match g:
    case I.Good{k1, +T1, +v1, o1, at1, _, pT, pv, _, _}:
      +e = Equal.trans(Maybe<&2, Bk.Def>, Some{Bk.Def{k1, T1, v1, o1}}, List.get(&2, Bk.Def, ds, i), Some{Bk.Def{k, T, v, o}}, Equal.sym(Maybe<&2, Bk.Def>, List.get(&2, Bk.Def, ds, i), Some{Bk.Def{k1, T1, v1, o1}}, at1), at)
      %Equal.cong(Maybe<&2, Bk.Def>, Bk.Term, z => Rc.Got.T(z), Some{Bk.Def{k1, T1, v1, o1}}, Some{Bk.Def{k, T, v, o}}, e) : Two<ds, _, v>
      %Equal.cong(Maybe<&2, Bk.Def>, Bk.Term, z => Rc.Got.v(z), Some{Bk.Def{k1, T1, v1, o1}}, Some{Bk.Def{k, T, v, o}}, e) : Two<ds, T1, _>
      Two{pT, pv}

type Held<-c: St.Ctx> is Data:
  Held{x: St.Ctx, e: {x == c : St.Ctx}}

def ds_cut(x: St.Ctx, -ks: Pc.Ks()) -> {St.Ctx.ds(Pd.Cut(x, ks)) == Pf.filled(St.Ctx.ds(x), ks) : List<&2, Bk.Def>}:
  match x:
    case St.Ctx{_, _, _, _, _}:
      {==}

def ds_cuts(-c: St.Ctx, -ds: List<&2, Bk.Def>, -ks: Pc.Ks(), ex: {St.Ctx.ds(c) == ds : List<&2, Bk.Def>}, h: Held<c>) -> {St.Ctx.ds(Pd.Cut(c, ks)) == Pf.filled(ds, ks) : List<&2, Bk.Def>}:
  match h:
    case Held{x, e}:
      %ex : {St.Ctx.ds(Pd.Cut(c, ks)) == Pf.filled(_, ks) : List<&2, Bk.Def>}
      %e : {St.Ctx.ds(Pd.Cut(_, ks)) == Pf.filled(St.Ctx.ds(_), ks) : List<&2, Bk.Def>}
      ds_cut(x, ks)

def two_told(+ds: List<&2, Bk.Def>, +ks: Pc.Ks(), +self: U32, a: Rc.Asked<ds, ks, self>, +n: Nat, pn: St.Placed(ds, self, n), +k: Pb.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +hk: {Th.Names.has(ks, k) == True{} : Bool}, +at: {List.get(&2, Bk.Def, ds, n) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>},
  +i: Nat, ps: St.Placed(Pf.filled(ds, ks), self, i), g: I.Good<Pf.filled(ds, ks), i>) -> Two<Pf.filled(ds, ks), T, v>:
  two_of(Pf.filled(ds, ks), Pf.shift(ds, ks, n), k, T, v, o, Pf.at_filled(ds, ks, n, k, T, v, o, hk, at),
    (%Rc.one_index(Pf.filled(ds, ks), self, i, Pf.shift(ds, ks, n), ps, Rc.place_cut(ds, n, ks, self, k, T, v, o, hk, at, pn)) : I.Good<Pf.filled(ds, ks), _>; g))

def two_ran(+ds: List<&2, Bk.Def>, +ks: Pc.Ks(), +self: U32, -c: St.Ctx, +ed: {St.Ctx.ds(Pd.Cut(c, ks)) == Pf.filled(ds, ks) : List<&2, Bk.Def>}, +a: Rc.Asked<ds, ks, self>, +n: Nat, pn: St.Placed(ds, self, n), +k: Pb.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +hk: {Th.Names.has(ks, k) == True{} : Bool},
  +at: {List.get(&2, Bk.Def, ds, n) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, t: I.Told<Pd.Cut(c, ks), self>) -> Two<Pf.filled(ds, ks), T, v>:
  match t:
    case I.Told{+i, ps, g}:
      two_told(ds, ks, self, a, n, pn, k, T, v, o, hk, at, i, (%ed : St.Placed(_, self, i); ps), (%ed : I.Good<_, i>; g))

def live_of(-ds: List<&2, Bk.Def>, -i: Nat, -k: Pb.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, at: {List.get(&2, Bk.Def, ds, i) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, g: I.Good<ds, i>)
  -> Ar.Both<{Th.Term.is_closed(v, 0n) == True{} : Bool}, {Lv.Def.is_live(ds, i, v) == True{} : Bool}>:
  match g:
    case I.Good{k1, +T1, +v1, o1, at1, _, _, _, ec, lv}:
      %Equal.cong(Maybe<&2, Bk.Def>, Bk.Term, z => Rc.Got.v(z), Some{Bk.Def{k1, T1, v1, o1}}, Some{Bk.Def{k, T, v, o}},
          Equal.trans(Maybe<&2, Bk.Def>, Some{Bk.Def{k1, T1, v1, o1}}, List.get(&2, Bk.Def, ds, i), Some{Bk.Def{k, T, v, o}}, Equal.sym(Maybe<&2, Bk.Def>, List.get(&2, Bk.Def, ds, i), Some{Bk.Def{k1, T1, v1, o1}}, at1), at)) :
        Ar.Both<{Th.Term.is_closed(_, 0n) == True{} : Bool}, {Lv.Def.is_live(ds, i, _) == True{} : Bool}>
      Ar.Both{ec, lv}

def place_of(-ds: List<&2, Bk.Def>, -ks: Pc.Ks(), -self: U32, +i: Nat, j: Nat, e: {i == j : Nat}, p: St.Placed(ds, self, j)) -> St.Placed(ds, self, i):
  %Equal.sym(Nat, i, j, e) : St.Placed(ds, self, _)
  p

def mine(-ds: List<&2, Bk.Def>, -ks: Pc.Ks(), -n: Nat, -T: Bk.Term, -v: Bk.Term, t: Two<D.Defs.keep(ds, ks), T, v>, l: Ar.Both<{Th.Term.is_closed(v, 0n) == True{} : Bool}, {Lv.Def.is_live(ds, n, v) == True{} : Bool}>) -> Mine<ds, ks, n, T, v>:
  match t l:
    case Two{pT, pv} Ar.Both{ec, lv}:
      Mine{pT, pv, ec, lv}

def two_part(+ds: List<&2, Bk.Def>, +ks: Pc.Ks(), +T: Bk.Term, +v: Bk.Term, t: Two<Pf.filled(ds, ks), T, v>) -> Two<D.Defs.keep(ds, ks), T, v>:
  match t:
    case Two{pT, pv}:
      +sub : Pt.Part<Pf.filled(ds, ks), D.Defs.keep(ds, ks)> = Pt.Part.filled{ds, ks, {==}, {==}}
      Two{Pt.typed(Pf.filled(ds, ks), D.Defs.keep(ds, ks), sub, Nil{}, T, Th.Term.T1(), pT), Pt.typed(Pf.filled(ds, ks), D.Defs.keep(ds, ks), sub, Nil{}, v, T, pv)}

def two_asked(+ds: List<&2, Bk.Def>, +ks: Pc.Ks(), +i: U32, +hn: {N.fits(32n, List.length(&2, Bk.Def, ds)) == True{} : Bool}, -c: St.Ctx, ed: {St.Ctx.ds(Pd.Cut(c, ks)) == Pf.filled(ds, ks) : List<&2, Bk.Def>}, +k: Pb.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool,
  +hk: {Th.Names.has(ks, k) == True{} : Bool}, +at: {List.get(&2, Bk.Def, ds, U32.to_nat(i)) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, +j: Nat, +ps: St.Placed(ds, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i), j), +g: I.Good<ds, j>,
  f: Rc.Asked<ds, ks, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i)> -> I.Told<Pd.Cut(c, ks), Co.Self(U.U(List.length(&2, Bk.Def, ds)), i)>) -> Two<Pf.filled(ds, ks), T, v>:
  +a = asked_at(ds, ks, i, hn, k, T, v, o, at, hk, j, ps, g)
  +e : {U32.to_nat(i) == j : Nat} = self_at(ds, U.U(List.length(&2, Bk.Def, ds)), i, j, N.fits.le(32n, j, List.length(&2, Bk.Def, ds), K.lt.weak(j, List.length(&2, Bk.Def, ds), Lp.good_lt(ds, j, g, ds, {==})), hn), List.length(&2, Bk.Def, ds), {==}, {==}, ps)
  two_ran(ds, ks, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i), c, ed, a, U32.to_nat(i), place_of(ds, ks, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i), U32.to_nat(i), j, e, ps), k, T, v, o, hk, at, f(a))

def two_first(+ds: List<&2, Bk.Def>, +ks: Pc.Ks(), +i: U32, +hn: {N.fits(32n, List.length(&2, Bk.Def, ds)) == True{} : Bool}, -c: St.Ctx, +ex: {St.Ctx.ds(c) == ds : List<&2, Bk.Def>}, ed: {St.Ctx.ds(Pd.Cut(c, ks)) == Pf.filled(ds, ks) : List<&2, Bk.Def>},
  +k: Pb.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +hk: {Th.Names.has(ks, k) == True{} : Bool}, +at: {List.get(&2, Bk.Def, ds, U32.to_nat(i)) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, t: I.Told<c, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i)>,
  f: Rc.Asked<ds, ks, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i)> -> I.Told<Pd.Cut(c, ks), Co.Self(U.U(List.length(&2, Bk.Def, ds)), i)>) -> Two<Pf.filled(ds, ks), T, v>:
  match t:
    case I.Told{+j, ps, g}:
      two_asked(ds, ks, i, hn, c, ed, k, T, v, o, hk, at, j, (%ex : St.Placed(_, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i), j); ps), (%ex : I.Good<_, j>; g), f)

def mine_ran(+ds: List<&2, Bk.Def>, +ks: Pc.Ks(), +hw: Rc.Closed.in(ds, ks), -n: Nat, +k: Pb.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +hk: {Th.Names.has(ks, k) == True{} : Bool}, +at: {List.get(&2, Bk.Def, ds, n) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>},
  q: Lp.Ran<ds, n>, g: I.Good<ds, n>) -> Mine<ds, ks, n, T, v>:
  match q:
    case Lp.Ran{+i, +en, +x, +ex, nb, t}:
      +self = Co.Self(U.U(List.length(&2, Bk.Def, ds)), i)
      +t2 : Co.Ran<x, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i)> = (%ex : Co.Ran<x, Co.Self(U.U(List.length(&2, Bk.Def, _)), i)>; t)
      +xe = Equal.sym(List<&2, Bk.Def>, St.Ctx.ds(x), ds, ex)
      mine(ds, ks, n, T, v,
        two_part(ds, ks, T, v,
          two_first(ds, ks, i, (%ex : {N.fits(32n, List.length(&2, Bk.Def, _)) == True{} : Bool}; nb), x, ex, ds_cuts(x, ds, ks, ex, Held{x, {==}}), k, T, v, o, hk,
            (%en : {List.get(&2, Bk.Def, ds, _) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}; at), Co.told_ran(x, self, t2),
            a => Pr.told_cut_ran(x, ks, (%xe : Rc.Closed.in(_, ks); hw), self, (%xe : Rc.Asked<_, ks, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i)>; a), t2))),
        live_of(ds, n, k, T, v, o, at, g))

# a def of the part is typed in the part
def mine_found(+ds: List<&2, Bk.Def>, +ks: Pc.Ks(), +hw: Rc.Closed.in(ds, ks), +n: Nat, +k: Pb.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +hk: {Th.Names.has(ks, k) == True{} : Bool}, +at: {List.get(&2, Bk.Def, ds, n) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>},
  f: La.Found<ds, n>) -> Mine<ds, ks, n, T, v>:
  +q = Lp.found_ran(ds, n, f)
  mine_ran(ds, ks, hw, n, k, T, v, o, hk, at, q, Lp.ran_good(ds, n, q))

# All of them
# -----------

def drop_get(ds: List<&2, Bk.Def>, i: Nat, -d: Bk.Def, -r: List<&2, Bk.Def>, e: {Pa.drop(ds, i) == Con{d, r} : List<&2, Bk.Def>}) -> {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}:
  match ds i:
    case Nil{} 0n:
      Pa.no_con({List.get(&2, Bk.Def, ds, 0n) == Some{d} : Maybe<&2, Bk.Def>}, d, r, e)
    case Nil{} 1n+p:
      Pa.no_con({List.get(&2, Bk.Def, ds, 1n+p) == Some{d} : Maybe<&2, Bk.Def>}, d, r, e)
    case Con{+d1, +rest} 0n:
      Equal.cong(List<&2, Bk.Def>, Maybe<&2, Bk.Def>, z => List.get(&2, Bk.Def, z, 0n), ds, Con{d, r}, e)
    case Con{_, rest} 1n+p:
      drop_get(rest, p, d, r, e)
