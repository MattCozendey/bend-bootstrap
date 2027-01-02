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

def two_part(+ds: List<&2, Bk.Def>, +ks: Pc.Ks(), +T: Bk.Term, +v: Bk.Term, t: Two<Pf.filled(ds, ks), T, v>) -> Two<D.Defs.keep(ds, ks), T, v>:
  match t:
    case Two{pT, pv}:
      +sub : Pt.Part<Pf.filled(ds, ks), D.Defs.keep(ds, ks)> = Pt.Part.filled{ds, ks, {==}, {==}}
      Two{Pt.typed(Pf.filled(ds, ks), D.Defs.keep(ds, ks), sub, Nil{}, T, Th.Term.T1(), pT), Pt.typed(Pf.filled(ds, ks), D.Defs.keep(ds, ks), sub, Nil{}, v, T, pv)}

def two_first(+ds: List<&2, Bk.Def>, +ks: Pc.Ks(), +i: U32, +hn: {N.fits(32n, List.length(&2, Bk.Def, ds)) == True{} : Bool}, -c: St.Ctx, +ex: {St.Ctx.ds(c) == ds : List<&2, Bk.Def>}, +ed: {St.Ctx.ds(Pd.Cut(c, ks)) == Pf.filled(ds, ks) : List<&2, Bk.Def>},
  +k: Pb.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +hk: {Th.Names.has(ks, k) == True{} : Bool}, +at: {List.get(&2, Bk.Def, ds, U32.to_nat(i)) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, t: I.Told<c, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i)>,
  f: Rc.Asked<ds, ks, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i)> -> I.Told<Pd.Cut(c, ks), Co.Self(U.U(List.length(&2, Bk.Def, ds)), i)>) -> Two<Pf.filled(ds, ks), T, v>:
  match t:
    case I.Told{+j, +ps, +g}:
      +a = asked_at(ds, ks, i, hn, k, T, v, o, at, hk, j, (%ex : St.Placed(_, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i), j); ps), (%ex : I.Good<_, j>; g))
      +e : {U32.to_nat(i) == j : Nat} = self_at(ds, U.U(List.length(&2, Bk.Def, ds)), i, j, N.fits.le(32n, j, List.length(&2, Bk.Def, ds), K.lt.weak(j, List.length(&2, Bk.Def, ds), Lp.good_lt(ds, j, (%ex : I.Good<_, j>; g), ds, {==})), hn), List.length(&2, Bk.Def, ds), {==}, {==}, (%ex : St.Placed(_, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i), j); ps))
      {\{I.Told: +i2 => ps2 => g2 => two_of(Pf.filled(ds, ks), Pf.shift(ds, ks, U32.to_nat(i)), k, T, v, o, Pf.at_filled(ds, ks, U32.to_nat(i), k, T, v, o, hk, at), (%Rc.one_index(Pf.filled(ds, ks), Co.Self(U.U(List.length(&2, Bk.Def, ds)), i), i2, Pf.shift(ds, ks, U32.to_nat(i)), (%ed : St.Placed(_, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i), i2); ps2), Rc.place_cut(ds, U32.to_nat(i), ks, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i), k, T, v, o, hk, at, place_of(ds, ks, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i), U32.to_nat(i), j, e, (%ex : St.Placed(_, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i), j); ps)))) : I.Good<Pf.filled(ds, ks), _>; (%ed : I.Good<_, i2>; g2))); \{}} : @t2: I.Told<Pd.Cut(c, ks), Co.Self(U.U(List.length(&2, Bk.Def, ds)), i)> -> Two<Pf.filled(ds, ks), T, v>}(f(a))

def mine_ran(+ds: List<&2, Bk.Def>, +ks: Pc.Ks(), +hw: Rc.Closed.in(ds, ks), -n: Nat, +k: Pb.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +hk: {Th.Names.has(ks, k) == True{} : Bool}, +at: {List.get(&2, Bk.Def, ds, n) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>},
  q: Lp.Ran<ds, n>, g: I.Good<ds, n>) -> Mine<ds, ks, n, T, v>:
  match q:
    case Lp.Ran{+i, +en, +x, +ex, nb, t}:
      +self = Co.Self(U.U(List.length(&2, Bk.Def, ds)), i)
      +t2 : Co.Ran<x, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i)> = (%ex : Co.Ran<x, Co.Self(U.U(List.length(&2, Bk.Def, _)), i)>; t)
      +xe = Equal.sym(List<&2, Bk.Def>, St.Ctx.ds(x), ds, ex)
      {\{Two: pT => pv => \{Ar.Both: ec => lv => Mine{pT, pv, ec, lv}; \{}}; \{}} : @t3: Two<D.Defs.keep(ds, ks), T, v> -> @l2: Ar.Both<{Th.Term.is_closed(v, 0n) == True{} : Bool}, {Lv.Def.is_live(ds, n, v) == True{} : Bool}> -> Mine<ds, ks, n, T, v>}(two_part(ds, ks, T, v, two_first(ds, ks, i, (%ex : {N.fits(32n, List.length(&2, Bk.Def, _)) == True{} : Bool}; nb), x, ex, {\{Held: x3 => e => (%ex : {St.Ctx.ds(Pd.Cut(x, ks)) == Pf.filled(_, ks) : List<&2, Bk.Def>}; %e : {St.Ctx.ds(Pd.Cut(_, ks)) == Pf.filled(St.Ctx.ds(_), ks) : List<&2, Bk.Def>}; {\{St.Ctx: _ => _ => _ => _ => _ => {==}; \{}} : @x2: St.Ctx -> {St.Ctx.ds(Pd.Cut(x2, ks)) == Pf.filled(St.Ctx.ds(x2), ks) : List<&2, Bk.Def>}}(x3)); \{}} : @h2: Held<x> -> {St.Ctx.ds(Pd.Cut(x, ks)) == Pf.filled(ds, ks) : List<&2, Bk.Def>}}(Held{x, {==}}), k, T, v, o, hk, (%en : {List.get(&2, Bk.Def, ds, _) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}; at), Co.told_ran(x, self, t2), a => Pr.told_cut_ran(x, ks, (%xe : Rc.Closed.in(_, ks); hw), self, (%xe : Rc.Asked<_, ks, Co.Self(U.U(List.length(&2, Bk.Def, ds)), i)>; a), t2))), live_of(ds, n, k, T, v, o, at, g))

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
