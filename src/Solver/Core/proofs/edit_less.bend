import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Shared/proofs/kit.bend as K
import ../../../Compiler/Names/proof.bend as Np
import ../../spec.bend as D
import ../rest.bend as Y
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ../edit.bend as E
import ./part_piece.bend as Pi
import ./edit_refs.bend as R
import ./edit_left.bend as Lf
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/bools.bend as Bo
import ./terms.bend as Te

# Less of a book
# ==============
#
# What stays of the names ks when the names gone went.

def Defs() -> Data:
  List<&2, Bk.Def>

type Stays<-ks: R.Names(), -gone: Lf.Gone(), -k: R.Name()> is Data:
  Stays{h: K.Yes(Th.Names.has(ks, k)), g: K.No(Y.Marks.has(k, gone))}

def stays_more(+j: R.Name(), +more: R.Names(), -gone: Lf.Gone(), +k: R.Name(), x: Stays<more, gone, k>) -> Stays<Con{j, more}, gone, k>:
  match x:
    case Stays{h, g}:
      Stays{(%Equal.sym(Bool, Th.Names.has(more, k), True{}, h) : K.Yes(Bool.or(Sd.Name.is_eq(j, k), _)); K.or.t(Sd.Name.is_eq(j, k))), g}

# a name of the rest is one of ks that did not go
def out_in(ks: R.Names(), +gone: Lf.Gone(), +k: R.Name(), h: K.Yes(Th.Names.has(E.Names.out(ks, gone), k))) -> Stays<ks, gone, k>:
  match ks:
    case Nil{}:
      K.ff(Stays<ks, gone, k>, h)
    case Con{+j, +more}:
      By.bool.of(Y.Marks.has(j, gone), m => @h3: K.Yes(Th.Names.has(E.Names.out.if(m, j, E.Names.out(more, gone)), k)) -> Stays<Con{j, more}, gone, k>, em => h3 => stays_more(j, more, gone, k, out_in(more, gone, k, h3)), em => h3 => By.bool.of(Sd.Name.is_eq(j, k), b => @h2: K.Yes(Bool.or(b, Th.Names.has(E.Names.out(more, gone), k))) -> Stays<Con{j, more}, gone, k>, +eb => h2 => Stays{ (%Equal.sym(Bool, Sd.Name.is_eq(j, k), True{}, eb) : K.Yes(Bool.or(_, Th.Names.has(more, k))); {==}), (%Np.name.eq(j, k, eb) : K.No(Y.Marks.has(_, gone)); em)}, eb => h2 => stays_more(j, more, gone, k, out_in(more, gone, k, h2)))(h3))(h)

def out_kept(-ks: R.Names(), -gone: Lf.Gone(), -k: R.Name(), x: Stays<ks, gone, k>) -> K.Yes(Th.Names.has(ks, k)):
  match x:
    case Stays{h, _}:
      h

def less_step(b: Bool, m: Bool, +ks: R.Names(), +gone: Lf.Gone(), +k: R.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, -a: Defs(), -r: Defs(), eb: {Th.Names.has(ks, k) == b : Bool}, +em: {Th.Names.has(E.Names.out(ks, gone), k) == m : Bool},
  ih: {D.Defs.keep(a, E.Names.out(ks, gone)) == r : Defs()}) -> {D.Defs.keep(D.Defs.keep.if(b, Bk.Def{k, T, v, o}, a), E.Names.out(ks, gone)) == D.Defs.keep.if(m, Bk.Def{k, T, v, o}, r) : Defs()}:
  match b m:
    case True{} True{}:
      %Equal.sym(Bool, Th.Names.has(E.Names.out(ks, gone), k), b, em) : {D.Defs.keep.if(_, Bk.Def{k, T, v, o}, D.Defs.keep(a, E.Names.out(ks, gone))) == Con{Bk.Def{k, T, v, o}, r} : Defs()}
      Equal.cong(Defs(), Defs(), x => Con{Bk.Def{k, T, v, o}, x}, D.Defs.keep(a, E.Names.out(ks, gone)), r, ih)
    case True{} False{}:
      %Equal.sym(Bool, Th.Names.has(E.Names.out(ks, gone), k), m, em) : {D.Defs.keep.if(_, Bk.Def{k, T, v, o}, D.Defs.keep(a, E.Names.out(ks, gone))) == r : Defs()}
      ih
    case False{} True{}:
      K.ff({D.Defs.keep(a, E.Names.out(ks, gone)) == Con{Bk.Def{k, T, v, o}, r} : Defs()}, (%eb : {_ == m : Bool}; out_kept(ks, gone, k, out_in(ks, gone, k, em))))
    case False{} False{}:
      ih

# the defs that stay of the kept ones
def keep_less(bs: Defs(), +ks: R.Names(), +gone: Lf.Gone()) -> {D.Defs.keep(D.Defs.keep(bs, ks), E.Names.out(ks, gone)) == D.Defs.keep(bs, E.Names.out(ks, gone)) : Defs()}:
  match bs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      less_step(Th.Names.has(ks, k), Th.Names.has(E.Names.out(ks, gone), k), ks, gone, k, T, v, o, D.Defs.keep(rest, ks), D.Defs.keep(rest, E.Names.out(ks, gone)), {==}, {==}, keep_less(rest, ks, gone))

def clean_pair(+k: R.Name(), +T: Bk.Term, +v: Bk.Term, -o: Bool, +gone: Lf.Gone(), +ks: R.Names(), hk: K.No(Y.Marks.has(k, gone)), x: Lf.Stay<gone, Bk.Def{k, T, v, o}, Lf.Clean(gone, Bk.Def{k, T, v, o})>, wT: R.Within(T, ks), wv: R.Within(v, ks)) ->
  Sp.And<R.Within(T, E.Names.out(ks, gone)), R.Within(v, E.Names.out(ks, gone))>:
  match x:
    case Lf.Stay.out{e}:
      K.ff(Sp.And<R.Within(T, E.Names.out(ks, gone)), R.Within(v, E.Names.out(ks, gone))>, (%hk : K.Yes(_); e))
    case Lf.Stay.in{+q}:
      +h = K.or.r(Y.Marks.has(k, gone), Bool.or(E.Term.hits(T, gone), E.Term.hits(v, gone)), q)
      Sp.And{R.within_rest(T, ks, gone, wT, K.or.l(E.Term.hits(T, gone), E.Term.hits(v, gone), h)), R.within_rest(v, ks, gone, wv, K.or.r(E.Term.hits(T, gone), E.Term.hits(v, gone), h))}

def stays_not(-ks: R.Names(), -gone: Lf.Gone(), -k: R.Name(), x: Stays<ks, gone, k>) -> K.No(Y.Marks.has(k, gone)):
  match x:
    case Stays{_, g}:
      g

# what stays names only what stays
def less_within(ds: Defs(), +ks: R.Names(), +gone: Lf.Gone(), +w: K.Yes(Sl.Defs.within(ds, ks)), x: Sp.Every(Bk.Def, ds, d => Lf.Stay<gone, d, Lf.Clean(gone, d)>)) -> K.Yes(Sl.Defs.within(D.Defs.keep(ds, E.Names.out(ks, gone)), E.Names.out(ks, gone))):
  match ds x:
    case Nil{} _:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest} Sp.And{a, +b}:
      +t2 = less_within(rest, ks, gone, K.and.r(Te.and.within(T, ks, v), Sl.Defs.within(rest, ks), w), b)
      +t1 = E.Names.out(ks, gone)
      +l = K.and.l(Te.and.within(T, ks, v), Sl.Defs.within(rest, ks), w)
      By.bool.of(Th.Names.has(t1, k), m => K.Yes(Sl.Defs.within(D.Defs.keep.if(m, Bk.Def{k, T, v, o}, D.Defs.keep(rest, t1)), t1)), em => Pi.three(Sl.Term.within(T, t1), Sl.Term.within(v, t1), Sl.Defs.within(D.Defs.keep(rest, t1), t1), clean_pair(k, T, v, o, gone, ks, stays_not(ks, gone, k, out_in(ks, gone, k, em)), a, K.and.l(Sl.Term.within(T, ks), Sl.Term.within(v, ks), l), K.and.r(Sl.Term.within(T, ks), Sl.Term.within(v, ks), l)), t2), em => t2)
