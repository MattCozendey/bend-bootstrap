import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../spec.bend as D
import ../laws.bend as L
import ../rest.bend as Y
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../edit.bend as E
import ./solver_check.bend as Ck
import ./part_piece.bend as Pi
import ./edit_refs.bend as R
import ./edit_left.bend as Lf

# Less of a book
# ==============
#
# What stays of the names ks when the names gone went.

def Defs() -> Data:
  List<&2, Bk.Def>

type Stays<-ks: R.Names(), -gone: Lf.Gone(), -k: R.Name()> is Data:
  Stays{h: {Th.Names.has(ks, k) == True{} : Bool}, g: {Y.Marks.has(k, gone) == False{} : Bool}}

def stays_more(+j: R.Name(), +more: R.Names(), -gone: Lf.Gone(), +k: R.Name(), x: Stays<more, gone, k>) -> Stays<Con{j, more}, gone, k>:
  match x:
    case Stays{h, g}:
      Stays{(%Equal.sym(Bool, Th.Names.has(more, k), True{}, h) : {Bool.or(Sd.Name.is_eq(j, k), _) == True{} : Bool}; K.or.t(Sd.Name.is_eq(j, k))), g}

def out_first(b: Bool, +j: R.Name(), +more: R.Names(), +gone: Lf.Gone(), +k: R.Name(), +eb: {Sd.Name.is_eq(j, k) == b : Bool}, em: {Y.Marks.has(j, gone) == False{} : Bool}, h: {Bool.or(b, Th.Names.has(E.Names.out(more, gone), k)) == True{} : Bool},
  ih: {Th.Names.has(E.Names.out(more, gone), k) == True{} : Bool} -> Stays<more, gone, k>) -> Stays<Con{j, more}, gone, k>:
  match b:
    case True{}:
      Stays{
        (%Equal.sym(Bool, Sd.Name.is_eq(j, k), True{}, eb) : {Bool.or(_, Th.Names.has(more, k)) == True{} : Bool}; {==}),
        (%Np.name.eq(j, k, eb) : {Y.Marks.has(_, gone) == False{} : Bool}; em)}
    case False{}:
      stays_more(j, more, gone, k, ih(h))

def out_look(m: Bool, +j: R.Name(), +more: R.Names(), +gone: Lf.Gone(), +k: R.Name(), em: {Y.Marks.has(j, gone) == m : Bool}, h: {Th.Names.has(E.Names.out.if(m, j, E.Names.out(more, gone)), k) == True{} : Bool},
  ih: {Th.Names.has(E.Names.out(more, gone), k) == True{} : Bool} -> Stays<more, gone, k>) -> Stays<Con{j, more}, gone, k>:
  match m:
    case True{}:
      stays_more(j, more, gone, k, ih(h))
    case False{}:
      out_first(Sd.Name.is_eq(j, k), j, more, gone, k, {==}, em, h, ih)

# a name of the rest is one of ks that did not go
def out_in(ks: R.Names(), +gone: Lf.Gone(), +k: R.Name(), h: {Th.Names.has(E.Names.out(ks, gone), k) == True{} : Bool}) -> Stays<ks, gone, k>:
  match ks:
    case Nil{}:
      K.ff(Stays<Nil{}, gone, k>, h)
    case Con{+j, +more}:
      out_look(Y.Marks.has(j, gone), j, more, gone, k, {==}, h, x => out_in(more, gone, k, x))

def out_kept(-ks: R.Names(), -gone: Lf.Gone(), -k: R.Name(), x: Stays<ks, gone, k>) -> {Th.Names.has(ks, k) == True{} : Bool}:
  match x:
    case Stays{h, _}:
      h

def less_step(b: Bool, m: Bool, +ks: R.Names(), +gone: Lf.Gone(), +k: R.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, -a: Defs(), -r: Defs(), eb: {Th.Names.has(ks, k) == b : Bool}, +em: {Th.Names.has(E.Names.out(ks, gone), k) == m : Bool},
  ih: {D.Defs.keep(a, E.Names.out(ks, gone)) == r : Defs()}) -> {D.Defs.keep(D.Defs.keep.if(b, Bk.Def{k, T, v, o}, a), E.Names.out(ks, gone)) == D.Defs.keep.if(m, Bk.Def{k, T, v, o}, r) : Defs()}:
  match b m:
    case True{} True{}:
      %Equal.sym(Bool, Th.Names.has(E.Names.out(ks, gone), k), True{}, em) : {D.Defs.keep.if(_, Bk.Def{k, T, v, o}, D.Defs.keep(a, E.Names.out(ks, gone))) == Con{Bk.Def{k, T, v, o}, r} : Defs()}
      Equal.cong(Defs(), Defs(), x => Con{Bk.Def{k, T, v, o}, x}, D.Defs.keep(a, E.Names.out(ks, gone)), r, ih)
    case True{} False{}:
      %Equal.sym(Bool, Th.Names.has(E.Names.out(ks, gone), k), False{}, em) : {D.Defs.keep.if(_, Bk.Def{k, T, v, o}, D.Defs.keep(a, E.Names.out(ks, gone))) == r : Defs()}
      ih
    case False{} True{}:
      K.ff({D.Defs.keep(a, E.Names.out(ks, gone)) == Con{Bk.Def{k, T, v, o}, r} : Defs()}, (%eb : {_ == True{} : Bool}; out_kept(ks, gone, k, out_in(ks, gone, k, em))))
    case False{} False{}:
      ih

# the defs that stay of the kept ones
def keep_less(bs: Defs(), +ks: R.Names(), +gone: Lf.Gone()) -> {D.Defs.keep(D.Defs.keep(bs, ks), E.Names.out(ks, gone)) == D.Defs.keep(bs, E.Names.out(ks, gone)) : Defs()}:
  match bs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      less_step(Th.Names.has(ks, k), Th.Names.has(E.Names.out(ks, gone), k), ks, gone, k, T, v, o, D.Defs.keep(rest, ks), D.Defs.keep(rest, E.Names.out(ks, gone)), {==}, {==}, keep_less(rest, ks, gone))

def clean_pair(+k: R.Name(), +T: Bk.Term, +v: Bk.Term, -o: Bool, +gone: Lf.Gone(), +ks: R.Names(), hk: {Y.Marks.has(k, gone) == False{} : Bool}, x: Lf.Stay<gone, Bk.Def{k, T, v, o}, Lf.Clean(gone, Bk.Def{k, T, v, o})>, wT: R.Within(T, ks), wv: R.Within(v, ks)) ->
  Sp.And<R.Within(T, E.Names.out(ks, gone)), R.Within(v, E.Names.out(ks, gone))>:
  match x:
    case Lf.Stay.out{e}:
      K.ff(Sp.And<R.Within(T, E.Names.out(ks, gone)), R.Within(v, E.Names.out(ks, gone))>, (%hk : {_ == True{} : Bool}; e))
    case Lf.Stay.in{+q}:
      +h = R.or_r(Y.Marks.has(k, gone), Bool.or(E.Term.hits(T, gone), E.Term.hits(v, gone)), q)
      Sp.And{R.within_rest(T, ks, gone, wT, R.or_l(E.Term.hits(T, gone), E.Term.hits(v, gone), h)), R.within_rest(v, ks, gone, wv, R.or_r(E.Term.hits(T, gone), E.Term.hits(v, gone), h))}

def stays_not(-ks: R.Names(), -gone: Lf.Gone(), -k: R.Name(), x: Stays<ks, gone, k>) -> {Y.Marks.has(k, gone) == False{} : Bool}:
  match x:
    case Stays{_, g}:
      g

def less_within_step(m: Bool, +ks: R.Names(), +gone: Lf.Gone(), +k: R.Name(), +T: Bk.Term, +v: Bk.Term, -o: Bool, -a: Defs(), em: {Th.Names.has(E.Names.out(ks, gone), k) == m : Bool}, x: Lf.Stay<gone, Bk.Def{k, T, v, o}, Lf.Clean(gone, Bk.Def{k, T, v, o})>,
  wT: R.Within(T, ks), wv: R.Within(v, ks), ih: {Sl.Defs.within(a, E.Names.out(ks, gone)) == True{} : Bool}) -> {Sl.Defs.within(D.Defs.keep.if(m, Bk.Def{k, T, v, o}, a), E.Names.out(ks, gone)) == True{} : Bool}:
  match m:
    case True{}:
      Pi.three(Sl.Term.within(T, E.Names.out(ks, gone)), Sl.Term.within(v, E.Names.out(ks, gone)), Sl.Defs.within(a, E.Names.out(ks, gone)), clean_pair(k, T, v, o, gone, ks, stays_not(ks, gone, k, out_in(ks, gone, k, em)), x, wT, wv), ih)
    case False{}:
      ih

# what stays names only what stays
def less_within(ds: Defs(), +ks: R.Names(), +gone: Lf.Gone(), +w: {Sl.Defs.within(ds, ks) == True{} : Bool}, x: Sp.Every(Bk.Def, ds, d => Lf.Stay<gone, d, Lf.Clean(gone, d)>)) -> {Sl.Defs.within(D.Defs.keep(ds, E.Names.out(ks, gone)), E.Names.out(ks, gone)) == True{} : Bool}:
  match ds x:
    case Nil{} _:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest} Sp.And{a, b}:
      +l = K.and.l(Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)), Sl.Defs.within(rest, ks), w)
      less_within_step(Th.Names.has(E.Names.out(ks, gone), k), ks, gone, k, T, v, o, D.Defs.keep(rest, E.Names.out(ks, gone)), {==}, a, K.and.l(Sl.Term.within(T, ks), Sl.Term.within(v, ks), l), K.and.r(Sl.Term.within(T, ks), Sl.Term.within(v, ks), l),
        less_within(rest, ks, gone, K.and.r(Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)), Sl.Defs.within(rest, ks), w), b))
