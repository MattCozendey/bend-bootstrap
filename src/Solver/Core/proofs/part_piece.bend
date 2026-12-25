import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/part.bend as Pa
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../spec.bend as D
import ../laws.bend as L
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ../../../Theory/proofs/part_book.bend as Pb
import ./part_cut.bend as Pc
import ./edit_refs.bend as R
import ./laws.bend as Lp
import ./part_run.bend as Rc
import ./part_law.bend as Pw
import ./part_proof.bend as Pp

# The proof of Law.Piece
# ======================

def mine_in(h: Bool, +ds: List<&2, Bk.Def>, +ks: Pc.Ks(), +hw: Rc.Closed.in(ds, ks), +n: Nat, +k: Pb.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, eh: {Th.Names.has(ks, k) == h : Bool},
  +at: {List.get(&2, Bk.Def, ds, n) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, f: Sp.Found.if(h, ds, n)) -> Pp.Some.mine<h, ds, ks, n, T, v>:
  match h:
    case True{}:
      Pp.In{Pp.mine_found(ds, ks, hw, n, k, T, v, o, eh, at, f)}
    case False{}:
      Pp.Out{{==}}

def typeds_go(+ds: List<&2, Bk.Def>, rest: List<&2, Bk.Def>, +i: Nat, +ks: Pc.Ks(), +e: {Pa.drop(ds, i) == rest : List<&2, Bk.Def>}, +hw: Rc.Closed.in(ds, ks), fs: Sp.Founds.in(ds, ks, i, rest)) -> Pa.Typeds(D.Defs.keep(ds, ks), D.Defs.keep(rest, ks)):
  match rest fs:
    case Nil{} _:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +r} Sp.And{f, fr}:
      Pp.typeds_step(Th.Names.has(ks, k), ds, ks, i, k, T, v, o, D.Defs.keep(r, ks), mine_in(Th.Names.has(ks, k), ds, ks, hw, i, k, T, v, o, {==}, Pp.drop_get(ds, i, Bk.Def{k, T, v, o}, r, e), f),
        typeds_go(ds, r, 1n+i, ks, Pa.drop_next(ds, i, Bk.Def{k, T, v, o}, r, e), hw, fr))

def lives_go(+ds: List<&2, Bk.Def>, rest: List<&2, Bk.Def>, +i: Nat, +ks: Pc.Ks(), +e: {Pa.drop(ds, i) == rest : List<&2, Bk.Def>}, +hw: Rc.Closed.in(ds, ks), fs: Sp.Founds.in(ds, ks, i, rest)) -> Pa.LivesIn(ds, i, rest, ks):
  match rest fs:
    case Nil{} _:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +r} Sp.And{f, fr}:
      (Pp.live_step(Th.Names.has(ks, k), ds, ks, i, T, v, mine_in(Th.Names.has(ks, k), ds, ks, hw, i, k, T, v, o, {==}, Pp.drop_get(ds, i, Bk.Def{k, T, v, o}, r, e), f)),
        lives_go(ds, r, 1n+i, ks, Pa.drop_next(ds, i, Bk.Def{k, T, v, o}, r, e), hw, fr))

def Law.Piece() -> Pw.Law.Piece():
  +ds => +ks => +fs => +hw =>
    Pa.part_good(ds, ks, hw, typeds_go(ds, ds, 0n, ks, Pa.drop_zero(ds), hw, fs), lives_go(ds, ds, 0n, ks, Pa.drop_zero(ds), hw, fs))

# A book that the core accepts, whole
# -----------------------------------

def Defs() -> Data:
  List<&2, Bk.Def>

def three(-a: Bool, -b: Bool, -c: Bool, x: Sp.And<{a == True{} : Bool}, {b == True{} : Bool}>, ec: {c == True{} : Bool}) -> {Bool.and(Bool.and(a, b), c) == True{} : Bool}:
  match x:
    case Sp.And{ea, eb}:
      R.and_both(Bool.and(a, b), c, R.and_both(a, b, ea, eb), ec)

def good_within(rest: Defs(), +ds: Defs(), +ks: R.Names(), +hw: {Th.Names.within(Sl.Defs.names(ds), ks) == True{} : Bool}, -i: Nat, g: D.Defs.Good(ds, i, rest)) -> {Sl.Defs.within(rest, ks) == True{} : Bool}:
  match rest g:
    case Nil{} _:
      {==}
    case Con{Bk.Def{k, +T, +v, o}, +more} Tuple{Tuple{t, _}, gs}:
      three(Sl.Term.within(T, ks), Sl.Term.within(v, ks), Sl.Defs.within(more, ks), R.def_within(ds, ks, hw, k, T, v, o, t), good_within(more, ds, ks, hw, 1n+i, gs))

def twice_step(b: Bool, +ks: R.Names(), +d: Bk.Def, -a: Defs(), ek: {Th.Names.has(ks, L.Def.name(d)) == b : Bool}, ih: {D.Defs.keep(a, ks) == a : Defs()}) -> {D.Defs.keep(D.Defs.keep.if(b, d, a), ks) == D.Defs.keep.if(b, d, a) : Defs()}:
  match b d:
    case True{} Bk.Def{+k, T, v, o}:
      %Equal.sym(Bool, Th.Names.has(ks, k), True{}, ek) : {D.Defs.keep.if(_, Bk.Def{k, T, v, o}, D.Defs.keep(a, ks)) == Con{Bk.Def{k, T, v, o}, a} : Defs()}
      Equal.cong(Defs(), Defs(), x => Con{Bk.Def{k, T, v, o}, x}, D.Defs.keep(a, ks), a, ih)
    case False{} _:
      ih

def keep_twice(bs: Defs(), +ks: R.Names()) -> {D.Defs.keep(D.Defs.keep(bs, ks), ks) == D.Defs.keep(bs, ks) : Defs()}:
  match bs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      twice_step(Th.Names.has(ks, k), ks, Bk.Def{k, T, v, o}, D.Defs.keep(rest, ks), {==}, keep_twice(rest, ks))

def names_step(h: Bool, +ks: R.Names(), +k: R.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, -r: Defs(), eh: {Th.Names.has(ks, k) == h : Bool}, ih: {Th.Names.within(Sl.Defs.names(r), ks) == True{} : Bool}) ->
  {Th.Names.within(Sl.Defs.names(D.Defs.keep.if(h, Bk.Def{k, T, v, o}, r)), ks) == True{} : Bool}:
  match h:
    case True{}:
      R.and_both(Th.Names.has(ks, k), Th.Names.within(Sl.Defs.names(r), ks), eh, ih)
    case False{}:
      ih

def keep_names(bs: Defs(), +ks: R.Names()) -> {Th.Names.within(Sl.Defs.names(D.Defs.keep(bs, ks)), ks) == True{} : Bool}:
  match bs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      names_step(Th.Names.has(ks, k), ks, k, T, v, o, D.Defs.keep(rest, ks), {==}, keep_names(rest, ks))

def one_of(h: Bool, -bs: Defs(), -j: Nat, f: L.Found<bs, j>) -> Sp.Found.if(h, bs, j):
  match h:
    case True{}:
      f
    case False{}:
      Unit{}

def all_of(+bs: Defs(), rest: Defs(), +j: Nat, +ks: R.Names(), +e: {Pa.drop(bs, j) == rest : Defs()}, +fs: L.Founds(bs, List.length(&2, Bk.Def, bs))) -> Sp.Founds.in(bs, ks, j, rest):
  match rest:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +r}:
      Sp.And{one_of(Th.Names.has(ks, k), bs, j, Lp.founds_at(List.length(&2, Bk.Def, bs), bs, fs, j, Lp.get_lt(Bk.Def, bs, j, Bk.Def{k, T, v, o}, Pp.drop_get(bs, j, Bk.Def{k, T, v, o}, r, e)))),
        all_of(bs, r, 1n+j, ks, Pa.drop_next(bs, j, Bk.Def{k, T, v, o}, r, e), fs)}

def own_closed(+f: Defs(), +ks: R.Names(), b: Sigma<D.Defs.Good(D.Defs.keep(f, ks), 0n, D.Defs.keep(f, ks)), _ => L.Defs.Distinct(D.Defs.keep(f, ks))>) -> {Sl.Defs.within(D.Defs.keep(f, ks), ks) == True{} : Bool}:
  match b:
    case Tuple{good, _}:
      good_within(D.Defs.keep(f, ks), D.Defs.keep(f, ks), ks, keep_names(f, ks), 0n, good)

# the defs of the names ks, when the core accepts them as a book
def own(+f: Defs(), +ks: R.Names(), +acc: Sp.Accepted(D.Defs.keep(f, ks))) -> Sp.Piece<ks, D.Defs.keep(f, ks)>:
  +bs = D.Defs.keep(f, ks)
  Sp.Piece{bs, all_of(bs, bs, 0n, ks, Pa.drop_zero(bs), acc), Equal.sym(Defs(), D.Defs.keep(bs, ks), bs, keep_twice(f, ks)),
    (%Equal.sym(Defs(), D.Defs.keep(bs, ks), bs, keep_twice(f, ks)) : {Sl.Defs.within(_, ks) == True{} : Bool}; own_closed(f, ks, Lp.Law.Book()(bs, acc)))}

# the defs of a piece are a good book
def good(+ds: Defs(), +ks: R.Names(), x: Sp.Piece<ks, ds>) -> D.Defs.Good(ds, 0n, ds):
  match x:
    case Sp.Piece{+bs, fs, eq, closed}:
      %Equal.sym(Defs(), ds, D.Defs.keep(bs, ks), eq) : D.Defs.Good(_, 0n, _)
      Law.Piece()(bs, ks, fs, closed)
