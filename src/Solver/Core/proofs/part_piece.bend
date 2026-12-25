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
import ./part_known.bend as Pk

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
