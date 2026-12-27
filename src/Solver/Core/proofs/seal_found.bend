import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Theory/proofs/part.bend as Pa
import ../../../Theory/proofs/part_book.bend as Pb
import ../../../Theory/proofs/weak_good.bend as Wg
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../spec.bend as D
import ../laws.bend as L
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ./impl.bend as I
import ./laws.bend as La
import ./heads.bend as He
import ./heads_typed.bend as Hd
import ./hint_part.bend as Hp
import ./part_known.bend as Pn
import ./part_proof.bend as Pp
import ./seal_book.bend as Sb
import ./seal_part.bend as St
import ./seal_small.bend as Sm
import ./sealed.bend as Se
import ./small.bend as Sf

# A part that the core accepted, and other bodies for its opaque defs
# ===================================================================
#
# Each def of the part that is not opaque is good with a head for each opaque def (facts). So the names of the part are
# proven in a book with other bodies for the opaque defs, when the opaque defs are proven there (stays).

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Defs() -> Data:
  List<&2, Bk.Def>

# The sealed book has the same names
# ----------------------------------

def sealed_kept(ds: Defs(), i: Nat, +js: Names()) -> {Pb.kept(Se.Sealed(ds), i, js) == Pb.kept(ds, i, js) : Bool}:
  match ds i:
    case Nil{} _:
      {==}
    case Con{Bk.Def{+k, _, _, True{}}, _} 0n:
      {==}
    case Con{Bk.Def{+k, _, _, False{}}, _} 0n:
      {==}
    case Con{Bk.Def{+k, _, _, True{}}, r} 1n+j:
      sealed_kept(r, j, js)
    case Con{Bk.Def{+k, _, _, False{}}, r} 1n+j:
      sealed_kept(r, j, js)

def sealed_rank(ds: Defs(), i: Nat, +js: Names()) -> {Pb.rank(Se.Sealed(ds), i, js) == Pb.rank(ds, i, js) : Nat}:
  match ds i:
    case Nil{} _:
      {==}
    case Con{Bk.Def{+k, _, _, True{}}, _} 0n:
      {==}
    case Con{Bk.Def{+k, _, _, False{}}, _} 0n:
      {==}
    case Con{Bk.Def{+k, _, _, True{}}, +r} 1n++j:
      Equal.cong(Nat, Nat, x => Pb.rank.if(Th.Names.has(js, k), x), Pb.rank(Se.Sealed(r), j, js), Pb.rank(r, j, js), sealed_rank(r, j, js))
    case Con{Bk.Def{+k, _, _, False{}}, +r} 1n++j:
      Equal.cong(Nat, Nat, x => Pb.rank.if(Th.Names.has(js, k), x), Pb.rank(Se.Sealed(r), j, js), Pb.rank(r, j, js), sealed_rank(r, j, js))

# One def
# -------

# what is good in a sealed part is good in the sealed book
def up(+ds: Defs(), +i: Nat, +js: Names(), +kd: {Pb.kept(ds, i, js) == True{} : Bool}, +r: Nat, +er: {r == Pb.rank(ds, i, js) : Nat}, g: I.Good<Se.Sealed(D.Defs.keep(ds, js)), r>) -> I.Good<Se.Sealed(ds), i>:
  Sf.part_fact(Se.Sealed(ds), i, js, (%Equal.sym(Bool, Pb.kept(Se.Sealed(ds), i, js), Pb.kept(ds, i, js), sealed_kept(ds, i, js)) : {_ == True{} : Bool}; kd),
    (%Equal.sym(Nat, Pb.rank(Se.Sealed(ds), i, js), Pb.rank(ds, i, js), sealed_rank(ds, i, js)) : I.Good<D.Defs.keep(Se.Sealed(ds), js), _>;
     %er : I.Good<D.Defs.keep(Se.Sealed(ds), js), _>;
     %Se.seal_keep(ds, js) : I.Good<_, r>;
     g))

def plain(o: Bool, -bs: Defs(), -j: Nat, -k: Name(), -T: Bk.Term, -v: Bk.Term, +at: {List.get(&2, Bk.Def, bs, j) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, e: {Se.Def.flag(bs, j) == False{} : Bool}) -> {List.get(&2, Bk.Def, bs, j) == Some{Bk.Def{k, T, v, False{}}} : Maybe<&2, Bk.Def>}:
  match o:
    case False{}:
      at
    case True{}:
      K.ft({List.get(&2, Bk.Def, bs, j) == Some{Bk.Def{k, T, v, False{}}} : Maybe<&2, Bk.Def>}, (%at : {Se.Got.flag(_) == False{} : Bool}; e))

def both(+bs: Defs(), +j: Nat, +ks: Names(), +kb: {Pb.kept(bs, j, ks) == True{} : Bool}, +closed: {Sl.Defs.within(D.Defs.keep(bs, ks), ks) == True{} : Bool}, +e: {Se.Def.flag(bs, j) == False{} : Bool}, +f: L.Found<bs, j>, g: I.Good<bs, j>) -> I.Good<Se.Sealed(D.Defs.keep(bs, ks)), Pb.rank(bs, j, ks)>:
  match g:
    case I.Good{k, +T, +v, +o, +at, _, _, _, _, _}:
      +n = He.Name.at(List.get(&2, Bk.Def, bs, j))
      +en = {Equal.cong(Maybe<&2, Bk.Def>, Name(), m => He.Name.at(m), Some{Bk.Def{k, T, v, o}}, List.get(&2, Bk.Def, bs, j), Equal.sym(Maybe<&2, Bk.Def>, List.get(&2, Bk.Def, bs, j), Some{Bk.Def{k, T, v, o}}, at)) : {k == n : Name()}}
      +at2 : {List.get(&2, Bk.Def, bs, j) == Some{Bk.Def{n, T, v, False{}}} : Maybe<&2, Bk.Def>} = plain(o, bs, j, n, T, v, (%en : {List.get(&2, Bk.Def, bs, j) == Some{Bk.Def{_, T, v, o}} : Maybe<&2, Bk.Def>}; at), e)
      St.sealed_good(bs, j, ks, closed, n, T, v, Pn.kept_named(bs, j, ks, Bk.Def{n, T, v, False{}}, at2, kb), at2, Pb.rank(bs, j, ks),
        (%Pn.get_sub(bs, j, ks, kb) : {_ == Some{Bk.Def{n, T, v, False{}}} : Maybe<&2, Bk.Def>}; at2),
        Pn.part_good(bs, j, ks, kb, closed, f, La.found_fact(bs, j, f)), f)

def good_sealed(+ds: Defs(), +i: Nat, ef: {Se.Def.flag(ds, i) == False{} : Bool}, x: Sp.Known<ds, i>) -> I.Good<Se.Sealed(ds), i>:
  match x:
    case Sp.Known{+bs, +j, +ks, +js, +f, +kb, +kd, +er, _, +closed, Se.Seal.opaque{e}}:
      K.ft(I.Good<Se.Sealed(ds), i>, (%e : {_ == False{} : Bool}; ef))
    case Sp.Known{+bs, +j, +ks, +js, +f, +kb, +kd, +er, _, +closed, Se.Seal.both{+e, +h}}:
      up(ds, i, js, kd, Pb.rank(bs, j, ks), er, He.fact(Se.Sealed(D.Defs.keep(bs, ks)), Se.Sealed(D.Defs.keep(ds, js)), h, Pb.rank(bs, j, ks), both(bs, j, ks, kb, closed, e, f, La.found_fact(bs, j, f))))
    case Sp.Known{+bs, +j, +ks, +js, +f, +kb, +kd, +er, _, +closed, Se.Seal.whole{+h}}:
      up(ds, i, js, kd, Pb.rank(bs, j, ks), er, He.fact(D.Defs.keep(bs, ks), Se.Sealed(D.Defs.keep(ds, js)), h, Pb.rank(bs, j, ks), Pn.part_good(bs, j, ks, kb, closed, f, La.found_fact(bs, j, f))))

# All defs
# --------

def Opaque.put(o: Bool, k: Name(), ks: Names()) -> Names():
  match o:
    case True{}:
      Con{k, ks}
    case False{}:
      ks

# the names of the opaque defs
def Opaques(ds: Defs()) -> Names():
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{k, _, _, o}, rest}:
      Opaque.put(o, k, Opaques(rest))

def fact(h: Bool, +ds: Defs(), +i: Nat, ef: {Se.Def.flag(ds, i) == False{} : Bool}, x: Sp.Known<ds, i>) -> Hp.Fact(h, Se.Sealed(ds), i):
  match h:
    case True{}:
      Unit{}
    case False{}:
      good_sealed(ds, i, ef, x)

def head(h: Bool, -ds: Defs(), -i: Nat, e: {h == True{} : Bool}) -> Hp.Fact(h, ds, i):
  match h:
    case True{}:
      Unit{}
    case False{}:
      K.ff(I.Good<ds, i>, e)

def facts(+ds: Defs(), rest: Defs(), +hs: Names(), +i: Nat, +e: {Pa.drop(ds, i) == rest : Defs()}, +hw: {Th.Names.within(Opaques(rest), hs) == True{} : Bool}, xs: Sp.Knowns(ds, i, rest)) -> Hp.Facts(Se.Sealed(ds), hs, i, Se.Sealed(rest)):
  match rest xs:
    case Nil{} _:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, True{}}, +r} Sp.And{_, more}:
      Sp.And{head(Th.Names.has(hs, k), Se.Sealed(ds), i, K.and.l(Th.Names.has(hs, k), Th.Names.within(Opaques(r), hs), hw)),
        facts(ds, r, hs, 1n+i, Pa.drop_next(ds, i, Bk.Def{k, T, v, True{}}, r, e), K.and.r(Th.Names.has(hs, k), Th.Names.within(Opaques(r), hs), hw), more)}
    case Con{Bk.Def{+k, +T, +v, False{}}, +r} Sp.And{x, more}:
      Sp.And{fact(Th.Names.has(hs, k), ds, i, Equal.cong(Maybe<&2, Bk.Def>, Bool, m => Se.Got.flag(m), List.get(&2, Bk.Def, ds, i), Some{Bk.Def{k, T, v, False{}}}, Pp.drop_get(ds, i, Bk.Def{k, T, v, False{}}, r, e)), x),
        facts(ds, r, hs, 1n+i, Pa.drop_next(ds, i, Bk.Def{k, T, v, False{}}, r, e), hw, more)}

# each name of the part is proven in the book es, when the opaque defs of the part are
def stays(+ds: Defs(), +es: Defs(), +ks: Names(), +k: Name(), +hk: Hp.Has(ks, k), +hn: Hp.Has(Sl.Defs.names(es), k), +rs: L.Defs.Resealed(ds, es), g: Sp.Piece<ks, D.Defs.keep(ds, ks)>, p: Sl.Goals.Proven(es, Opaques(D.Defs.keep(ds, ks)))) -> D.Proven<es, k>:
  match g:
    case Sp.Piece{_, all}:
      +P = D.Defs.keep(ds, ks)
      Hp.proven(es, ks, Se.Sealed(P), Opaques(P), Sb.heads(P, D.Defs.keep(es, ks), Sm.kept(ds, es, ks, rs)),
        facts(P, P, Opaques(P), 0n, Pa.drop_zero(P), Pb.within_self(Opaques(P)), all), k, hk, hn, p)
