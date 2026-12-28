import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/part.bend as Pa
import ../../../Theory/proofs/part_book.bend as Pb
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/Names/proof.bend as Np
import ../../spec.bend as D
import ../../Core/solver_laws.bend as Sl
import ../../Core/solver_spec.bend as Sp
import ../../Core/proofs/laws.bend as La
import ../../Core/proofs/part_proof.bend as Pp
import ../../Core/proofs/part_known.bend as Pn
import ../../Core/proofs/hint_part.bend as Hp
import ../../Core/proofs/ones_known.bend as Ok

# A def that the core is known to accept is proven in each closed part that has its name
# =====================================================================================

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Defs() -> Data:
  List<&2, Bk.Def>

# the def is good in the part at its rank there, so its name is proven in the part
def proven(+ds: Defs(), +i: Nat, +k: Name(), +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +en: {n == k : Name()}, +at: {List.get(&2, Bk.Def, ds, i) == Some{Bk.Def{n, T, v, o}} : Maybe<&2, Bk.Def>},
  x: Sp.Known<ds, i>, +cs: Names(), hk: {Th.Names.has(cs, k) == True{} : Bool}, +hw: {Sl.Defs.within(D.Defs.keep(ds, cs), cs) == True{} : Bool}) -> D.Proven<D.Defs.keep(ds, cs), k>:
  +ek = Ok.kept_name(ds, i, cs, k, Bk.Def{n, T, v, o}, en, at, hk)
  +part = D.Defs.keep(ds, cs)
  +r = Pb.rank(ds, i, cs)
  Hp.of_at(part, r, k, n, T, v, o,
    (%Pn.get_sub(ds, i, cs, ek) : {_ == Some{Bk.Def{n, T, v, o}} : Maybe<&2, Bk.Def>}; at), en,
    La.good_of(part, r, Hp.of_known(part, r, Pn.known_into(ds, i, cs, ek, hw, x))))

# the same from the knowns of the names ks: at the first def of the name k
def walk_if(b: Bool, +ds: Defs(), +i: Nat, +ks: Names(), +k: Name(), +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +r: Defs(),
  +e: {Pa.drop(ds, i) == Con{Bk.Def{n, T, v, o}, r} : Defs()}, +eb: {Sd.Name.is_eq(n, k) == b : Bool}, +hks: {Th.Names.has(ks, k) == True{} : Bool},
  m: {Maybe.is_some(&1, Bk.Def, Ev.Book.get.if(b, Bk.Def{n, T, v, o}, Ev.Book.get(r, k))) == True{} : Bool}, x: Sp.Known.if(Th.Names.has(ks, n), ds, i),
  +cs: Names(), +hk: {Th.Names.has(cs, k) == True{} : Bool}, +hw: {Sl.Defs.within(D.Defs.keep(ds, cs), cs) == True{} : Bool},
  go: {Maybe.is_some(&1, Bk.Def, Ev.Book.get(r, k)) == True{} : Bool} -> D.Proven<D.Defs.keep(ds, cs), k>) -> D.Proven<D.Defs.keep(ds, cs), k>:
  match b:
    case True{}:
      +en : {n == k : Name()} = Np.name.eq(n, k, eb)
      +kn : Sp.Known.if(True{}, ds, i) = (%hks : Sp.Known.if(_, ds, i); %en : Sp.Known.if(Th.Names.has(ks, _), ds, i); x)
      proven(ds, i, k, n, T, v, o, en, Pp.drop_get(ds, i, Bk.Def{n, T, v, o}, r, e), kn, cs, hk, hw)
    case False{}:
      go(m)

def walk(+ds: Defs(), rest: Defs(), +i: Nat, +ks: Names(), +k: Name(), +e: {Pa.drop(ds, i) == rest : Defs()}, +hks: {Th.Names.has(ks, k) == True{} : Bool},
  m: {Maybe.is_some(&1, Bk.Def, Ev.Book.get(rest, k)) == True{} : Bool}, xs: Sp.KnownsIn(ds, ks, i, rest),
  +cs: Names(), +hk: {Th.Names.has(cs, k) == True{} : Bool}, +hw: {Sl.Defs.within(D.Defs.keep(ds, cs), cs) == True{} : Bool}) -> D.Proven<D.Defs.keep(ds, cs), k>:
  match rest xs:
    case Nil{} _:
      K.ff(D.Proven<D.Defs.keep(ds, cs), k>, m)
    case Con{Bk.Def{+n, +T, +v, +o}, +r} Sp.And{x, more}:
      walk_if(Sd.Name.is_eq(n, k), ds, i, ks, k, n, T, v, o, r, e, {==}, hks, m, x, cs, hk, hw,
        a => walk(ds, r, 1n+i, ks, k, Pa.drop_next(ds, i, Bk.Def{n, T, v, o}, r, e), hks, a, more, cs, hk, hw))

def piece_proven(+ds: Defs(), +ks: Names(), +k: Name(), +hks: {Th.Names.has(ks, k) == True{} : Bool}, m: {Maybe.is_some(&1, Bk.Def, Ev.Book.get(ds, k)) == True{} : Bool}, g: Sp.Piece<ks, D.Defs.keep(ds, ks)>,
  +cs: Names(), +hk: {Th.Names.has(cs, k) == True{} : Bool}, +hw: {Sl.Defs.within(D.Defs.keep(ds, cs), cs) == True{} : Bool}) -> D.Proven<D.Defs.keep(ds, cs), k>:
  walk(ds, ds, 0n, ks, k, Pa.drop_zero(ds), hks, m, Pn.knowns(ds, ks, g), cs, hk, hw)
