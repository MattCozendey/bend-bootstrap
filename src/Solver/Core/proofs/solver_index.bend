import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/proofs/kit.bend as K
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../shelf.bend as Sh
import ../rest.bend as Y
import ./solver_check.bend as Ck
import ./solver_out.bend as O
import ./solver_reach.bend as Re
import ./solver_shelf.bend as Sf
import ../../../Shared/proofs/split.bend as By
import ./terms.bend as Te

# What Index.is_closed tests
# ==========================
#
# The index has the names that each def names. When these are in ks, for each name of ks, the defs of ks name nothing else.

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Defs() -> Data:
  List<&2, Bk.Def>

# what the defs of each name of ls name is in ks
def All(ls: Names(), +xs: Defs(), +ks: Names()) -> Bool:
  match ls:
    case Nil{}:
      True{}
    case Con{+k, rest}:
      Bool.and(Th.Names.within(Y.Refs.list(Re.Spec(xs, k)), ks), All(rest, xs, ks))

def in_list(l: Names(), +ks: Names(), +h: K.Yes(Y.Names.in(l, V.Marks.of(ks)))) -> O.In(l, ks):
  match l:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(Th.Names.has(ks, k), Th.Names.within(rest, ks), (%Ck.marks(ks, k) : K.Yes(_); K.and.l(Y.Marks.has(k, V.Marks.of(ks)), Y.Names.in(rest, V.Marks.of(ks)), h)),
        in_list(rest, ks, K.and.r(Y.Marks.has(k, V.Marks.of(ks)), Y.Names.in(rest, V.Marks.of(ks)), h)))

def all_of(ls: Names(), +x: Sh.Shelf, +ds: Defs(), +sf: Sp.Shelf.For<x, ds>, +ks: Names(), +h: K.Yes(Y.Index.closed(ls, V.Marks.of(ks), Re.Ix.refs(Sh.Shelf.x(x))))) -> K.Yes(All(ls, ds, ks)):
  match ls:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      +s = V.Marks.of(ks)
      +refs = Re.Ix.refs(Sh.Shelf.x(x))
      +a = Y.Refs.are_in(Nm.Trie.get(Names(), k, refs), s)
      K.and.i(Th.Names.within(Y.Refs.list(Re.Spec(ds, k)), ks), All(rest, ds, ks),
        (%Sf.serves(x, ds, sf, k) : O.In(Y.Refs.list(_), ks); {\{Some: l => h2 => in_list(l, ks, h2); \{None: h2 => {==}; \{}}} : @m2: Re.Found() -> @+h2: K.Yes(Y.Refs.are_in(m2, V.Marks.of(ks))) -> O.In(Y.Refs.list(m2), ks)}(Nm.Trie.get(Names(), k, refs), K.and.l(a, Y.Index.closed(rest, s, refs), h))),
        all_of(rest, x, ds, sf, ks, K.and.r(a, Y.Index.closed(rest, s, refs), h)))

def all_rest(ls: Names(), +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +xs: Defs(), +ks: Names(), +h: {All(ls, Con{Bk.Def{n, T, v, o}, xs}, ks) == True{} : Bool}) -> {All(ls, xs, ks) == True{} : Bool}:
  match ls:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      +ds = {Con{Bk.Def{n, T, v, o}, xs} : Defs()}
      +a = Th.Names.within(Y.Refs.list(Re.Spec(ds, k)), ks)
      K.and.i(Th.Names.within(Y.Refs.list(Re.Spec(xs, k)), ks), All(rest, xs, ks), Re.list_rest(Sd.Name.is_eq(n, k), Re.Ns(T, v), Re.Spec(xs, k), ks, K.and.l(a, All(rest, ds, ks), h)),
        all_rest(rest, n, T, v, o, xs, ks, K.and.r(a, All(rest, ds, ks), h)))

def at_if(b: Bool, +j: Name(), +k: Name(), +xs: Defs(), +ks: Names(), -r: Bool, +e: {Sd.Name.is_eq(j, k) == b : Bool}, here: O.In(Y.Refs.list(Re.Spec(xs, j)), ks), hk: {Bool.or(b, r) == True{} : Bool}, go: {r == True{} : Bool} -> O.In(Y.Refs.list(Re.Spec(xs, k)), ks)) -> O.In(Y.Refs.list(Re.Spec(xs, k)), ks):
  match b:
    case True{}:
      %Np.name.eq(j, k, e) : O.In(Y.Refs.list(Re.Spec(xs, _)), ks)
      here
    case False{}:
      go(hk)

def all_at(ls: Names(), +xs: Defs(), +ks: Names(), +k: Name(), +h: {All(ls, xs, ks) == True{} : Bool}, hk: {Th.Names.has(ls, k) == True{} : Bool}) -> O.In(Y.Refs.list(Re.Spec(xs, k)), ks):
  match ls:
    case Nil{}:
      K.ff(O.In(Y.Refs.list(Re.Spec(xs, k)), ks), hk)
    case Con{+j, +rest}:
      +a = Th.Names.within(Y.Refs.list(Re.Spec(xs, j)), ks)
      at_if(Sd.Name.is_eq(j, k), j, k, xs, ks, Th.Names.has(rest, k), {==}, K.and.l(a, All(rest, xs, ks), h), hk, y => all_at(rest, xs, ks, k, K.and.r(a, All(rest, xs, ks), h), y))

def kept_two(+T: Bk.Term, +v: Bk.Term, +kept: Defs(), +ks: Names(), +g: O.In(Re.Ns(T, v), ks), ih: {Sl.Defs.within(kept, ks) == True{} : Bool}) -> {Bool.and(Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)), Sl.Defs.within(kept, ks)) == True{} : Bool}:
  K.and.i(Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)), Sl.Defs.within(kept, ks),
    K.and.i(Sl.Term.within(T, ks), Sl.Term.within(v, ks), Re.sn_within(T, Re.Sn(v, Nil{}), ks, g), Re.sn_within(v, Nil{}, ks, Re.sn_tail(T, Re.Sn(v, Nil{}), ks, g))), ih)

def kept_one(b: Bool, +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +kept: Defs(), +ks: Names(), +e: {Th.Names.has(ks, n) == b : Bool}, here: {Th.Names.has(ks, n) == True{} : Bool} -> O.In(Re.Ns(T, v), ks), ih: {Sl.Defs.within(kept, ks) == True{} : Bool}) ->
  {Sl.Defs.within(D.Defs.keep.if(b, Bk.Def{n, T, v, o}, kept), ks) == True{} : Bool}:
  match b:
    case True{}:
      kept_two(T, v, kept, ks, here(e), ih)
    case False{}:
      ih

def kept(xs: Defs(), +ks: Names(), +h: {All(ks, xs, ks) == True{} : Bool}) -> {Sl.Defs.within(D.Defs.keep(xs, ks), ks) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      kept_one(Th.Names.has(ks, n), n, T, v, o, D.Defs.keep(rest, ks), ks, {==}, y => Re.join_in_l(Re.Ns(T, v), Y.Refs.list(Re.Spec(rest, n)), ks, (%Np.name.refl(n) : O.In(Y.Refs.list(Re.Spec.if(_, Re.Ns(T, v), Re.Spec(rest, n))), ks); all_at(ks, xs, ks, n, h, y))), kept(rest, ks, all_rest(ks, n, T, v, o, rest, ks, h)))
