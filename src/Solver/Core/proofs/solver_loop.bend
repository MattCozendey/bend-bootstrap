import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../shelf.bend as Sh
import ../rest.bend as Y
import ./solver_closed.bend as Cl
import ./solver_check.bend as Ck
import ./solver_hints.bend as H
import ./solver_names.bend as N
import ./solver_out.bend as O
import ./solver_parts.bend as Pa
import ./solver_reach.bend as Re
import ./solver_rest.bend as R
import ./solver_shelf.bend as Sf

# The names that Index.reach finds
# ================================
#
# They are the names of the part, for the index of each shelf that has the book.

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Defs() -> Data:
  List<&2, Bk.Def>

# The loop
# --------

type Reached<-ds: Defs(), -ks: Names(), -m: Maybe<&2, Y.Seen>> is Data:
  Reached{r: Names(), e: {m == Some{Y.Seen{r, V.Marks.of(r)}} : Maybe<&2, Y.Seen>}, less: O.In(r, R.Of(ds, ks)), more: O.In(R.Of(ds, ks), r)}

def Go(+x: Sh.Shelf, +n: Nat, +todo: Names(), +out: Names(), +ds: Defs()) -> Maybe<&2, Y.Seen>:
  Y.Reach.go(n, Y.Reach{todo, Y.Seen{out, V.Marks.of(out)}}, Re.Ix.refs(Sh.Shelf.x(x)))

def look(+x: Sh.Shelf, b: Bool, m: Re.Found(), +ds: Defs(), +ks: Names(), +n: Nat, +k: Name(), +more: Names(), +out: Names(), +eb: {Th.Names.has(out, k) == b : Bool}, +em: {Re.Spec(ds, k) == m : Re.Found()},
  same: Re.Cov([k], Re.Join(more, out), ds) -> Reached<ds, ks, Go(x, n, more, out, ds)>, next: @+js: Names() -> {Th.Names.has(out, k) == False{} : Bool} -> {Re.Spec(ds, k) == Some{js} : Re.Found()} -> Reached<ds, ks, Go(x, n, Re.Join(js, more), Con{k, out}, ds)>) ->
  Reached<ds, ks, Y.Reach.go(n, Y.Reach.if(b, m, k, more, Y.Seen{out, V.Marks.of(out)}), Re.Ix.refs(Sh.Shelf.x(x)))>:
  match b m:
    case False{} Some{+js}:
      next(js, eb, em)
    case False{} None{}:
      same(K.and.i(R.Cover.one(k, Re.Join(more, out), Re.Ks(ds)), True{},
        (%Equal.sym(Bool, Th.Names.has(Re.Ks(ds), k), False{}, Re.spec_none(ds, k, em)) : {Bool.or(Th.Names.has(Re.Join(more, out), k), Bool.not(_)) == True{} : Bool}; O.or_right(Th.Names.has(Re.Join(more, out), k), True{}, {==})), {==}))
    case True{} Some{_}:
      same(K.and.i(R.Cover.one(k, Re.Join(more, out), Re.Ks(ds)), True{}, N.or.l(Th.Names.has(Re.Join(more, out), k), Bool.not(Th.Names.has(Re.Ks(ds), k)), Re.join_has_r(more, out, k, eb)), {==}))
    case True{} None{}:
      same(K.and.i(R.Cover.one(k, Re.Join(more, out), Re.Ks(ds)), True{}, N.or.l(Th.Names.has(Re.Join(more, out), k), Bool.not(Th.Names.has(Re.Ks(ds), k)), Re.join_has_r(more, out, k, eb)), {==}))

def first_cover(+k: Name(), +z: Names(), +ds: Defs(), g: Re.Cov([k], z, ds)) -> Re.Cov(Con{k, z}, z, ds):
  K.and.i(R.Cover.one(k, z, Re.Ks(ds)), R.Cover(z, z, Re.Ks(ds)), K.and.l(R.Cover.one(k, z, Re.Ks(ds)), True{}, g), Pa.cover_sub(z, z, Re.Ks(ds), O.in_self(z)))

def grown(+js: Names(), +more: Names(), +out: Names(), +k: Name()) -> O.In(Con{k, Re.Join(more, out)}, Re.Join(Re.Join(js, more), Con{k, out})):
  +z = Re.Join(Re.Join(js, more), Con{k, out})
  K.and.i(Th.Names.has(z, k), Th.Names.within(Re.Join(more, out), z), Re.join_has_r(Re.Join(js, more), Con{k, out}, k, N.or.l(Sd.Name.is_eq(k, k), Th.Names.has(out, k), Np.name.refl(k))),
    Re.join_in(more, out, z, Re.in_join_l(more, Re.Join(js, more), Con{k, out}, Re.in_join_r(more, js, more, O.in_self(more))), Re.in_join_r(out, Re.Join(js, more), Con{k, out}, O.in_more(out, out, k, O.in_self(out)))))

# todo and out have what ks and the defs out name, and all of it is in the part of ks
def go_reached(+x: Sh.Shelf, +ds: Defs(), +p: Sp.Shelf.For<x, ds>, n: Nat, todo: Names(), +out: Names(), +ks: Names(), +le: Re.LeP(Nat.add(Re.Len(todo), Re.Left(ds, out)), n), +c: Re.AllClosed(D.Defs.keep(ds, out), Re.Join(todo, out), ds), +cv: Re.Cov(ks, Re.Join(todo, out), ds),
  +tr: Re.Cov(todo, R.Of(ds, ks), ds), +or: O.In(out, R.Of(ds, ks))) -> Reached<ds, ks, Go(x, n, todo, out, ds)>:
  match n todo:
    case 0n Nil{}:
      Reached{out, {==}, or, Pa.closed_less(ds, ks, out, c, cv)}
    case 1n+_ Nil{}:
      Reached{out, {==}, or, Pa.closed_less(ds, ks, out, c, cv)}
    case 0n Con{k, more}:
      K.ff(Reached<ds, ks, Go(x, 0n, Con{k, more}, out, ds)>, le)
    case 1n++m Con{+k, +more}:
      +r = R.Of(ds, ks)
      +refs = Re.Ix.refs(Sh.Shelf.x(x))
      +z = Re.Join(more, out)
      +trk = K.and.l(R.Cover.one(k, r, Re.Ks(ds)), R.Cover(more, r, Re.Ks(ds)), tr)
      +trm = K.and.r(R.Cover.one(k, r, Re.Ks(ds)), R.Cover(more, r, Re.Ks(ds)), tr)
      %Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(out)), Th.Names.has(out, k), Ck.marks(out, k)) : Reached<ds, ks, Y.Reach.go(m, Y.Reach.if(_, Nm.Trie.get(Names(), k, refs), k, more, Y.Seen{out, V.Marks.of(out)}), refs)>
      %Equal.sym(Re.Found(), Nm.Trie.get(Names(), k, refs), Re.Spec(ds, k), Sf.serves(x, ds, p, k)) : Reached<ds, ks, Y.Reach.go(m, Y.Reach.if(Th.Names.has(out, k), _, k, more, Y.Seen{out, V.Marks.of(out)}), refs)>
      look(x, Th.Names.has(out, k), Re.Spec(ds, k), ds, ks, m, k, more, out, {==}, {==},
        +g => go_reached(x, ds, p, m, more, out, ks, le,
          Re.all_more(D.Defs.keep(ds, out), Con{k, z}, z, ds, first_cover(k, z, ds, g), c), Re.cover_two(ks, Con{k, z}, z, ds, cv, first_cover(k, z, ds, g)), trm, or),
        +js => +hno => +sp => go_reached(x, ds, p, m, Re.Join(js, more), Con{k, out}, ks,
          Re.look_less(js, more, Re.Left(ds, Con{k, out}), Re.Left(ds, out), m, (%Equal.cong(Re.Found(), Names(), q => Y.Refs.list(q), Re.Spec(ds, k), Some{js}, sp) : Re.LeP(Nat.add(Re.Len(_), Re.Left(ds, Con{k, out})), Re.Left(ds, out)); Re.left_step(ds, out, k, hno)), le),
          Re.out_more(ds, out, k, Re.Join(Re.Join(js, more), Con{k, out}), ds,
            Re.all_more(D.Defs.keep(ds, out), Con{k, z}, Re.Join(Re.Join(js, more), Con{k, out}), ds, Pa.cover_sub(Con{k, z}, Re.Join(Re.Join(js, more), Con{k, out}), Re.Ks(ds), grown(js, more, out, k)), c),
            (%Equal.sym(Names(), Y.Refs.list(Re.Spec(ds, k)), js, Equal.cong(Re.Found(), Names(), q => Y.Refs.list(q), Re.Spec(ds, k), Some{js}, sp)) : O.In(_, Re.Join(Re.Join(js, more), Con{k, out}));
             Re.in_join_l(js, Re.Join(js, more), Con{k, out}, Re.in_join_l(js, js, more, O.in_self(js))))),
          Re.cover_two(ks, Con{k, z}, Re.Join(Re.Join(js, more), Con{k, out}), ds, cv, Pa.cover_sub(Con{k, z}, Re.Join(Re.Join(js, more), Con{k, out}), Re.Ks(ds), grown(js, more, out, k))),
          Re.join_cover(js, more, r, ds, (%Equal.cong(Re.Found(), Names(), q => Y.Refs.list(q), Re.Spec(ds, k), Some{js}, sp) : Re.Cov(_, r, ds); Re.spec_cover(ds, k, r, ds, R.cover_in(k, r, Re.Ks(ds), trk, Re.spec_some(ds, k, js, sp)), R.names_closed(ds, ks))), trm),
          K.and.i(Th.Names.has(r, k), Th.Names.within(out, r), R.cover_in(k, r, Re.Ks(ds), trk, Re.spec_some(ds, k, js, sp)), or)))

def keep_none(xs: Defs()) -> {D.Defs.keep(xs, Nil{}) == Nil{} : Defs()}:
  match xs:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      keep_none(rest)

def asked_cover(xs: Names(), +ks: Names(), +ds: Defs(), +h: O.In(xs, ks)) -> Re.Cov(xs, R.Of(ds, ks), ds):
  match xs:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(R.Cover.one(k, R.Of(ds, ks), Re.Ks(ds)), R.Cover(rest, R.Of(ds, ks), Re.Ks(ds)),
        R.cover_if(Th.Names.has(Re.Ks(ds), k), k, R.Of(ds, ks), Re.Ks(ds), {==}, y => R.names_asked(ds, ks, k, K.and.l(Th.Names.has(ks, k), Th.Names.within(rest, ks), h), y)),
        asked_cover(rest, ks, ds, K.and.r(Th.Names.has(ks, k), Th.Names.within(rest, ks), h)))

def reach_open(x: Y.Index, +ks: Names()) -> {Y.Index.reach(x, ks) == Y.Reach.go(Nat.add(Re.Len(ks), Re.Ix.n(x)), Y.Reach{ks, Y.Seen{Nil{}, Nm.Trie.empty{}}}, Re.Ix.refs(x)) : Maybe<&2, Y.Seen>}:
  match x:
    case Y.Index{_, _}:
      {==}

# Index.reach always gives names, and they are the names of the part
def reached(+x: Sh.Shelf, +ds: Defs(), +p: Sp.Shelf.For<x, ds>, +ks: Names()) -> Reached<ds, ks, Y.Index.reach(Sh.Shelf.x(x), ks)>:
  +n = Nat.add(Re.Len(ks), Re.Ix.n(Sh.Shelf.x(x)))
  %Equal.sym(Maybe<&2, Y.Seen>, Y.Index.reach(Sh.Shelf.x(x), ks), Go(x, n, ks, Nil{}, ds), reach_open(Sh.Shelf.x(x), ks)) : Reached<ds, ks, _>
  go_reached(x, ds, p, n, ks, Nil{}, ks, K.le.mono(Re.Len(ks), Re.Left(ds, Nil{}), Re.Ix.n(Sh.Shelf.x(x)), Sf.enough(x, ds, p)),
    (%Equal.sym(Defs(), D.Defs.keep(ds, Nil{}), Nil{}, keep_none(ds)) : Re.AllClosed(_, Re.Join(ks, Nil{}), ds); {==}),
    Pa.cover_sub(ks, Re.Join(ks, Nil{}), Re.Ks(ds), Re.in_join_l(ks, ks, Nil{}, O.in_self(ks))), asked_cover(ks, ks, ds, O.in_self(ks)), {==})
