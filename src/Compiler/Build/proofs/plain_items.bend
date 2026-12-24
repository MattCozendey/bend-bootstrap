# Build: the homes of a book have the plain objects
# =================================================
#
# With no fuel the optimizer leaves the plain code. So each home that the walk finds has the
# object of the plain blocks of its def, and the parts of the program have at most what
# plain_defs.bend counts.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/numop.bend as Q
import ../../shared/wasm/access.bend as Ac
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../Naive/impl.bend as Nv
import ../../Naive/proofs/ghost.bend as Gh
import ../../Naive/proofs/lin.bend as Li
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flat/impl.bend as Fa
import ../../Flat/proofs/plain.bend as Pl
import ../../Flat/proofs/plain_each.bend as Pe
import ../../Flat/proofs/wasm_size.bend as Wz
import ../../Flat/proofs/weight_term.bend as Te
import ../../Flat/proofs/weight_def.bend as Wd
import ../../Drive/impl.bend as Dr
import ../../Drive/proofs/call_defs.bend as Cf
import ../../Drive/proofs/prog_land.bend as A
import ../../Drive/proofs/prog_part.bend as T
import ../../Drive/proofs/prog_bare.bend as Pb
import ../../Select/impl.bend as Sl
import ../../Object/impl.bend as Ob
import ../../Link/impl.bend as Lk
import ../../Link/numbers.bend as Nb
import ../../Link/proofs/object.bend as Oj
import ../impl.bend as Bd
import ../spec.bend as Sp
import ../program.bend as Bp
import ./status_code.bend as Sc
import ./status_objs.bend as So
import ./walk_homes.bend as H
import ./walk_step.bend as S
import ./walk_ends.bend as E
import ./walk_book.bend as Wb
import ./walk_prog.bend as Wp
import ./plain_form.bend as Pf
import ./plain_size.bend as Sz
import ./plain_labs.bend as Lb
import ./plain_names.bend as Na
import ./plain_low.bend as Lw
import ./plain_walk.bend as Wa
import ./plain_defs.bend as De

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

# One home
# --------

def Get(+ds: List<&2, Bk.Def>, +k: Wa.Key()) -> Maybe<&2, Bk.Def>:
  Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds))

def plain.is(s: Nt.Side, +ds: List<&2, Bk.Def>, +k: Wa.Key(), +v: Bk.Term, +g: T.Body.at(ds, k, v)) -> {Bp.Def.blocks(Bd.Known.of(0n, ds), s, Cf.core(k, v)) == Wa.Blocks(ds, s, Cf.core(k, v)) : List<&2, Fl.Block>}:
  match s:
    case Nt.Side.call{}:
      %Equal.sym(List<&2, Bool>, Dr.Info.ds(T.Info.at(ds, k, v)), Pl.Def.args(Cf.core(k, v)), T.args.same(ds, k, v, g)) : {Fa.Def.call(A.Known.infos(T.Own.at(ds, k, v), T.Names.at(k, v), ds), _, Cf.code(ds, k, v)) == Wa.Blocks(ds, Nt.Side.call{}, Cf.core(k, v)) : List<&2, Fl.Block>}
      {==}
    case Nt.Side.value{}:
      %Equal.sym(List<&2, Bool>, Dr.Info.ds(T.Info.at(ds, k, v)), Pl.Def.args(Cf.core(k, v)), T.args.same(ds, k, v, g)) : {Fa.Def.value(_, Cf.code(ds, k, v)) == Wa.Blocks(ds, Nt.Side.value{}, Cf.core(k, v)) : List<&2, Fl.Block>}
      {==}
    case Nt.Side.tree{}:
      {==}

# o is the plain object of the side s of k, whose first def has the body q
def Its.if(q: Maybe<Bk.Term>, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: Wa.Key(), +o: Ob.Obj) -> Data:
  match q:
    case Some{+v}:
      K.P2({Get(ds, k) == Some{Cf.core(k, v)} : Maybe<&2, Bk.Def>}, {o == Wa.Obj(ds, s, Cf.core(k, v)) : Ob.Obj})
    case None{}:
      Empty

def Its(+ds: List<&2, Bk.Def>, +s: Nt.Side, +k: Wa.Key(), +o: Ob.Obj) -> Data:
  Its.if(Gh.bod(El.Book.get(ds, k)), ds, s, k, o)

def its.if(q: Maybe<Bk.Term>, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: Wa.Key(), +o: Ob.Obj, +g: {Get(ds, k) == Cf.core.of(q, k) : Maybe<&2, Bk.Def>}, e: {Sp.Def.obj(Bd.Known.of(0n, ds), s, Get(ds, k)) == Some{o} : Maybe<&2, Ob.Obj>}) -> Its.if(q, ds, s, k, o):
  match q:
    case Some{+v}:
      +d = Cf.core(k, v)
      +kn = Bd.Known.of(0n, ds)
      (g, Equal.trans(Ob.Obj, o, Ob.Obj.of(Sl.Home.funs(Bp.Def.blocks(kn, s, d))), Wa.Obj(ds, s, d), Wp.obj.blocks(kn, s, d, o, (%g : {Sp.Def.obj(kn, s, _) == Some{o} : Maybe<&2, Ob.Obj>}; e)),
        Equal.cong(List<&2, Fl.Block>, Ob.Obj, bs => Ob.Obj.of(Sl.Home.funs(bs)), Bp.Def.blocks(kn, s, d), Wa.Blocks(ds, s, d), plain.is(s, ds, k, v, g))))
    case None{}:
      Wp.none.some(Empty, o, (%g : {Sp.Def.obj(Bd.Known.of(0n, ds), s, _) == Some{o} : Maybe<&2, Ob.Obj>}; e))

def its(+ds: List<&2, Bk.Def>, +s: Nt.Side, +k: Wa.Key(), +o: Ob.Obj, e: {Sp.Def.obj(Bd.Known.of(0n, ds), s, Get(ds, k)) == Some{o} : Maybe<&2, Ob.Obj>}) -> Its(ds, s, k, o):
  its.if(Gh.bod(El.Book.get(ds, k)), ds, s, k, o, Cf.get(ds, k), e)

# All homes
# ---------

# each item of qs has the plain object of its home
def All(+ds: List<&2, Bk.Def>, qs: Wa.Qs()) -> Data:
  match qs:
    case Nil{}:
      Unit
    case Con{H.Item{+s, +k, v}, rest}:
      K.P2(Its(ds, s, k, S.Seen.obj(v)), All(ds, rest))

# FACT: so it is for the items of a walk of the book ds
def all(qs: Wa.Qs(), +ds: List<&2, Bk.Def>, -ss: List<&2, Nt.Home>, h: S.Items.ok(qs, ss, g => Wp.The.obj(0n, ds, g))) -> All(ds, qs):
  match qs:
    case Nil{}:
      Unit{}
    case Con{H.Item{+s, +k, +v}, +rest}:
      (e, (_, (_, (_, ok)))) = h
      (its(ds, s, k, S.Seen.obj(v), e), all(rest, ds, ss, ok))

# Sums
# ----

def load.if(q: Maybe<Bk.Term>, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: Wa.Key(), +o: Ob.Obj, x: Its.if(q, ds, s, k, o)) -> Le(Pl.Obj.load(o), Wa.One(~De.Load, ds, s, Get(ds, k))):
  match q:
    case Some{+v}:
      (g, i) = x
      %Equal.sym(Maybe<&2, Bk.Def>, Get(ds, k), Some{Cf.core(k, v)}, g) : Le(Pl.Obj.load(o), Wa.One(~De.Load, ds, s, _))
      %Equal.sym(Ob.Obj, o, Wa.Obj(ds, s, Cf.core(k, v)), i) : Le(Pl.Obj.load(_), De.Load(Cf.core(k, v), Wa.Obj(ds, s, Cf.core(k, v))))
      K.le.refl(De.Load(Cf.core(k, v), Wa.Obj(ds, s, Cf.core(k, v))))
    case None{}:
      Empty.absurd(Le(Pl.Obj.load(o), Wa.One(~De.Load, ds, s, Get(ds, k))), x)

def load(qs: Wa.Qs(), +ds: List<&2, Bk.Def>, +r: List<&2, Nb.Part>, h: All(ds, qs)) -> Le(Sz.Load(Wb.Items.parts(qs, r)), Nat.add(Wa.Items(~De.Load, ds, qs, Bd.Defs.of(ds)), Sz.Load(r))):
  match qs:
    case Nil{}:
      K.le.refl(Sz.Load(r))
    case Con{H.Item{+s, +k, +v}, +rest}:
      (x, a) = h
      +o = S.Seen.obj(v)
      +p = Sz.Load(Wb.Items.parts(rest, Con{Nb.Part{Nt.Home.def{s, k}, o}, r}))
      +q = Wa.Items(~De.Load, ds, rest, Bd.Defs.of(ds))
      +y = Wa.One(~De.Load, ds, s, Get(ds, k))
      +m = {Pl.Obj.load(o) : Nat}
      Li.lin([p, q, m, Sz.Load(r), y], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{4n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}, Li.Ex.v{3n}}, {==}, (load(rest, ds, Con{Nb.Part{Nt.Home.def{s, k}, o}, r}, a), (load.if(Gh.bod(El.Book.get(ds, k)), ds, s, k, o, x), {==})))

def funs.if(q: Maybe<Bk.Term>, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: Wa.Key(), +o: Ob.Obj, x: Its.if(q, ds, s, k, o)) -> Le(Lk.Obj.count(o), Wa.One(~De.Funs, ds, s, Get(ds, k))):
  match q:
    case Some{+v}:
      (g, i) = x
      %Equal.sym(Maybe<&2, Bk.Def>, Get(ds, k), Some{Cf.core(k, v)}, g) : Le(Lk.Obj.count(o), Wa.One(~De.Funs, ds, s, _))
      %Equal.sym(Ob.Obj, o, Wa.Obj(ds, s, Cf.core(k, v)), i) : Le(Lk.Obj.count(_), De.Funs(Cf.core(k, v), Wa.Obj(ds, s, Cf.core(k, v))))
      K.le.refl(De.Funs(Cf.core(k, v), Wa.Obj(ds, s, Cf.core(k, v))))
    case None{}:
      Empty.absurd(Le(Lk.Obj.count(o), Wa.One(~De.Funs, ds, s, Get(ds, k))), x)

def funs(qs: Wa.Qs(), +ds: List<&2, Bk.Def>, +r: List<&2, Nb.Part>, h: All(ds, qs)) -> Le(Sz.Count(Wb.Items.parts(qs, r)), Nat.add(Wa.Items(~De.Funs, ds, qs, Bd.Defs.of(ds)), Sz.Count(r))):
  match qs:
    case Nil{}:
      K.le.refl(Sz.Count(r))
    case Con{H.Item{+s, +k, +v}, +rest}:
      (x, a) = h
      +o = S.Seen.obj(v)
      +p = Sz.Count(Wb.Items.parts(rest, Con{Nb.Part{Nt.Home.def{s, k}, o}, r}))
      +q = Wa.Items(~De.Funs, ds, rest, Bd.Defs.of(ds))
      +y = Wa.One(~De.Funs, ds, s, Get(ds, k))
      +m = {Lk.Obj.count(o) : Nat}
      Li.lin([p, q, m, Sz.Count(r), y], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{4n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}, Li.Ex.v{3n}}, {==}, (funs(rest, ds, Con{Nb.Part{Nt.Home.def{s, k}, o}, r}, a), (funs.if(Gh.bod(El.Book.get(ds, k)), ds, s, k, o, x), {==})))

def labs.if(q: Maybe<Bk.Term>, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: Wa.Key(), +o: Ob.Obj, x: Its.if(q, ds, s, k, o)) -> Le(Sc.Trie.count(Ob.Place, Lk.Obj.labels(o)), Wa.One(~De.Labs, ds, s, Get(ds, k))):
  match q:
    case Some{+v}:
      (g, i) = x
      %Equal.sym(Maybe<&2, Bk.Def>, Get(ds, k), Some{Cf.core(k, v)}, g) : Le(Sc.Trie.count(Ob.Place, Lk.Obj.labels(o)), Wa.One(~De.Labs, ds, s, _))
      %Equal.sym(Ob.Obj, o, Wa.Obj(ds, s, Cf.core(k, v)), i) : Le(Sc.Trie.count(Ob.Place, Lk.Obj.labels(_)), De.Labs(Cf.core(k, v), Wa.Obj(ds, s, Cf.core(k, v))))
      K.le.refl(De.Labs(Cf.core(k, v), Wa.Obj(ds, s, Cf.core(k, v))))
    case None{}:
      Empty.absurd(Le(Sc.Trie.count(Ob.Place, Lk.Obj.labels(o)), Wa.One(~De.Labs, ds, s, Get(ds, k))), x)

def labs(qs: Wa.Qs(), +ds: List<&2, Bk.Def>, +r: List<&2, Nb.Part>, h: All(ds, qs)) -> Le(Lb.Labs(Wb.Items.parts(qs, r)), Nat.add(Wa.Items(~De.Labs, ds, qs, Bd.Defs.of(ds)), Lb.Labs(r))):
  match qs:
    case Nil{}:
      K.le.refl(Lb.Labs(r))
    case Con{H.Item{+s, +k, +v}, +rest}:
      (x, a) = h
      +o = S.Seen.obj(v)
      +p = Lb.Labs(Wb.Items.parts(rest, Con{Nb.Part{Nt.Home.def{s, k}, o}, r}))
      +q = Wa.Items(~De.Labs, ds, rest, Bd.Defs.of(ds))
      +y = Wa.One(~De.Labs, ds, s, Get(ds, k))
      +m = {Sc.Trie.count(Ob.Place, Lk.Obj.labels(o)) : Nat}
      Li.lin([p, q, m, Lb.Labs(r), y], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{4n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}, Li.Ex.v{3n}}, {==}, (labs(rest, ds, Con{Nb.Part{Nt.Home.def{s, k}, o}, r}, a), (labs.if(Gh.bod(El.Book.get(ds, k)), ds, s, k, o, x), {==})))

def long.if(q: Maybe<Bk.Term>, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: Wa.Key(), +o: Ob.Obj, x: Its.if(q, ds, s, k, o)) -> Le(12n+List.length(&2, Word(8n), k), Wa.One(~De.Long, ds, s, Get(ds, k))):
  match q:
    case Some{+v}:
      (g, i) = x
      %Equal.sym(Maybe<&2, Bk.Def>, Get(ds, k), Some{Cf.core(k, v)}, g) : Le(12n+List.length(&2, Word(8n), k), Wa.One(~De.Long, ds, s, _))
      %Equal.sym(Ob.Obj, o, Wa.Obj(ds, s, Cf.core(k, v)), i) : Le(12n+List.length(&2, Word(8n), k), De.Long(Cf.core(k, v), Wa.Obj(ds, s, Cf.core(k, v))))
      K.le.refl(De.Long(Cf.core(k, v), Wa.Obj(ds, s, Cf.core(k, v))))
    case None{}:
      Empty.absurd(Le(12n+List.length(&2, Word(8n), k), Wa.One(~De.Long, ds, s, Get(ds, k))), x)

def long(qs: Wa.Qs(), +ds: List<&2, Bk.Def>, +r: List<&2, Nb.Part>, h: All(ds, qs)) -> Le(Na.Names(Wb.Items.parts(qs, r)), Nat.add(Wa.Items(~De.Long, ds, qs, Bd.Defs.of(ds)), Na.Names(r))):
  match qs:
    case Nil{}:
      K.le.refl(Na.Names(r))
    case Con{H.Item{+s, +k, +v}, +rest}:
      (x, a) = h
      +o = S.Seen.obj(v)
      +p = Na.Names(Wb.Items.parts(rest, Con{Nb.Part{Nt.Home.def{s, k}, o}, r}))
      +q = Wa.Items(~De.Long, ds, rest, Bd.Defs.of(ds))
      +y = Wa.One(~De.Long, ds, s, Get(ds, k))
      +m = {12n+List.length(&2, Word(8n), k) : Nat}
      Li.lin([p, q, m, Na.Names(r), y], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{4n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{1n}}, Li.Ex.v{3n}}, {==}, (long(rest, ds, Con{Nb.Part{Nt.Home.def{s, k}, o}, r}, a), (long.if(Gh.bod(El.Book.get(ds, k)), ds, s, k, o, x), {==})))

# Types
# -----

# the types of the objects are small
def Lows(ps: List<&2, Nb.Part>) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Nb.Part{_, o}, rest}:
      K.P2({So.Bodies.low(Oj.Obj.bs(o), 32768) == True{} : Bool}, Lows(rest))

def term.or(m: Maybe<Bk.Term>, d: Bk.Term) -> Bk.Term:
  match m:
    case Some{v}:
      v
    case None{}:
      d

def is.some.term(m: Maybe<Bk.Term>) -> Bool:
  match m:
    case Some{_}:
      True{}
    case None{}:
      False{}

def none.some.term(-A: Data, +v: Bk.Term, e: {None{} == Some{v} : Maybe<Bk.Term>}) -> A:
  K.ff(A, Equal.cong(Maybe<Bk.Term>, Bool, m => is.some.term(m), None{}, Some{v}, e))

def least.if(b: Bool, +n: Wa.Key(), +T: Bk.Term, +v0: Bk.Term, +o: Bool, +rest: List<&2, Bk.Def>, +k: Wa.Key(), +v: Bk.Term,
  en: {Sd.Name.is_eq(n, k) == b : Bool},
  e: {Gh.bod(El.Book.get.if(b, Bk.Def{n, T, v0, o}, El.Book.get(rest, k))) == Some{v} : Maybe<Bk.Term>},
  ih: {Gh.bod(El.Book.get(rest, k)) == Some{v} : Maybe<Bk.Term>} -> Le(De.Least(De.Len(k), v), Pg.Form.size.defs(rest))) ->
  Le(De.Least(De.Len(k), v), Pg.Form.size.defs(Con{Bk.Def{n, T, v0, o}, rest})):
  match b:
    case True{}:
      +ek = Np.name.eq(n, k, en)
      +ev = Equal.cong(Maybe<Bk.Term>, Bk.Term, m => term.or(m, v0), Some{v0}, Some{v}, e)
      %ek : Le(De.Least(De.Len(_), v), Pg.Form.size.defs(Con{Bk.Def{n, T, v0, o}, rest}))
      %ev : Le(De.Least(De.Len(n), _), Pg.Form.size.defs(Con{Bk.Def{n, T, v0, o}, rest}))
      Li.lin([De.Len(n), Pg.Form.size.term(v0), Pg.Form.size.defs(rest), Pg.Form.size.term(T)], [Li.Hy{1n, Li.Ex.k{3n}, Li.Ex.v{3n}}],
        Li.Ex.add{Li.Ex.k{15n}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{72n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{1n}}}, Li.Ex.k{3n}}},
        Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{3n}, Li.Ex.mul{72n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}}}, Li.Ex.v{2n}}},
        {==}, (Te.size.three(T), {==}))
    case False{}:
      Li.lin([De.Least(De.Len(k), v), Pg.Form.size.defs(rest), De.Len(n), Pg.Form.size.term(T), Pg.Form.size.term(v0)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}],
        Li.Ex.v{0n},
        Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{3n}, Li.Ex.mul{72n, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}}, Li.Ex.v{1n}}},
        {==}, (ih(e), {==}))

def least.le(ds: List<&2, Bk.Def>, +k: Wa.Key(), +v: Bk.Term, e: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}) -> Le(De.Least(De.Len(k), v), Pg.Form.size.defs(ds)):
  match ds:
    case Nil{}:
      none.some.term(Le(De.Least(De.Len(k), v), 0n), v, e)
    case Con{Bk.Def{+n, +T, +v0, +o}, +rest}:
      least.if(Sd.Name.is_eq(n, k), n, T, v0, o, rest, k, v, {==}, e, x => least.le(rest, k, v, x))

def side.sum(s: Nt.Side, +ds: List<&2, Bk.Def>, +k: Wa.Key(), +v: Bk.Term) -> Le(Wz.Sum(Wa.Blocks(ds, s, Cf.core(k, v))), Nat.mul(64n, De.Least(De.Len(k), v))):
  match s:
    case Nt.Side.call{}:
      +c1 = Wz.Sum(Wa.Blocks(ds, Nt.Side.call{}, Cf.core(k, v)))
      +c2 = Wz.Sum(Wa.Blocks(ds, Nt.Side.value{}, Cf.core(k, v)))
      +c3 = Wz.Sum(Wa.Blocks(ds, Nt.Side.tree{}, Cf.core(k, v)))
      +m = Nat.mul(64n, De.Least(De.Len(k), v))
      +ht = Wd.total.le(Nv.Term.is_fun(v), Nv.Term.arity(v), Nv.Sigs.of(ds), Wa.Tab(Nt.Side.call{}, ds, k, v), Wa.Tab(Nt.Side.tree{}, ds, k, v), k, Bk.Term.Efq{}, v)
      Li.lin([c1, c2, c3, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}], Li.Ex.v{0n}, Li.Ex.v{3n}, {==}, (ht, {==}))
    case Nt.Side.value{}:
      +c1 = Wz.Sum(Wa.Blocks(ds, Nt.Side.call{}, Cf.core(k, v)))
      +c2 = Wz.Sum(Wa.Blocks(ds, Nt.Side.value{}, Cf.core(k, v)))
      +c3 = Wz.Sum(Wa.Blocks(ds, Nt.Side.tree{}, Cf.core(k, v)))
      +m = Nat.mul(64n, De.Least(De.Len(k), v))
      +ht = Wd.total.le(Nv.Term.is_fun(v), Nv.Term.arity(v), Nv.Sigs.of(ds), Wa.Tab(Nt.Side.call{}, ds, k, v), Wa.Tab(Nt.Side.tree{}, ds, k, v), k, Bk.Term.Efq{}, v)
      Li.lin([c1, c2, c3, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}], Li.Ex.v{1n}, Li.Ex.v{3n}, {==}, (ht, {==}))
    case Nt.Side.tree{}:
      +c1 = Wz.Sum(Wa.Blocks(ds, Nt.Side.call{}, Cf.core(k, v)))
      +c2 = Wz.Sum(Wa.Blocks(ds, Nt.Side.value{}, Cf.core(k, v)))
      +c3 = Wz.Sum(Wa.Blocks(ds, Nt.Side.tree{}, Cf.core(k, v)))
      +m = Nat.mul(64n, De.Least(De.Len(k), v))
      +ht = Wd.total.le(Nv.Term.is_fun(v), Nv.Term.arity(v), Nv.Sigs.of(ds), Wa.Tab(Nt.Side.call{}, ds, k, v), Wa.Tab(Nt.Side.tree{}, ds, k, v), k, Bk.Term.Efq{}, v)
      Li.lin([c1, c2, c3, m], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}], Li.Ex.v{2n}, Li.Ex.v{3n}, {==}, (ht, {==}))

def low.if(q: Maybe<Bk.Term>, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: Wa.Key(), +o: Ob.Obj, eq: {Gh.bod(El.Book.get(ds, k)) == q : Maybe<Bk.Term>}, hn: {N.fits(26n, Pg.Form.size.defs(ds)) == True{} : Bool}, x: Its.if(q, ds, s, k, o)) -> {So.Bodies.low(Oj.Obj.bs(o), 32768) == True{} : Bool}:
  match q:
    case Some{+v}:
      (_, i) = x
      +bs = Wa.Blocks(ds, s, Cf.core(k, v))
      +h64 = K.le.trans(Wz.Sum(bs), Nat.mul(64n, De.Least(De.Len(k), v)), Nat.mul(64n, Pg.Form.size.defs(ds)), side.sum(s, ds, k, v), De.mul.mono(64n, De.Least(De.Len(k), v), Pg.Form.size.defs(ds), least.le(ds, k, v, eq)))
      +h32 = N.fits.le(32n, Wz.Sum(bs), Q.times2(6n, Pg.Form.size.defs(ds)), K.le.trans(Wz.Sum(bs), Nat.mul(64n, Pg.Form.size.defs(ds)), Q.times2(6n, Pg.Form.size.defs(ds)), h64, Pf.sixty.up(Pg.Form.size.defs(ds))), Ac.fits.times2(6n, 26n, Pg.Form.size.defs(ds), hn))
      %Equal.sym(Ob.Obj, o, Wa.Obj(ds, s, Cf.core(k, v)), i) : {So.Bodies.low(Oj.Obj.bs(_), 32768) == True{} : Bool}
      Lw.obj.low(bs, Pe.plain(s, Nv.Sigs.of(ds), Wa.Tab(s, ds, k, v), Cf.core(k, v)), Pb.plain.bare(s, Nv.Sigs.of(ds), Wa.Tab(s, ds, k, v), Cf.core(k, v)), h32)
    case None{}:
      Empty.absurd({So.Bodies.low(Oj.Obj.bs(o), 32768) == True{} : Bool}, x)

def lows(qs: Wa.Qs(), +ds: List<&2, Bk.Def>, +r: List<&2, Nb.Part>, h: All(ds, qs), l: Lows(r), +hn: {N.fits(26n, Pg.Form.size.defs(ds)) == True{} : Bool}) -> Lows(Wb.Items.parts(qs, r)):
  match qs:
    case Nil{}:
      l
    case Con{H.Item{+s, +k, +v}, +rest}:
      (x, a) = h
      lows(rest, ds, Con{Nb.Part{Nt.Home.def{s, k}, S.Seen.obj(v)}, r}, a, (low.if(Gh.bod(El.Book.get(ds, k)), ds, s, k, S.Seen.obj(v), {==}, hn, x), l), hn)

# each home is that of a def
def defs(qs: Wa.Qs(), +r: List<&2, Nb.Part>, d: Na.Defs(r)) -> Na.Defs(Wb.Items.parts(qs, r)):
  match qs:
    case Nil{}:
      d
    case Con{H.Item{+s, +k, +v}, +rest}:
      defs(rest, Con{Nb.Part{Nt.Home.def{s, k}, S.Seen.obj(v)}, r}, ({==}, d))

# The program
# -----------

# what the parts ps have, against the nodes of the book ds
def Fit(+ds: List<&2, Bk.Def>, +ps: List<&2, Nb.Part>) -> Data:
  +n = Pg.Form.size.defs(ds)
  K.P2(Le(Sz.Load(ps), Nat.mul(128n, Nat.mul(64n, n))), K.P2(Le(Nat.mul(2n, Sz.Count(ps)), n), K.P2(Le(Nat.mul(4n, Lb.Labs(ps)), n), K.P2(Le(Na.Names(ps), Nat.mul(2n, n)), K.P2(Lows(ps), Na.Defs(ps))))))

# FACT: the parts of a walk of the book
def fit(+ds: List<&2, Bk.Def>, +qs: Wa.Qs(), +o: E.Once(qs), +a: All(ds, qs), +hn: {N.fits(26n, Pg.Form.size.defs(ds)) == True{} : Bool}) -> Fit(ds, Wb.Items.parts(qs, Nil{})):
  +n = Pg.Form.size.defs(ds)
  +ps = Wb.Items.parts(qs, Nil{})
  +t = Bd.Defs.of(ds)
  (Li.lin([Sz.Load(ps), Wa.Items(~De.Load, ds, qs, t), Wa.Defs(~De.Load, ds, ds), Nat.mul(128n, Nat.mul(64n, n))], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}], Li.Ex.v{0n}, Li.Ex.v{3n}, {==}, (load(qs, ds, Nil{}, a), (Wa.book(~De.Load, ds, ds, qs, o), (De.load.all(ds, ds), {==})))),
    (Li.lin([Sz.Count(ps), Wa.Items(~De.Funs, ds, qs, t), Wa.Defs(~De.Funs, ds, ds), n], [Li.Hy{2n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}, Li.Hy{2n, Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.v{3n}}], Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{3n}, {==}, (funs(qs, ds, Nil{}, a), (Wa.book(~De.Funs, ds, ds, qs, o), (De.funs.all(ds, ds), {==})))),
      (Li.lin([Lb.Labs(ps), Wa.Items(~De.Labs, ds, qs, t), Wa.Defs(~De.Labs, ds, ds), n], [Li.Hy{4n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}, Li.Hy{4n, Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.mul{4n, Li.Ex.v{2n}}, Li.Ex.v{3n}}], Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{3n}, {==}, (labs(qs, ds, Nil{}, a), (Wa.book(~De.Labs, ds, ds, qs, o), (De.labs.all(ds, ds), {==})))),
        (Li.lin([Na.Names(ps), Wa.Items(~De.Long, ds, qs, t), Wa.Defs(~De.Long, ds, ds), n], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.mul{2n, Li.Ex.v{3n}}}], Li.Ex.v{0n}, Li.Ex.mul{2n, Li.Ex.v{3n}}, {==}, (long(qs, ds, Nil{}, a), (Wa.book(~De.Long, ds, ds, qs, o), (De.long.all(ds, ds), {==})))),
          (lows(qs, ds, Nil{}, a, Unit{}, hn), defs(qs, Nil{}, Unit{}))))))

# One by one
# ----------

def fit.load(+ds: List<&2, Bk.Def>, +ps: List<&2, Nb.Part>, h: Fit(ds, ps)) -> Le(Sz.Load(ps), Nat.mul(128n, Nat.mul(64n, Pg.Form.size.defs(ds)))):
  (a, _) = h
  a

def fit.count(+ds: List<&2, Bk.Def>, +ps: List<&2, Nb.Part>, h: Fit(ds, ps)) -> Le(Nat.mul(2n, Sz.Count(ps)), Pg.Form.size.defs(ds)):
  (_, r0) = h
  (a, _) = r0
  a

def fit.labs(+ds: List<&2, Bk.Def>, +ps: List<&2, Nb.Part>, h: Fit(ds, ps)) -> Le(Nat.mul(4n, Lb.Labs(ps)), Pg.Form.size.defs(ds)):
  (_, r0) = h
  (_, r1) = r0
  (a, _) = r1
  a

def fit.names(+ds: List<&2, Bk.Def>, +ps: List<&2, Nb.Part>, h: Fit(ds, ps)) -> Le(Na.Names(ps), Nat.mul(2n, Pg.Form.size.defs(ds))):
  (_, r0) = h
  (_, r1) = r0
  (_, r2) = r1
  (a, _) = r2
  a

def fit.lows(+ds: List<&2, Bk.Def>, +ps: List<&2, Nb.Part>, h: Fit(ds, ps)) -> Lows(ps):
  (_, r0) = h
  (_, r1) = r0
  (_, r2) = r1
  (_, r3) = r2
  (a, _) = r3
  a

def fit.defs(+ds: List<&2, Bk.Def>, +ps: List<&2, Nb.Part>, h: Fit(ds, ps)) -> Na.Defs(ps):
  (_, r0) = h
  (_, r1) = r0
  (_, r2) = r1
  (_, r3) = r2
  (_, a) = r3
  a
