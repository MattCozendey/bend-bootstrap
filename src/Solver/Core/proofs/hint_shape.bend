import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/part_book.bend as Pb
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/proofs/kit.bend as K
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../shelf.bend as Sh
import ./solver_fill.bend as Fi
import ./solver_plain.bend as Pl
import ./solver_shelf.bend as Sf
import ./solver_trial.bend as Tr
import ../../../Theory/proofs/weak_good.bend as Wg
import ./hint_split.bend as Hs
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/bools.bend as Bo
import ./terms.bend as Te

# What stays in a partial result
# ==============================
#
# The instance with some bodies and with the goals: which defs it has, and which names are open.

def Has(ks: Fi.Names(), k: Fi.Name()) -> Data:
  K.Yes(Th.Names.has(ks, k))

def Not(ks: Fi.Names(), k: Fi.Name()) -> Data:
  K.No(Th.Names.has(ks, k))

# the holes that are left, and the goals
def Open(+open: Fi.Names(), +cs: Fi.Choices(), +new: Fi.News()) -> Fi.Names():
  Pl.Join(V.Names.left(open, Sh.Choices.names(cs)), Sh.News.names(new))

# and the filled ones
def All(+open: Fi.Names(), +cs: Fi.Choices(), +new: Fi.News()) -> Fi.Names():
  Pl.Join(Open(open, cs, new), Sh.Choices.names(cs))

def drop_put_if(b: Bool, d: Bk.Def, +x: Fi.Defs(), +y: Fi.Defs(), +js: Fi.Names(), h: Has(js, Sh.Def.name(d)), e: {Sl.Defs.drop(x, js) == Sl.Defs.drop(y, js) : Fi.Defs()}) -> {Sl.Defs.drop(Sh.News.put.if(b, d, x), js) == Sl.Defs.drop(y, js) : Fi.Defs()}:
  match b d:
    case True{} Bk.Def{+k, +Q, _, _}:
      %Equal.sym(Bool, Th.Names.has(js, k), b, h) : {Sl.Defs.drop.if(_, d, Sl.Defs.drop(x, js)) == Sl.Defs.drop(y, js) : Fi.Defs()}
      e
    case False{} _:
      e

def drop_put(new: Fi.News(), +k: Fi.Name(), +x: Fi.Defs(), +js: Fi.Names(), +h: Pl.In(Sh.News.names(new), js)) -> {Sl.Defs.drop(Sh.News.put(new, k, x), js) == Sl.Defs.drop(x, js) : Fi.Defs()}:
  match new:
    case Nil{}:
      {==}
    case Con{Sh.New{+d, +j}, +more}:
      drop_put_if(Sd.Name.is_eq(j, k), d, Sh.News.put(more, k, x), x, js, K.and.l(Th.Names.has(js, Sh.Def.name(d)), Th.Names.within(Sh.News.names(more), js), h), drop_put(more, k, x, js, K.and.r(Th.Names.has(js, Sh.Def.name(d)), Th.Names.within(Sh.News.names(more), js), h)))

# but for the filled ones and the goals, the book is the same
def drop_with(ds: Fi.Defs(), +cs: Fi.Choices(), +new: Fi.News(), +js: Fi.Names(), +hc: Pl.In(Sh.Choices.names(cs), js), +hn: Pl.In(Sh.News.names(new), js)) -> {Sl.Defs.drop(Sh.Defs.with(ds, cs, new), js) == Sl.Defs.drop(ds, js) : Fi.Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +Q, +v, +o}, +rest}:
      +t1 = Sh.Defs.with(rest, cs, new)
      +d = {Bk.Def{k, Q, Sh.Choice.get(cs, k, v), o} : Bk.Def}
      %By.bool(Th.Names.has(js, k), b => @ed: (K.No(b) -> {d == Bk.Def{k, Q, v, o} : Bk.Def}) -> {Sl.Defs.drop.if(b, d, Sl.Defs.drop(t1, js)) == Sl.Defs.drop.if(b, Bk.Def{k, Q, v, o}, Sl.Defs.drop(rest, js)) : Fi.Defs()}, ed => drop_with(rest, cs, new, js, hc, hn), ed => (%ed({==}) : {Con{d, Sl.Defs.drop(t1, js)} == Con{_, Sl.Defs.drop(rest, js)} : Fi.Defs()}; %drop_with(rest, cs, new, js, hc, hn) : {Con{d, Sl.Defs.drop(t1, js)} == Con{d, _} : Fi.Defs()}; {==}))(e => Equal.cong(Bk.Term, Bk.Def, x => Bk.Def{k, Q, x, o}, Sh.Choice.get(cs, k, v), v, Sf.choice_no(cs, k, v, Fi.not_in(Sh.Choices.names(cs), js, k, Th.Names.has(Sh.Choices.names(cs), k), {==}, e, e2 => Wg.has_in(Sh.Choices.names(cs), js, k, hc, e2))))) : {Sl.Defs.drop(Sh.News.put(new, k, Con{d, t1}), js) == _ : Fi.Defs()}
      drop_put(new, k, Con{d, t1}, js, hn)

# The names
# ---------

def free_app(ks: Fi.Names(), +js: Fi.Names(), +own: Fi.Names(), +open: Fi.Names(), +a: K.Yes(Sl.Names.free(ks, own, open)), +b: K.Yes(Sl.Names.free(js, own, open))) -> K.Yes(Sl.Names.free(Pl.Join(ks, js), own, open)):
  match ks:
    case Nil{}:
      b
    case Con{+k, +rest}:
      +one = Bool.or(Th.Names.has(open, k), Te.not.of2(own, k))
      K.and.i(one, Sl.Names.free(Pl.Join(rest, js), own, open), K.and.l(one, Sl.Names.free(rest, own, open), a), free_app(rest, js, own, open, K.and.r(one, Sl.Names.free(rest, own, open), a), b))
def free_open(ks: Fi.Names(), +own: Fi.Names(), +open: Fi.Names(), +h: Pl.In(ks, open)) -> K.Yes(Sl.Names.free(ks, own, open)):
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      +t1 = Th.Names.has(open, k)
      K.and.i(Bool.or(t1, Te.not.of2(own, k)), Sl.Names.free(rest, own, open), Bo.or.l(t1, Te.not.of2(own, k), K.and.l(t1, Th.Names.within(rest, open), h)),
        free_open(rest, own, open, K.and.r(t1, Th.Names.within(rest, open), h)))

def free_new(ks: Fi.Names(), +own: Fi.Names(), +open: Fi.Names(), +h: Pl.Apart(ks, own)) -> K.Yes(Sl.Names.free(ks, own, open)):
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      +t1 = Te.not.of2(own, k)
      K.and.i(Bool.or(Th.Names.has(open, k), t1), Sl.Names.free(rest, own, open), Bo.or.r(Th.Names.has(open, k), t1, K.and.l(t1, Sl.Names.apart(rest, own), h)),
        free_new(rest, own, open, K.and.r(t1, Sl.Names.apart(rest, own), h)))

# no hole is lost
def kept(ks: Fi.Names(), +open: Fi.Names(), +cs: Fi.Choices(), +new: Fi.News(), +h: Pl.In(ks, open)) -> Pl.In(ks, All(open, cs, new)):
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      +t1 = Sh.Choices.names(cs)
      K.and.i(Th.Names.has(All(open, cs, new), k), Th.Names.within(rest, All(open, cs, new)), By.bool.of(Th.Names.has(t1, k), b => Has(All(open, cs, new), k), +eb => Pl.join_r(Open(open, cs, new), t1, k, eb), eb => Pl.join_l(Open(open, cs, new), t1, k, Pl.join_l(V.Names.left(open, t1), Sh.News.names(new), k, Hs.left_has(open, t1, k, eb, K.and.l(Th.Names.has(open, k), Th.Names.within(rest, open), h))))),
        kept(rest, open, cs, new, K.and.r(Th.Names.has(open, k), Th.Names.within(rest, open), h)))

def heads_with(ds: Fi.Defs(), +cs: Fi.Choices(), +own: Fi.Names(), +h: Pl.In(Sl.Defs.names(ds), own)) -> {Sl.Defs.heads(D.Defs.keep(Sh.Defs.with(ds, cs, Nil{}), own)) == Sl.Defs.heads(ds) : Fi.Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +Q, +v, +o}, +rest}:
      -t2: Bk.Def = Bk.Def{k, Q, Bk.Term.Efq{}, o}
      -t1 = D.Defs.keep(Sh.Defs.with(rest, cs, Nil{}), own)
      By.bool(Th.Names.has(own, k), b => @eb: K.Yes(b) -> {Sl.Defs.heads(D.Defs.keep.if(b, Bk.Def{k, Q, Sh.Choice.get(cs, k, v), o}, t1)) == Con{t2, Sl.Defs.heads(rest)} : Fi.Defs()}, eb => Equal.cong(Fi.Defs(), Fi.Defs(), z => Con{t2, z}, Sl.Defs.heads(t1), Sl.Defs.heads(rest), heads_with(rest, cs, own, K.and.r(Th.Names.has(own, k), Te.within.names(rest, own), h))), eb => K.ff({Sl.Defs.heads(t1) == Con{t2, Sl.Defs.heads(rest)} : Fi.Defs()}, eb))(K.and.l(Th.Names.has(own, k), Te.within.names(rest, own), h))

# each def of the book keeps its type
def heads(+ds: Fi.Defs(), +cs: Fi.Choices(), +new: Fi.News(), hn: Pl.Apart(Sh.News.names(new), Sl.Defs.names(ds))) -> {Sl.Defs.heads(D.Defs.keep(Sh.Defs.with(ds, cs, new), Sl.Defs.names(ds))) == Sl.Defs.heads(ds) : Fi.Defs()}:
  +own = Sl.Defs.names(ds)
  %Equal.sym(Fi.Defs(), D.Defs.keep(Sh.Defs.with(ds, cs, new), own), D.Defs.keep(Sh.Defs.with(ds, cs, Nil{}), own), Fi.keep_news(ds, cs, new, own, hn)) : {Sl.Defs.heads(_) == Sl.Defs.heads(ds) : Fi.Defs()}
  heads_with(ds, cs, own, Pb.within_self(own))

# Each goal is in the book
# ------------------------

# a goal of the name k stands before the def j
def Stands(new: Fi.News(), +j: Fi.Name(), +k: Fi.Name()) -> Bool:
  match new:
    case Nil{}:
      False{}
    case Con{Sh.New{d, i}, more}:
      Bool.or(Bool.and(Sd.Name.is_eq(i, j), Te.is_eq.name(d, k)), Stands(more, j, k))

type Place<-new: Fi.News(), -own: Fi.Names(), -k: Fi.Name()> is Data:
  Place{j: Fi.Name(), hj: Has(own, j), hk: K.Yes(Stands(new, j, k))}

def place(new: Fi.News(), +own: Fi.Names(), +k: Fi.Name(), +hp: Pl.In(Sh.News.places(new), own), h: Has(Sh.News.names(new), k)) -> Place<new, own, k>:
  match new:
    case Nil{}:
      K.ff(Place<new, own, k>, h)
    case Con{Sh.New{+d, +i}, +more}:
      +t1 = Te.is_eq.name(d, k)
      By.bool.of(t1, b => @h2: K.Yes(Bool.or(b, Th.Names.has(Sh.News.names(more), k))) -> Place<Con{Sh.New{d, i}, more}, own, k>, eb => h2 => Place{i, K.and.l(Th.Names.has(own, i), Th.Names.within(Sh.News.places(more), own), hp), Bo.or.l(Bool.and(Sd.Name.is_eq(i, i), t1), Stands(more, i, k), K.and.i(Sd.Name.is_eq(i, i), t1, Np.name.refl(i), eb))}, eb => h2 => {\{Place: +j => hj => hk => Place{j, hj, Bo.or.r(Bool.and(Sd.Name.is_eq(i, j), t1), Stands(more, j, k), hk)}; \{}} : @x2: Place<more, own, k> -> Place<Con{Sh.New{d, i}, more}, own, k>}(place(more, own, k, K.and.r(Th.Names.has(own, i), Th.Names.within(Sh.News.places(more), own), hp), h2)))(h)

def put_name(new: Fi.News(), +j: Fi.Name(), +k: Fi.Name(), +x: Fi.Defs(), h: K.Yes(Stands(new, j, k))) -> Has(Sl.Defs.names(Sh.News.put(new, j, x)), k):
  match new:
    case Nil{}:
      K.ff(Has(Sl.Defs.names(x), k), h)
    case Con{Sh.New{+d, +i}, +more}:
      -t1 = Th.Names.has(Sl.Defs.names(Sh.News.put(more, j, x)), k)
      {\{False: _ => _ => eb2 => h2 => put_name(more, j, k, x, h2); \{True: \{True: \{Bk.Def: n => _ => _ => _ => eb2 => h2 => Bo.or.l(Sd.Name.is_eq(n, k), t1, eb2); \{}}; \{False: \{Bk.Def: n => _ => _ => _ => eb2 => h2 => Bo.or.r(Sd.Name.is_eq(n, k), t1, put_name(more, j, k, x, h2)); \{}}; \{}}}; \{}}} : @a2: Bool -> @b2: Bool -> @d2: Bk.Def -> @eb2: {Te.is_eq.name(d2, k) == b2 : Bool} -> @h2: K.Yes(Bool.or(Bool.and(a2, b2), Stands(more, j, k))) -> Has(Sl.Defs.names(Sh.News.put.if(a2, d2, Sh.News.put(more, j, x))), k)}(Sd.Name.is_eq(i, j), Te.is_eq.name(d, k), d, {==}, h)

def there(ds: Fi.Defs(), +cs: Fi.Choices(), +new: Fi.News(), +j: Fi.Name(), +k: Fi.Name(), +hj: Has(Sl.Defs.names(ds), j), +hk: K.Yes(Stands(new, j, k))) -> Has(Sl.Defs.names(Sh.Defs.with(ds, cs, new)), k):
  match ds:
    case Nil{}:
      K.ff(Has(ds, k), hj)
    case Con{Bk.Def{+n, +Q, +v, +o}, +rest}:
      +t1: Bk.Def = Bk.Def{n, Q, Sh.Choice.get(cs, n, v), o}
      +x = Sh.Defs.with(rest, cs, new)
      By.bool.of(Sd.Name.is_eq(n, j), b => @go: (K.No(b) -> Has(Sl.Defs.names(Con{t1, x}), k)) -> Has(Sl.Defs.names(Sh.News.put(new, n, Con{t1, x})), k), eb => go => put_name(new, n, k, Con{t1, x}, (%Equal.sym(Fi.Name(), n, j, Np.name.eq(n, j, eb)) : K.Yes(Stands(new, _, k)); hk)), eb => go => Fi.put_more(new, n, Con{t1, x}, k, go({==})))(e => Bo.or.r(Sd.Name.is_eq(n, k), Te.has.names(x, k), there(rest, cs, new, j, k, Bo.or.not(Sd.Name.is_eq(n, j), Te.has.names(rest, j), hj, e), hk)))
