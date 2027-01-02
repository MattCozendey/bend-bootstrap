import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/part_book.bend as Pb
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/proofs/kit.bend as K
import ../../spec.bend as D
import ../laws.bend as L
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../shelf.bend as Sh
import ../solver_spec.bend as Sp
import ./heads_typed.bend as Hd
import ./keep_parts.bend as Kp
import ./solver_fill.bend as Fi
import ./solver_plain.bend as Pl
import ./solver_shelf.bend as Sf
import ./solver_trial.bend as Tr
import ../../../Theory/proofs/weak_good.bend as Wg
import ./hint_split.bend as Hs
import ./hint_type.bend as Ty
import ../../../Shared/proofs/split.bend as By

# What stays in a partial result
# ==============================
#
# The instance with some bodies and with the goals: which defs it has, and which names are open.

def Has(ks: Fi.Names(), k: Fi.Name()) -> Data:
  {Th.Names.has(ks, k) == True{} : Bool}

def Not(ks: Fi.Names(), k: Fi.Name()) -> Data:
  {Th.Names.has(ks, k) == False{} : Bool}

# the holes that are left, and the goals
def Open(+open: Fi.Names(), +cs: Fi.Choices(), +new: Fi.News()) -> Fi.Names():
  Pl.Join(V.Names.left(open, Sh.Choices.names(cs)), Sh.News.names(new))

# and the filled ones
def All(+open: Fi.Names(), +cs: Fi.Choices(), +new: Fi.News()) -> Fi.Names():
  Pl.Join(Open(open, cs, new), Sh.Choices.names(cs))

def goals_all(+open: Fi.Names(), +cs: Fi.Choices(), +new: Fi.News()) -> Pl.In(Sh.News.names(new), All(open, cs, new)):
  Pl.in_two(Sh.News.names(new), Open(open, cs, new), All(open, cs, new), Pl.in_r(V.Names.left(open, Sh.Choices.names(cs)), Sh.News.names(new)), Pl.in_l(Open(open, cs, new), Sh.Choices.names(cs)))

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
      +d = {Bk.Def{k, Q, Sh.Choice.get(cs, k, v), o} : Bk.Def}
      Equal.trans(Fi.Defs(), Sl.Defs.drop(Sh.News.put(new, k, Con{d, Sh.Defs.with(rest, cs, new)}), js), Sl.Defs.drop(Con{d, Sh.Defs.with(rest, cs, new)}, js), Sl.Defs.drop(ds, js),
        drop_put(new, k, Con{d, Sh.Defs.with(rest, cs, new)}, js, hn),
        By.bool(Th.Names.has(js, k), b => @ed: ({b == False{} : Bool} -> {d == Bk.Def{k, Q, v, o} : Bk.Def}) -> {Sl.Defs.drop.if(b, d, Sl.Defs.drop(Sh.Defs.with(rest, cs, new), js)) == Sl.Defs.drop.if(b, Bk.Def{k, Q, v, o}, Sl.Defs.drop(rest, js)) : Fi.Defs()}, ed => drop_with(rest, cs, new, js, hc, hn), ed => (%ed({==}) : {Con{d, Sl.Defs.drop(Sh.Defs.with(rest, cs, new), js)} == Con{_, Sl.Defs.drop(rest, js)} : Fi.Defs()}; %drop_with(rest, cs, new, js, hc, hn) : {Con{d, Sl.Defs.drop(Sh.Defs.with(rest, cs, new), js)} == Con{d, _} : Fi.Defs()}; {==}))(e => Equal.cong(Bk.Term, Bk.Def, x => Bk.Def{k, Q, x, o}, Sh.Choice.get(cs, k, v), v, Sf.choice_no(cs, k, v, Fi.not_in(Sh.Choices.names(cs), js, k, Th.Names.has(Sh.Choices.names(cs), k), {==}, e, e2 => Wg.has_in(Sh.Choices.names(cs), js, k, hc, e2))))))

# The names
# ---------

def free_app(ks: Fi.Names(), +js: Fi.Names(), +own: Fi.Names(), +open: Fi.Names(), +a: {Sl.Names.free(ks, own, open) == True{} : Bool}, +b: {Sl.Names.free(js, own, open) == True{} : Bool}) -> {Sl.Names.free(Pl.Join(ks, js), own, open) == True{} : Bool}:
  match ks:
    case Nil{}:
      b
    case Con{+k, +rest}:
      +one = Bool.or(Th.Names.has(open, k), Bool.not(Th.Names.has(own, k)))
      K.and.i(one, Sl.Names.free(Pl.Join(rest, js), own, open), K.and.l(one, Sl.Names.free(rest, own, open), a), free_app(rest, js, own, open, K.and.r(one, Sl.Names.free(rest, own, open), a), b))

def or_l(a: Bool, -b: Bool, h: {a == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff({b == True{} : Bool}, h)

def free_open(ks: Fi.Names(), +own: Fi.Names(), +open: Fi.Names(), +h: Pl.In(ks, open)) -> {Sl.Names.free(ks, own, open) == True{} : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(Bool.or(Th.Names.has(open, k), Bool.not(Th.Names.has(own, k))), Sl.Names.free(rest, own, open), or_l(Th.Names.has(open, k), Bool.not(Th.Names.has(own, k)), K.and.l(Th.Names.has(open, k), Th.Names.within(rest, open), h)),
        free_open(rest, own, open, K.and.r(Th.Names.has(open, k), Th.Names.within(rest, open), h)))

def free_new(ks: Fi.Names(), +own: Fi.Names(), +open: Fi.Names(), +h: Pl.Apart(ks, own)) -> {Sl.Names.free(ks, own, open) == True{} : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(Bool.or(Th.Names.has(open, k), Bool.not(Th.Names.has(own, k))), Sl.Names.free(rest, own, open), Fi.later(Th.Names.has(open, k), Bool.not(Th.Names.has(own, k)), K.and.l(Bool.not(Th.Names.has(own, k)), Sl.Names.apart(rest, own), h)),
        free_new(rest, own, open, K.and.r(Bool.not(Th.Names.has(own, k)), Sl.Names.apart(rest, own), h)))

# the filled ones and the goals are holes, or new
def free(+open: Fi.Names(), +cs: Fi.Choices(), +new: Fi.News(), +own: Fi.Names(), +hc: Pl.In(Sh.Choices.names(cs), open), +hn: Pl.Apart(Sh.News.names(new), own)) -> {Sl.Names.free(All(open, cs, new), own, open) == True{} : Bool}:
  +l = V.Names.left(open, Sh.Choices.names(cs))
  free_app(Open(open, cs, new), Sh.Choices.names(cs), own, open, free_app(l, Sh.News.names(new), own, open, free_open(l, own, open, Tr.left_in(open, Sh.Choices.names(cs))), free_new(Sh.News.names(new), own, open, hn)), free_open(Sh.Choices.names(cs), own, open, hc))

# no hole is lost
def kept(ks: Fi.Names(), +open: Fi.Names(), +cs: Fi.Choices(), +new: Fi.News(), +h: Pl.In(ks, open)) -> Pl.In(ks, All(open, cs, new)):
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(Th.Names.has(All(open, cs, new), k), Th.Names.within(rest, All(open, cs, new)), By.bool.of(Th.Names.has(Sh.Choices.names(cs), k), b => Has(All(open, cs, new), k), +eb => Pl.join_r(Open(open, cs, new), Sh.Choices.names(cs), k, eb), +eb => Pl.join_l(Open(open, cs, new), Sh.Choices.names(cs), k, Pl.join_l(V.Names.left(open, Sh.Choices.names(cs)), Sh.News.names(new), k, Hs.left_has(open, Sh.Choices.names(cs), k, eb, K.and.l(Th.Names.has(open, k), Th.Names.within(rest, open), h))))),
        kept(rest, open, cs, new, K.and.r(Th.Names.has(open, k), Th.Names.within(rest, open), h)))

def heads_with(ds: Fi.Defs(), +cs: Fi.Choices(), +own: Fi.Names(), +h: Pl.In(Sl.Defs.names(ds), own)) -> {Sl.Defs.heads(D.Defs.keep(Sh.Defs.with(ds, cs, Nil{}), own)) == Sl.Defs.heads(ds) : Fi.Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +Q, +v, +o}, +rest}:
      By.bool(Th.Names.has(own, k), b => @eb: {b == True{} : Bool} -> {Sl.Defs.heads(D.Defs.keep.if(b, Bk.Def{k, Q, Sh.Choice.get(cs, k, v), o}, D.Defs.keep(Sh.Defs.with(rest, cs, Nil{}), own))) == Con{Bk.Def{k, Q, Bk.Term.Efq{}, o}, Sl.Defs.heads(rest)} : Fi.Defs()}, eb => Equal.cong(Fi.Defs(), Fi.Defs(), z => Con{Bk.Def{k, Q, Bk.Term.Efq{}, o}, z}, Sl.Defs.heads(D.Defs.keep(Sh.Defs.with(rest, cs, Nil{}), own)), Sl.Defs.heads(rest), heads_with(rest, cs, own, K.and.r(Th.Names.has(own, k), Th.Names.within(Sl.Defs.names(rest), own), h))), eb => K.ff({Sl.Defs.heads(D.Defs.keep(Sh.Defs.with(rest, cs, Nil{}), own)) == Con{Bk.Def{k, Q, Bk.Term.Efq{}, o}, Sl.Defs.heads(rest)} : Fi.Defs()}, eb))(K.and.l(Th.Names.has(own, k), Th.Names.within(Sl.Defs.names(rest), own), h))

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
      Bool.or(Bool.and(Sd.Name.is_eq(i, j), Sd.Name.is_eq(Sh.Def.name(d), k)), Stands(more, j, k))

type Place<-new: Fi.News(), -own: Fi.Names(), -k: Fi.Name()> is Data:
  Place{j: Fi.Name(), hj: Has(own, j), hk: {Stands(new, j, k) == True{} : Bool}}

def place(new: Fi.News(), +own: Fi.Names(), +k: Fi.Name(), +hp: Pl.In(Sh.News.places(new), own), h: Has(Sh.News.names(new), k)) -> Place<new, own, k>:
  match new:
    case Nil{}:
      K.ff(Place<new, own, k>, h)
    case Con{Sh.New{+d, +i}, +more}:
      By.bool.of(Sd.Name.is_eq(Sh.Def.name(d), k), b => @h2: {Bool.or(b, Th.Names.has(Sh.News.names(more), k)) == True{} : Bool} -> Place<Con{Sh.New{d, i}, more}, own, k>, eb => h2 => Place{i, K.and.l(Th.Names.has(own, i), Th.Names.within(Sh.News.places(more), own), hp), or_l(Bool.and(Sd.Name.is_eq(i, i), Sd.Name.is_eq(Sh.Def.name(d), k)), Stands(more, i, k), K.and.i(Sd.Name.is_eq(i, i), Sd.Name.is_eq(Sh.Def.name(d), k), Np.name.refl(i), eb))}, eb => h2 => {\{Place: +j => hj => hk => Place{j, hj, Fi.later(Bool.and(Sd.Name.is_eq(i, j), Sd.Name.is_eq(Sh.Def.name(d), k)), Stands(more, j, k), hk)}; \{}} : @x2: Place<more, own, k> -> Place<Con{Sh.New{d, i}, more}, own, k>}(place(more, own, k, K.and.r(Th.Names.has(own, i), Th.Names.within(Sh.News.places(more), own), hp), h2)))(h)

def put_name(new: Fi.News(), +j: Fi.Name(), +k: Fi.Name(), +x: Fi.Defs(), h: {Stands(new, j, k) == True{} : Bool}) -> Has(Sl.Defs.names(Sh.News.put(new, j, x)), k):
  match new:
    case Nil{}:
      K.ff(Has(Sl.Defs.names(x), k), h)
    case Con{Sh.New{+d, +i}, +more}:
      {\{False: _ => _ => eb2 => h2 => put_name(more, j, k, x, h2); \{True: \{True: \{Bk.Def: +n => _ => _ => _ => eb2 => h2 => or_l(Sd.Name.is_eq(n, k), Th.Names.has(Sl.Defs.names(Sh.News.put(more, j, x)), k), eb2); \{}}; \{False: \{Bk.Def: +n => _ => _ => _ => eb2 => h2 => Fi.later(Sd.Name.is_eq(n, k), Th.Names.has(Sl.Defs.names(Sh.News.put(more, j, x)), k), put_name(more, j, k, x, h2)); \{}}; \{}}}; \{}}} : @a2: Bool -> @b2: Bool -> @d2: Bk.Def -> @eb2: {Sd.Name.is_eq(Sh.Def.name(d2), k) == b2 : Bool} -> @h2: {Bool.or(Bool.and(a2, b2), Stands(more, j, k)) == True{} : Bool} -> Has(Sl.Defs.names(Sh.News.put.if(a2, d2, Sh.News.put(more, j, x))), k)}(Sd.Name.is_eq(i, j), Sd.Name.is_eq(Sh.Def.name(d), k), d, {==}, h)

def there(ds: Fi.Defs(), +cs: Fi.Choices(), +new: Fi.News(), +j: Fi.Name(), +k: Fi.Name(), +hj: Has(Sl.Defs.names(ds), j), +hk: {Stands(new, j, k) == True{} : Bool}) -> Has(Sl.Defs.names(Sh.Defs.with(ds, cs, new)), k):
  match ds:
    case Nil{}:
      K.ff(Has(ds, k), hj)
    case Con{Bk.Def{+n, +Q, +v, +o}, +rest}:
      +x = Sh.Defs.with(rest, cs, new)
      By.bool.of(Sd.Name.is_eq(n, j), b => @go: ({b == False{} : Bool} -> Has(Sl.Defs.names(Con{Bk.Def{n, Q, Sh.Choice.get(cs, n, v), o}, x}), k)) -> Has(Sl.Defs.names(Sh.News.put(new, n, Con{Bk.Def{n, Q, Sh.Choice.get(cs, n, v), o}, x})), k), eb => go => put_name(new, n, k, Con{Bk.Def{n, Q, Sh.Choice.get(cs, n, v), o}, x}, (%Equal.sym(Fi.Name(), n, j, Np.name.eq(n, j, eb)) : {Stands(new, _, k) == True{} : Bool}; hk)), eb => go => Fi.put_more(new, n, Con{Bk.Def{n, Q, Sh.Choice.get(cs, n, v), o}, x}, k, go({==})))(e => Fi.later(Sd.Name.is_eq(n, k), Th.Names.has(Sl.Defs.names(x), k), there(rest, cs, new, j, k, Fi.or_past(Sd.Name.is_eq(n, j), Th.Names.has(Sl.Defs.names(rest), j), e, hj), hk)))

# each goal is a def of next
def goal_in(+ds: Fi.Defs(), +cs: Fi.Choices(), +new: Fi.News(), +k: Fi.Name(), hp: Pl.In(Sh.News.places(new), Sl.Defs.names(ds)), h: Has(Sh.News.names(new), k)) -> Has(Sl.Defs.names(Sh.Defs.with(ds, cs, new)), k):
  {\{Place: +j => hj => hk => there(ds, cs, new, j, k, hj, hk); \{}} : @x2: Place<new, Sl.Defs.names(ds), k> -> Has(Sl.Defs.names(Sh.Defs.with(ds, cs, new)), k)}(place(new, Sl.Defs.names(ds), k, hp, h))
