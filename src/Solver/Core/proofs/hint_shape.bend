import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/part_book.bend as Pb
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../impl.bend as S
import ../../spec.bend as D
import ../../laws.bend as Old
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

# The other defs
# --------------

def drop_if(b: Bool, -d: Bk.Def, -d2: Bk.Def, -x: Fi.Defs(), -y: Fi.Defs(), ed: {b == False{} : Bool} -> {d == d2 : Bk.Def}, e: {x == y : Fi.Defs()}) -> {Sl.Defs.drop.if(b, d, x) == Sl.Defs.drop.if(b, d2, y) : Fi.Defs()}:
  match b:
    case True{}:
      e
    case False{}:
      %ed({==}) : {Con{d, x} == Con{_, y} : Fi.Defs()}
      %e : {Con{d, x} == Con{d, _} : Fi.Defs()}
      {==}

def drop_put_if(b: Bool, d: Bk.Def, +x: Fi.Defs(), +y: Fi.Defs(), +js: Fi.Names(), h: Has(js, Sh.Def.name(d)), e: {Sl.Defs.drop(x, js) == Sl.Defs.drop(y, js) : Fi.Defs()}) -> {Sl.Defs.drop(Sh.News.put.if(b, d, x), js) == Sl.Defs.drop(y, js) : Fi.Defs()}:
  match b d:
    case True{} Bk.Def{+k, +Q, +v, +o}:
      %Equal.sym(Bool, Th.Names.has(js, k), True{}, h) : {Sl.Defs.drop.if(_, Bk.Def{k, Q, v, o}, Sl.Defs.drop(x, js)) == Sl.Defs.drop(y, js) : Fi.Defs()}
      e
    case False{} _:
      e

def drop_put(new: Fi.News(), +k: Fi.Name(), +x: Fi.Defs(), +js: Fi.Names(), +h: Pl.In(Sh.News.names(new), js)) -> {Sl.Defs.drop(Sh.News.put(new, k, x), js) == Sl.Defs.drop(x, js) : Fi.Defs()}:
  match new:
    case Nil{}:
      {==}
    case Con{Sh.New{+d, +j}, +more}:
      drop_put_if(Sd.Name.is_eq(j, k), d, Sh.News.put(more, k, x), x, js, K.and.l(Th.Names.has(js, Sh.Def.name(d)), Th.Names.within(Sh.News.names(more), js), h), drop_put(more, k, x, js, K.and.r(Th.Names.has(js, Sh.Def.name(d)), Th.Names.within(Sh.News.names(more), js), h)))

def out_less(+ks: Fi.Names(), +js: Fi.Names(), +k: Fi.Name(), b: Bool, eb: {Th.Names.has(ks, k) == b : Bool}, +h: Pl.In(ks, js), hj: Not(js, k)) -> Not(ks, k):
  Fi.not_in(ks, js, k, b, eb, hj, e => Wg.has_in(ks, js, k, h, e))

# but for the filled ones and the goals, the book is the same
def drop_with(ds: Fi.Defs(), +cs: Fi.Choices(), +new: Fi.News(), +js: Fi.Names(), +hc: Pl.In(Sh.Choices.names(cs), js), +hn: Pl.In(Sh.News.names(new), js)) -> {Sl.Defs.drop(Sh.Defs.with(ds, cs, new), js) == Sl.Defs.drop(ds, js) : Fi.Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +Q, +v, +o}, +rest}:
      +d = {Bk.Def{k, Q, Sh.Choice.get(cs, k, v), o} : Bk.Def}
      Equal.trans(Fi.Defs(), Sl.Defs.drop(Sh.News.put(new, k, Con{d, Sh.Defs.with(rest, cs, new)}), js), Sl.Defs.drop(Con{d, Sh.Defs.with(rest, cs, new)}, js), Sl.Defs.drop(Con{Bk.Def{k, Q, v, o}, rest}, js),
        drop_put(new, k, Con{d, Sh.Defs.with(rest, cs, new)}, js, hn),
        drop_if(Th.Names.has(js, k), d, Bk.Def{k, Q, v, o}, Sl.Defs.drop(Sh.Defs.with(rest, cs, new), js), Sl.Defs.drop(rest, js),
          e => Equal.cong(Bk.Term, Bk.Def, x => Bk.Def{k, Q, x, o}, Sh.Choice.get(cs, k, v), v, Sf.choice_no(cs, k, v, out_less(Sh.Choices.names(cs), js, k, Th.Names.has(Sh.Choices.names(cs), k), {==}, hc, e))),
          drop_with(rest, cs, new, js, hc, hn)))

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

def kept_one(b: Bool, +open: Fi.Names(), +cs: Fi.Choices(), +new: Fi.News(), +k: Fi.Name(), +eb: {Th.Names.has(Sh.Choices.names(cs), k) == b : Bool}, hk: Has(open, k)) -> Has(All(open, cs, new), k):
  match b:
    case True{}:
      Pl.join_r(Open(open, cs, new), Sh.Choices.names(cs), k, eb)
    case False{}:
      Pl.join_l(Open(open, cs, new), Sh.Choices.names(cs), k, Pl.join_l(V.Names.left(open, Sh.Choices.names(cs)), Sh.News.names(new), k, Hs.left_has(open, Sh.Choices.names(cs), k, eb, hk)))

# no hole is lost
def kept(ks: Fi.Names(), +open: Fi.Names(), +cs: Fi.Choices(), +new: Fi.News(), +h: Pl.In(ks, open)) -> Pl.In(ks, All(open, cs, new)):
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(Th.Names.has(All(open, cs, new), k), Th.Names.within(rest, All(open, cs, new)), kept_one(Th.Names.has(Sh.Choices.names(cs), k), open, cs, new, k, {==}, K.and.l(Th.Names.has(open, k), Th.Names.within(rest, open), h)),
        kept(rest, open, cs, new, K.and.r(Th.Names.has(open, k), Th.Names.within(rest, open), h)))

# The types
# ---------

def heads_if(b: Bool, -k: Fi.Name(), -Q: Bk.Term, -v: Bk.Term, -u: Bk.Term, -o: Bool, -x: Fi.Defs(), -y: Fi.Defs(), eb: {b == True{} : Bool}, e: {Sl.Defs.heads(x) == y : Fi.Defs()}) -> {Sl.Defs.heads(D.Defs.keep.if(b, Bk.Def{k, Q, v, o}, x)) == Con{Bk.Def{k, Q, Bk.Term.Efq{}, o}, y} : Fi.Defs()}:
  match b:
    case True{}:
      Equal.cong(Fi.Defs(), Fi.Defs(), z => Con{Bk.Def{k, Q, Bk.Term.Efq{}, o}, z}, Sl.Defs.heads(x), y, e)
    case False{}:
      K.ff({Sl.Defs.heads(x) == Con{Bk.Def{k, Q, Bk.Term.Efq{}, o}, y} : Fi.Defs()}, eb)

def heads_with(ds: Fi.Defs(), +cs: Fi.Choices(), +own: Fi.Names(), +h: Pl.In(Sl.Defs.names(ds), own)) -> {Sl.Defs.heads(D.Defs.keep(Sh.Defs.with(ds, cs, Nil{}), own)) == Sl.Defs.heads(ds) : Fi.Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +Q, +v, +o}, +rest}:
      heads_if(Th.Names.has(own, k), k, Q, Sh.Choice.get(cs, k, v), v, o, D.Defs.keep(Sh.Defs.with(rest, cs, Nil{}), own), Sl.Defs.heads(rest), K.and.l(Th.Names.has(own, k), Th.Names.within(Sl.Defs.names(rest), own), h),
        heads_with(rest, cs, own, K.and.r(Th.Names.has(own, k), Th.Names.within(Sl.Defs.names(rest), own), h)))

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

def place_next(+d: Bk.Def, +i: Fi.Name(), +more: Fi.News(), -own: Fi.Names(), +k: Fi.Name(), x: Place<more, own, k>) -> Place<Con{Sh.New{d, i}, more}, own, k>:
  match x:
    case Place{+j, hj, hk}:
      Place{j, hj, Fi.later(Bool.and(Sd.Name.is_eq(i, j), Sd.Name.is_eq(Sh.Def.name(d), k)), Stands(more, j, k), hk)}

def place_if(b: Bool, +d: Bk.Def, +i: Fi.Name(), +more: Fi.News(), -own: Fi.Names(), +k: Fi.Name(), eb: {Sd.Name.is_eq(Sh.Def.name(d), k) == b : Bool}, hi: Has(own, i), h: {Bool.or(b, Th.Names.has(Sh.News.names(more), k)) == True{} : Bool},
  go: Has(Sh.News.names(more), k) -> Place<more, own, k>) -> Place<Con{Sh.New{d, i}, more}, own, k>:
  match b:
    case True{}:
      Place{i, hi, or_l(Bool.and(Sd.Name.is_eq(i, i), Sd.Name.is_eq(Sh.Def.name(d), k)), Stands(more, i, k), K.and.i(Sd.Name.is_eq(i, i), Sd.Name.is_eq(Sh.Def.name(d), k), Np.name.refl(i), eb))}
    case False{}:
      place_next(d, i, more, own, k, go(h))

def place(new: Fi.News(), +own: Fi.Names(), +k: Fi.Name(), +hp: Pl.In(Sh.News.places(new), own), h: Has(Sh.News.names(new), k)) -> Place<new, own, k>:
  match new:
    case Nil{}:
      K.ff(Place<Nil{}, own, k>, h)
    case Con{Sh.New{+d, +i}, +more}:
      place_if(Sd.Name.is_eq(Sh.Def.name(d), k), d, i, more, own, k, {==}, K.and.l(Th.Names.has(own, i), Th.Names.within(Sh.News.places(more), own), hp), h, x => place(more, own, k, K.and.r(Th.Names.has(own, i), Th.Names.within(Sh.News.places(more), own), hp), x))

def put_name_if(a: Bool, b: Bool, d: Bk.Def, +x: Fi.Defs(), +k: Fi.Name(), -m: Bool, eb: {Sd.Name.is_eq(Sh.Def.name(d), k) == b : Bool}, h: {Bool.or(Bool.and(a, b), m) == True{} : Bool}, go: {m == True{} : Bool} -> Has(Sl.Defs.names(x), k)) -> Has(Sl.Defs.names(Sh.News.put.if(a, d, x)), k):
  match a b d:
    case False{} _ _:
      go(h)
    case True{} True{} Bk.Def{+n, _, _, _}:
      or_l(Sd.Name.is_eq(n, k), Th.Names.has(Sl.Defs.names(x), k), eb)
    case True{} False{} Bk.Def{+n, _, _, _}:
      Fi.later(Sd.Name.is_eq(n, k), Th.Names.has(Sl.Defs.names(x), k), go(h))

def put_name(new: Fi.News(), +j: Fi.Name(), +k: Fi.Name(), +x: Fi.Defs(), h: {Stands(new, j, k) == True{} : Bool}) -> Has(Sl.Defs.names(Sh.News.put(new, j, x)), k):
  match new:
    case Nil{}:
      K.ff(Has(Sl.Defs.names(x), k), h)
    case Con{Sh.New{+d, +i}, +more}:
      put_name_if(Sd.Name.is_eq(i, j), Sd.Name.is_eq(Sh.Def.name(d), k), d, Sh.News.put(more, j, x), k, Stands(more, j, k), {==}, h, e => put_name(more, j, k, x, e))

def there_if(b: Bool, +new: Fi.News(), +n: Fi.Name(), +j: Fi.Name(), +k: Fi.Name(), +d: Bk.Def, +x: Fi.Defs(), eb: {Sd.Name.is_eq(n, j) == b : Bool}, hk: {Stands(new, j, k) == True{} : Bool}, go: {b == False{} : Bool} -> Has(Sl.Defs.names(Con{d, x}), k)) -> Has(Sl.Defs.names(Sh.News.put(new, n, Con{d, x})), k):
  match b:
    case True{}:
      put_name(new, n, k, Con{d, x}, (%Equal.sym(Fi.Name(), n, j, Np.name.eq(n, j, eb)) : {Stands(new, _, k) == True{} : Bool}; hk))
    case False{}:
      Fi.put_more(new, n, Con{d, x}, k, go({==}))

def there(ds: Fi.Defs(), +cs: Fi.Choices(), +new: Fi.News(), +j: Fi.Name(), +k: Fi.Name(), +hj: Has(Sl.Defs.names(ds), j), +hk: {Stands(new, j, k) == True{} : Bool}) -> Has(Sl.Defs.names(Sh.Defs.with(ds, cs, new)), k):
  match ds:
    case Nil{}:
      K.ff(Has(Nil{}, k), hj)
    case Con{Bk.Def{+n, +Q, +v, +o}, +rest}:
      +x = Sh.Defs.with(rest, cs, new)
      there_if(Sd.Name.is_eq(n, j), new, n, j, k, Bk.Def{n, Q, Sh.Choice.get(cs, n, v), o}, x, {==}, hk,
        e => Fi.later(Sd.Name.is_eq(n, k), Th.Names.has(Sl.Defs.names(x), k), there(rest, cs, new, j, k, Fi.or_past(Sd.Name.is_eq(n, j), Th.Names.has(Sl.Defs.names(rest), j), e, hj), hk)))

def goal_there(+ds: Fi.Defs(), +cs: Fi.Choices(), +new: Fi.News(), +k: Fi.Name(), x: Place<new, Sl.Defs.names(ds), k>) -> Has(Sl.Defs.names(Sh.Defs.with(ds, cs, new)), k):
  match x:
    case Place{+j, hj, hk}:
      there(ds, cs, new, j, k, hj, hk)

# each goal is a def of next
def goal_in(+ds: Fi.Defs(), +cs: Fi.Choices(), +new: Fi.News(), +k: Fi.Name(), hp: Pl.In(Sh.News.places(new), Sl.Defs.names(ds)), h: Has(Sh.News.names(new), k)) -> Has(Sl.Defs.names(Sh.Defs.with(ds, cs, new)), k):
  goal_there(ds, cs, new, k, place(new, Sl.Defs.names(ds), k, hp, h))
