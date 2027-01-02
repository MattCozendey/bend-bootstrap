import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/proofs/kit.bend as K
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../rest.bend as Y
import ../../../Shared/proofs/numop.bend as Q
import ./solver_closed.bend as Cl
import ./solver_check.bend as Ck
import ./solver_names.bend as N
import ./solver_out.bend as O
import ../../../Shared/proofs/split.bend as By
import ./refs.bend as Ref
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/proofs/digits.bend as Dg
import ./terms.bend as Te

# A hint of a part is true
# ========================

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Terms() -> Data:
  List<&2, Bk.Term>

def Defs() -> Data:
  List<&2, Bk.Def>

def Choices() -> Data:
  List<&2, Sl.Choice>

# No name twice
# -------------

# no choice is of k
def Apart(cs: Choices(), +k: Name()) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{Sl.Choice{j, _}, rest}:
      Bool.and(Bool.not(Sd.Name.is_eq(k, j)), Apart(rest, k))

def Distinct(cs: Choices()) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{Sl.Choice{+j, _}, +rest}:
      Bool.and(Apart(rest, j), Distinct(rest))
def differ(+ks: Names(), +k: Name(), +j: Name(), hk: K.No(Th.Names.has(ks, k)), hj: K.Yes(Th.Names.has(ks, j))) -> K.No(Sd.Name.is_eq(k, j)):
  By.bool.of(Sd.Name.is_eq(k, j), b => K.No(b), +e => (%hk : {True{} == _ : Bool}; (%Equal.sym(Name(), k, j, Np.name.eq(k, j, e)) : {True{} == Th.Names.has(ks, _) : Bool}; Equal.sym(Bool, Th.Names.has(ks, j), True{}, hj))), e => {==})

def drop_none(ks: Names(), +d: Name(), +k: Name(), +h: K.No(Th.Names.has(ks, k))) -> K.No(Th.Names.has(Sl.Names.drop(ks, d), k)):
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      +t1 = drop_none(rest, d, k, K.or.r(Sd.Name.is_eq(j, k), Th.Names.has(rest, k), h))
      By.bool(Sd.Name.is_eq(j, d), b => K.No(Th.Names.has(Sl.Names.drop.if(b, j, Sl.Names.drop(rest, d)), k)), t1, Bo.or.no(Sd.Name.is_eq(j, k), Th.Names.has(Sl.Names.drop(rest, d), k), K.or.l(Sd.Name.is_eq(j, k), Th.Names.has(rest, k), h), t1))

def drop_gone(ks: Names(), +k: Name()) -> K.No(Th.Names.has(Sl.Names.drop(ks, k), k)):
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      By.bool.of(Sd.Name.is_eq(j, k), b => K.No(Th.Names.has(Sl.Names.drop.if(b, j, Sl.Names.drop(rest, k)), k)), +e => drop_gone(rest, k), e => Bo.or.no(Sd.Name.is_eq(j, k), Th.Names.has(Sl.Names.drop(rest, k), k), e, drop_gone(rest, k)))

def fit_apart(cs: Choices(), +open: Names(), +names: Names(), +k: Name(), +hk: K.No(Th.Names.has(open, k)), +h: K.Yes(Sl.Choices.fit(cs, open, names))) -> K.Yes(Apart(cs, k)):
  match cs:
    case Nil{}:
      {==}
    case Con{Sl.Choice{+j, _}, +rest}:
      -t1 = Sl.Choices.fit(rest, Sl.Names.drop(open, j), names)
      K.and.i(Bool.not(Sd.Name.is_eq(k, j)), Apart(rest, k),
        K.not.f(Sd.Name.is_eq(k, j), differ(open, k, j, hk, K.and.l(Th.Names.has(open, j), Th.Names.has(names, j), K.and.l(Te.and.has(open, j, names), t1, h)))),
        fit_apart(rest, Sl.Names.drop(open, j), names, k, drop_none(open, j, k, hk), K.and.r(Te.and.has(open, j, names), t1, h)))

def fit_distinct(cs: Choices(), +open: Names(), +names: Names(), +h: K.Yes(Sl.Choices.fit(cs, open, names))) -> K.Yes(Distinct(cs)):
  match cs:
    case Nil{}:
      {==}
    case Con{Sl.Choice{+j, +v}, +rest}:
      +g = K.and.r(Te.and.has(open, j, names), Sl.Choices.fit(rest, Sl.Names.drop(open, j), names), h)
      K.and.i(Apart(rest, j), Distinct(rest), fit_apart(rest, Sl.Names.drop(open, j), names, j, drop_gone(open, j), g), fit_distinct(rest, Sl.Names.drop(open, j), names, g))

# Worlds that agree with the choices
# ----------------------------------

type Body<-ds: Defs(), -k: Name(), -v: Bk.Term> is Data:
  Body{d: Bk.Def, get: {Ev.Book.get(ds, k) == Some{d} : Maybe<Bk.Def>}, e: {Sl.Def.body(d) == v : Bk.Term}}

# each choice is the body that ds has
def In(cs: Choices(), -ds: Defs()) -> Data:
  match cs:
    case Nil{}:
      Unit
    case Con{Sl.Choice{k, v}, rest}:
      Sp.And<Body<ds, k, v>, In(rest, ds)>

def in_of(cs: Choices(), -i: D.Instance, -w: Terms(), x: Sl.Choices.In(i, w, cs)) -> In(cs, D.Instance.fill(i, w)):
  match cs:
    case Nil{}:
      Unit{}
    case Con{Sl.Choice{k, v}, rest}:
      (a, b) = x
      Sp.And{{\{Tuple: _ => \{Tuple: d => \{Tuple: get => e => Body{d, get, e}; \{}}; \{}}; \{}} : @x2: Sl.Choice.In(i, w, Sl.Choice{k, v}) -> Body<D.Instance.fill(i, w), k, v>}(a), in_of(rest, i, w, b)}

def in_past(cs: Choices(), +n: Name(), -T: Bk.Term, -u: Bk.Term, -o: Bool, -rest: Defs(), +h: K.Yes(Apart(cs, n)), x: In(cs, Con{Bk.Def{n, T, u, o}, rest})) -> In(cs, rest):
  match cs x:
    case Nil{} _:
      Unit{}
    case Con{Sl.Choice{+k, v}, +more} Sp.And{a, b}:
      +t1 = Sd.Name.is_eq(n, k)
      Sp.And{{\{Body: d => get => e => Body{d, (%By.bool(t1, b2 => @h2: K.No(b2) -> {Ev.Book.get.if(b2, Bk.Def{n, T, u, o}, Ev.Book.get(rest, k)) == Ev.Book.get(rest, k) : Maybe<Bk.Def>}, h2 => K.ft({Some{Bk.Def{n, T, u, o}} == Ev.Book.get(rest, k) : Maybe<Bk.Def>}, h2), h2 => {==})(K.not.t(t1, K.and.l(Bool.not(t1), Apart(more, n), h))) : {_ == Some{d} : Maybe<Bk.Def>}; get), e}; \{}} : @x2: Body<Con{Bk.Def{n, T, u, o}, rest}, k, v> -> Body<rest, k, v>}(a), in_past(more, n, T, u, o, rest, K.and.r(Bool.not(t1), Apart(more, n), h), b)}

def Of(ds: Defs(), open: Names()) -> Choices():
  V.Choices.of(ds, open)

# k is not in ks, or not open
def apart_kept(ds: Defs(), +ks: Names(), +open: Names(), +k: Name(), +no: K.No(Te.and.has(ks, k, open))) -> K.Yes(Apart(Of(D.Defs.keep(ds, ks), open), k)):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      +t4 = Sd.Name.is_eq(k, n)
      +t3 = Th.Names.has(open, n)
      -t2 = Of(D.Defs.keep(rest, ks), open)
      +t1 = apart_kept(rest, ks, open, k, no)
      {\{False: _ => eb2 => ne2 => t1; \{True: \{True: eb2 => ne2 => (%Equal.sym(Bool, t3, True{}, eb2) : K.Yes(Apart(V.Choices.if(_, n, v, t2), k)); K.and.i(Bool.not(t4), Apart(t2, k), K.not.f(t4, ne2({==})), t1)); \{False: eb2 => ne2 => (%Equal.sym(Bool, t3, False{}, eb2) : K.Yes(Apart(V.Choices.if(_, n, v, t2), k)); t1); \{}}}; \{}}} : @a2: Bool -> @b2: Bool -> @+eb2: {t3 == b2 : Bool} -> @ne2: (K.Yes(Bool.and(a2, b2)) -> K.No(t4)) -> K.Yes(Apart(Of(Te.if.Def(a2, n, T, v, o, rest, ks), open), k))}(Th.Names.has(ks, n), t3, {==}, h => By.bool.of(t4, b => K.No(b), +e => (%no : {True{} == _ : Bool}; (%Equal.sym(Name(), k, n, Np.name.eq(k, n, e)) : {True{} == Bool.and(Th.Names.has(ks, _), Th.Names.has(open, _)) : Bool}; Equal.sym(Bool, Te.and.has(ks, n, open), True{}, h))), e => {==}))

def body_closed(open: Names(), w: Terms(), +k: Name(), +v: Bk.Term, +h: K.No(Th.Names.has(open, k))) -> {D.World.body(open, w, k, v) == v : Bk.Term}:
  match open w:
    case Nil{} _:
      {==}
    case Con{_, _} Nil{}:
      {==}
    case Con{+n, +names} Con{+x, +xs}:
      +t2 = Sd.Name.is_eq(n, k)
      -t1 = D.World.body(names, xs, k, v)
      %body_closed(names, xs, k, v, K.or.r(t2, Th.Names.has(names, k), h)) : {D.World.body.if(t2, x, t1) == _ : Bk.Term}
      By.bool(t2, b => @h2: K.No(b) -> {D.World.body.if(b, x, t1) == t1 : Bk.Term}, h2 => K.ft({x == t1 : Bk.Term}, h2), h2 => {==})(K.or.l(t2, Th.Names.has(names, k), h))

# the first def is the one of its name
def body_here(+k: Name(), -T: Bk.Term, -u: Bk.Term, -o: Bool, -rest: Defs(), -v: Bk.Term, x: Body<Con{Bk.Def{k, T, u, o}, rest}, k, v>) -> {u == v : Bk.Term}:
  match x:
    case Body{d, get, e}:
      %e : {u == _ : Bk.Term}
      Equal.cong(Maybe<Bk.Def>, Bk.Term, m => {\{Some: d2 => Sl.Def.body(d2); \{None: Bk.Term.Rfl{}; \{}}} : @m2: Maybe<Bk.Def> -> Bk.Term}(m), Some{Bk.Def{k, T, u, o}}, Some{d},
          (%Np.name.refl(k) : {Ev.Book.get.if(_, Bk.Def{k, T, u, o}, Ev.Book.get(rest, k)) == Some{d} : Maybe<Bk.Def>}; get))

def Fill(ds: Defs(), open: Names(), w: Terms()) -> Defs():
  D.Defs.fill(ds, open, w)

# one def of the part. a: its name is in ks. b: it is a hole
def same_if(+a: Bool, b: Bool, +k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +open: Names(), +w: Terms(), +w2: Terms(), -more: Defs(), +kept: Defs(), +kept2: Defs(), +eb: {Th.Names.has(open, k) == b : Bool},
  apart: K.No(Bool.and(a, b)) -> K.Yes(Apart(Of(kept, open), k)),
  +di: K.Yes(Distinct(Of(D.Defs.keep.if(a, Te.Def.body(k, T, open, w, v, o), kept), open))),
  x: In(Of(D.Defs.keep.if(a, Te.Def.body(k, T, open, w, v, o), kept), open), Con{Te.Def.body(k, T, open, w2, v, o), more}),
  go: K.Yes(Distinct(Of(kept, open))) -> In(Of(kept, open), more) -> {kept == kept2 : Defs()}
) -> {D.Defs.keep.if(a, Te.Def.body(k, T, open, w, v, o), kept) == D.Defs.keep.if(a, Te.Def.body(k, T, open, w2, v, o), kept2) : Defs()}:
  match a b:
    case False{} _:
      go(di, in_past(Of(kept, open), k, T, D.World.body(open, w2, k, v), o, more, apart({==}), x))
    case True{} False{}:
      -t2 = D.World.body(open, w, k, v)
      -t1 = D.World.body(open, w2, k, v)
      %go((%eb : {Distinct(V.Choices.if(_, k, t2, Of(kept, open))) == a : Bool}; di), in_past(Of(kept, open), k, T, t1, o, more, apart({==}), (%eb : In(V.Choices.if(_, k, t2, Of(kept, open)), Con{Te.Def.body(k, T, open, w2, v, o), more}); x))) : {Con{Te.Def.body(k, T, open, w, v, o), kept} == Con{Te.Def.body(k, T, open, w2, v, o), _} : Defs()}
      %Equal.trans(Bk.Term, t2, v, t1, body_closed(open, w, k, v, eb), Equal.sym(Bk.Term, t1, v, body_closed(open, w2, k, v, eb))) : {Con{Te.Def.body(k, T, open, w, v, o), kept} == Con{Bk.Def{k, T, _, o}, kept} : Defs()}
      {==}
    case True{} True{}:
      +t5 = Of(kept, open)
      -t4 = D.World.body(open, w, k, v)
      -t3 = Te.Def.body(k, T, open, w2, v, o)
      {\{Sp.And: a2 => b2 => (%body_here(k, T, D.World.body(open, w2, k, v), o, more, t4, a2) : {Con{Bk.Def{k, T, _, o}, kept} == Con{t3, kept2} : Defs()}; %go(K.and.r(Apart(t5, k), Distinct(t5), (%eb : {Distinct(V.Choices.if(_, k, t4, t5)) == a : Bool}; di)), in_past(t5, k, T, D.World.body(open, w2, k, v), o, more, K.and.l(Apart(t5, k), Distinct(t5), (%eb : {Distinct(V.Choices.if(_, k, t4, t5)) == a : Bool}; di)), b2)) : {Con{t3, kept} == Con{t3, _} : Defs()}; {==}); \{}} : @x2: In(Con{Sl.Choice{k, t4}, t5}, Con{t3, more}) -> {Con{Te.Def.body(k, T, open, w, v, o), kept} == Con{t3, kept2} : Defs()}}((%eb : In(V.Choices.if(_, k, t4, t5), Con{t3, more}); x))

# worlds that agree on the holes of the part have the same part
def same_part(ds: Defs(), +ks: Names(), +open: Names(), +w: Terms(), +w2: Terms(), +di: K.Yes(Distinct(Of(D.Defs.keep(Fill(ds, open, w), ks), open))), x: In(Of(D.Defs.keep(Fill(ds, open, w), ks), open), Fill(ds, open, w2))) ->
  {D.Defs.keep(Fill(ds, open, w), ks) == D.Defs.keep(Fill(ds, open, w2), ks) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      same_if(Th.Names.has(ks, k), Th.Names.has(open, k), k, T, v, o, open, w, w2, Fill(rest, open, w2), D.Defs.keep(Fill(rest, open, w), ks), D.Defs.keep(Fill(rest, open, w2), ks), {==},
        h => apart_kept(Fill(rest, open, w), ks, open, k, h), di, x, d => y => same_part(rest, ks, open, w, w2, d, y))

# What the core said holds in each world that agrees
# --------------------------------------------------

# what the core said of the def k of the book ds, whose names are in ks
def Heard(ds: Defs(), ks: Names(), k: Name(), b: Word(8n)) -> Type:
  Sigma<K.Yes(Sl.Defs.within(ds, ks)), _ => Sigma<Nat, j => Sigma<Sl.Def.at(ds, j, k), _ => Sl.Told<ds, j, b>>>>

def heard(+ds: Defs(), +ks: Names(), -k: Name(), -b: Word(8n), j: Nat, closed: K.Yes(Sl.Defs.within(ds, ks)), at: Sp.Def.At<ds, j, k>, told: Sl.Told<ds, j, b>) -> Heard(ds, ks, k, b):
  match at:
    case Sp.Def.At{d, get, name}:
      (closed, (j, ((d, (get, name)), told)))

def said_true(i: D.Instance, -choices: Choices(), +k: Name(), -b: Word(8n), x: Sp.Said.Of<i, choices, k, b>) -> Sl.Answered.All(i, choices, k, b):
  match i x:
    case D.Instance{+book, +open} Sp.Said.Of{+w, +ks, +j, +closed, +ec, +fit, +at, +told}:
      +t1 = D.Defs.keep(Fill(book, open, w), ks)
      %Equal.sym(Choices(), choices, Of(t1, open), ec) : Sl.Answered.All(i, _, k, b)
      ((%ec : K.Yes(Sl.Choices.fit(_, open, Sl.Defs.names(book))); fit), w2 => y => (ks, ( %same_part(book, ks, open, w, w2, fit_distinct(Of(t1, open), open, Sl.Defs.names(book), (%ec : K.Yes(Sl.Choices.fit(_, open, Sl.Defs.names(book))); fit)), in_of(Of(t1, open), D.Instance{book, open}, w2, y)) : Heard(_, ks, k, b) heard(t1, ks, k, b, j, closed, at, told))))

# a name that is no head and not left is not open
def left_out(open: Names(), +hs: Names(), +k: Name(), +hc: K.No(Th.Names.has(hs, k)), +h: K.No(Th.Names.has(V.Names.left(open, hs), k))) -> K.No(Th.Names.has(open, k)):
  match open:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      +t1 = Sd.Name.is_eq(j, k)
      By.bool.of(Th.Names.has(hs, j), b => @+h2: K.No(Th.Names.has(V.Names.left.if(b, j, V.Names.left(rest, hs)), k)) -> K.No(Te.or.has3(j, k, rest)), +e => +h2 => Bo.or.no(t1, Th.Names.has(rest, k), Np.name.sym(k, j, differ(hs, k, j, hc, e)), left_out(rest, hs, k, hc, h2)), e => +h2 => Bo.or.no(t1, Th.Names.has(rest, k), K.or.l(t1, Th.Names.has(V.Names.left(rest, hs), k), h2), left_out(rest, hs, k, hc, K.or.r(t1, Th.Names.has(V.Names.left(rest, hs), k), h2))))(h)

def cons_same(+d: Bk.Def, +d2: Bk.Def, +xs: Defs(), +ys: Defs(), e: {d == d2 : Bk.Def}, h: {xs == ys : Defs()}) -> {Con{d, xs} == Con{d2, ys} : Defs()}:
  %e : {Con{d, xs} == Con{_, ys} : Defs()}
  %h : {Con{d, xs} == Con{d, _} : Defs()}
  {==}

def Heads(ds: Defs(), hs: Names(), plain: Bool) -> Defs():
  Sl.Defs.headed(ds, hs, plain)

# one def of the part. a: its name is in ks. b: it is a hole that is left
def head_if(+a: Bool, b: Bool, +k: Name(), +T: Bk.Term, +u: Bk.Term, +u2: Bk.Term, +o: Bool, +lo: Names(), +hs: Names(), +plain: Bool, -more: Defs(), +kept: Defs(), +kept2: Defs(), +eb: {Th.Names.has(lo, k) == b : Bool},
  apart: K.No(Bool.and(a, b)) -> K.Yes(Apart(Of(kept, lo), k)),
  same: K.No(Th.Names.has(lo, k)) -> {Sl.Def.headed(Th.Names.has(hs, k), plain, k, T, u, o) == Sl.Def.headed(Th.Names.has(hs, k), plain, k, T, u2, o) : Bk.Def},
  +di: K.Yes(Distinct(Of(D.Defs.keep.if(a, Bk.Def{k, T, u, o}, kept), lo))), x: In(Of(D.Defs.keep.if(a, Bk.Def{k, T, u, o}, kept), lo), Con{Bk.Def{k, T, u2, o}, more}),
  go: K.Yes(Distinct(Of(kept, lo))) -> In(Of(kept, lo), more) -> {Heads(kept, hs, plain) == Heads(kept2, hs, plain) : Defs()}) ->
  {Heads(D.Defs.keep.if(a, Bk.Def{k, T, u, o}, kept), hs, plain) == Heads(D.Defs.keep.if(a, Bk.Def{k, T, u2, o}, kept2), hs, plain) : Defs()}:
  match a b:
    case False{} _:
      go(di, in_past(Of(kept, lo), k, T, u2, o, more, apart({==}), x))
    case True{} False{}:
      cons_same(Sl.Def.headed(Th.Names.has(hs, k), plain, k, T, u, o), Sl.Def.headed(Th.Names.has(hs, k), plain, k, T, u2, o), Heads(kept, hs, plain), Heads(kept2, hs, plain), same(eb),
        go((%eb : {Distinct(V.Choices.if(_, k, u, Of(kept, lo))) == a : Bool}; di),
          in_past(Of(kept, lo), k, T, u2, o, more, apart({==}), (%eb : In(V.Choices.if(_, k, u, Of(kept, lo)), Con{Bk.Def{k, T, u2, o}, more}); x))))
    case True{} True{}:
      {\{Sp.And: a2 => b2 => (+c = Th.Names.has(hs, k); cons_same(Sl.Def.headed(c, plain, k, T, u, o), Sl.Def.headed(c, plain, k, T, u2, o), Heads(kept, hs, plain), Heads(kept2, hs, plain), Equal.cong(Bk.Term, Bk.Def, y => Sl.Def.headed(c, plain, k, T, y, o), u, u2, Equal.sym(Bk.Term, u2, u, body_here(k, T, u2, o, more, u, a2))), go(K.and.r(Apart(Of(kept, lo), k), Distinct(Of(kept, lo)), (%eb : {Distinct(V.Choices.if(_, k, u, Of(kept, lo))) == a : Bool}; di)), in_past(Of(kept, lo), k, T, u2, o, more, K.and.l(Apart(Of(kept, lo), k), Distinct(Of(kept, lo)), (%eb : {Distinct(V.Choices.if(_, k, u, Of(kept, lo))) == a : Bool}; di)), b2)))); \{}} : @x2: In(Con{Sl.Choice{k, u}, Of(kept, lo)}, Con{Bk.Def{k, T, u2, o}, more}) -> {Heads(Con{Bk.Def{k, T, u, o}, kept}, hs, plain) == Heads(Con{Bk.Def{k, T, u2, o}, kept2}, hs, plain) : Defs()}}((%eb : In(V.Choices.if(_, k, u, Of(kept, lo)), Con{Bk.Def{k, T, u2, o}, more}); x))

# worlds that agree on the holes that are left have the same part with heads
def same_heads(ds: Defs(), +ks: Names(), +open: Names(), +hs: Names(), +plain: Bool, +w: Terms(), +w2: Terms(), +di: K.Yes(Distinct(Of(D.Defs.keep(Fill(ds, open, w), ks), V.Names.left(open, hs)))),
  x: In(Of(D.Defs.keep(Fill(ds, open, w), ks), V.Names.left(open, hs)), Fill(ds, open, w2))) -> {Heads(D.Defs.keep(Fill(ds, open, w), ks), hs, plain) == Heads(D.Defs.keep(Fill(ds, open, w2), ks), hs, plain) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +t2 = D.World.body(open, w, k, v)
      +t1 = D.World.body(open, w2, k, v)
      +lo = V.Names.left(open, hs)
      head_if(Th.Names.has(ks, k), Th.Names.has(lo, k), k, T, t2, t1, o, lo, hs, plain, Fill(rest, open, w2), D.Defs.keep(Fill(rest, open, w), ks), D.Defs.keep(Fill(rest, open, w2), ks), {==},
        h => apart_kept(Fill(rest, open, w), ks, lo, k, h), h => By.bool.of(Th.Names.has(hs, k), c => {Sl.Def.headed(c, plain, k, T, t2, o) == Sl.Def.headed(c, plain, k, T, t1, o) : Bk.Def}, +ec => {==}, ec => (+hn = left_out(open, hs, k, ec, h); Equal.cong(Bk.Term, Bk.Def, u => Bk.Def{k, T, u, Bool.and(Bool.not(plain), o)}, t2, t1, (%Equal.sym(Bk.Term, t1, v, body_closed(open, w2, k, v, hn)) : {t2 == _ : Bk.Term}; body_closed(open, w, k, v, hn))))), di, x, d => y => same_heads(rest, ks, open, hs, plain, w, w2, d, y))

def named_by(+ds: Defs(), +by: Name(), +k: Name(), +h: K.Yes(Sp.Defs.name_it(D.Defs.keep(ds, [by]), k))) -> Sl.Uses(ds, by, k):
  ks => w => N.defs_named_within(D.Defs.keep(ds, [by]), ks, k, w, h)

def hint_true(+i: D.Instance, h: Sl.Hint, -left: U32, -q: D.Question, ok: Sp.Hint.Ok(i, h)) -> Sl.Hint.True(i, left, h, q):
  match h ok:
    case Sl.Hint.refused{choices, +k, +b} Sp.And{r, x}:
      (r, said_true(i, choices, k, b, x))
    case Sl.Hint.gave_up{choices, +k, +b} Sp.And{r, x}:
      (r, said_true(i, choices, k, b, x))
    case Sl.Hint.headed{choices, +heads, +k, +b} Sp.And{r, x}:
      (r, {\{D.Instance: +book => +open => \{Sp.Headed.Of: +w => +ks => j => closed => +ec => +fit => ef => at => told => (+t1 = Of(D.Defs.keep(Fill(book, open, w), ks), V.Names.left(open, heads)); (%Equal.sym(Choices(), choices, t1, ec) : Sl.Headed.All(D.Instance{book, open}, _, heads, k, b); (ef, ((%ec : K.Yes(Sl.Choices.fit(_, open, Sl.Defs.names(book))); fit), w2 => y => (+cs = t1; (ks, ( %same_heads(book, ks, open, heads, Sl.Defs.is_opaque(book, k), w, w2, fit_distinct(cs, open, Sl.Defs.names(book), (%ec : K.Yes(Sl.Choices.fit(_, open, Sl.Defs.names(book))); fit)), in_of(cs, D.Instance{book, open}, w2, y)) : Heard(_, ks, k, b) heard(Sl.Headed.book(D.Instance{book, open}, w, ks, heads, k), ks, k, b, j, closed, at, told)))))))); \{}}; \{}} : @i2: D.Instance -> @x2: Sp.Headed.Of<i2, choices, heads, k, b> -> Sl.Headed.All(i2, choices, heads, k, b)}(i, x))
    case Sl.Hint.missing{Some{+by}, +k} Sp.And{n, c}:
      (named_by(Sl.Instance.book(i), by, k, n), c)
    case Sl.Hint.twice{Some{+by}, +k} Sp.And{n, c}:
      (named_by(Sl.Instance.book(i), by, k, n), c)
    case Sl.Hint.missing{None{}, _} no:
      K.ff(Sl.Hint.True(i, left, h, q), no)
    case Sl.Hint.twice{None{}, _} no:
      K.ff(Sl.Hint.True(i, left, h, q), no)
    case Sl.Hint.partial{_, _} no:
      K.ff(Sl.Hint.True(i, left, h, q), no)
    case Sl.Hint.fix{_, _} no:
      K.ff(Sl.Hint.True(i, left, h, q), no)
    case Sl.Hint.cut{_} no:
      K.ff(Sl.Hint.True(i, left, h, q), no)
    case Sl.Hint.fuel{_, _} no:
      K.ff(Sl.Hint.True(i, left, h, q), no)
    case Sl.Hint.open{_, _} no:
      K.ff(Sl.Hint.True(i, left, h, q), no)
    case Sl.Hint.guess{_, _, _} _:
      Unit{}

# What the names say
# ------------------

# what the trie of the names holds for a name of n defs
def Counted(n: Nat) -> Maybe<&2, Bool>:
  match n:
    case 0n:
      None{}
    case 1n:
      Some{False{}}
    case _:
      Some{True{}}

def counted_next(n: Nat) -> {Some{Ck.is_marked(Counted(n))} == Counted(1n+n) : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 1n+1n+_:
      {==}

def next_marked(n: Nat) -> {Ck.is_marked(Counted(1n+n)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def count_put(b: Bool, +n: Name(), +k: Name(), +s: Nm.Trie<Bool>, +c: Nat, +e: {Sd.Name.is_eq(n, k) == b : Bool}, ih: {Nm.Trie.get(Bool, k, s) == Counted(c) : Maybe<&2, Bool>}) ->
  {Nm.Trie.get(Bool, k, Nm.Trie.set(Bool, n, Some{Y.Marks.has(n, s)}, s)) == Counted(Sl.Defs.count.if(b, c)) : Maybe<&2, Bool>}:
  match b:
    case True{}:
      -t1 = Nm.Trie.get(Bool, k, Nm.Trie.set(Bool, k, Some{Y.Marks.has(k, s)}, s))
      %Equal.sym(Name(), n, k, Np.name.eq(n, k, e)) : {Nm.Trie.get(Bool, k, Nm.Trie.set(Bool, _, Some{Y.Marks.has(_, s)}, s)) == Counted(1n+c) : Maybe<&2, Bool>}
      %counted_next(c) : {t1 == _ : Maybe<&2, Bool>}
      %ih : {t1 == Some{Ck.is_marked(_)} : Maybe<&2, Bool>}
      Np.get.same(Bool, k, Some{Y.Marks.has(k, s)}, s)
    case False{}:
      %ih : {Nm.Trie.get(Bool, k, Nm.Trie.set(Bool, n, Some{Y.Marks.has(n, s)}, s)) == _ : Maybe<&2, Bool>}
      Np.get.other(Bool, k, n, Some{Y.Marks.has(n, s)}, s, Np.name.sym(n, k, e))

def Known(ds: Defs()) -> Nm.Trie<Bool>:
  V.Names.of(Sl.Defs.names(ds))

def get.name(c: Sl.Change, i: D.Instance) -> Maybe<&2, Bool>:
  Nm.Trie.get(Bool, Sl.Change.name(c), Known(Sl.Instance.book(i)))


def counted(ds: Defs(), +k: Name()) -> {Nm.Trie.get(Bool, k, Known(ds)) == Counted(Sl.Defs.count(ds, k)) : Maybe<&2, Bool>}:
  match ds:
    case Nil{}:
      Np.to.get(Bool, m => {m == None{} : Maybe<&2, Bool>}, k, Nm.Trie.empty{}, {==})
    case Con{Bk.Def{+n, T, _, _}, +rest}:
      count_put(Sd.Name.is_eq(n, k), n, k, Known(rest), Sl.Defs.count(rest, k), {==}, counted(rest, k))

def count_none(b: Bool, +c: Nat, -r: Bool, h: {Counted(Sl.Defs.count.if(b, c)) == None{} : Maybe<&2, Bool>}, go: {Counted(c) == None{} : Maybe<&2, Bool>} -> {r == False{} : Bool}) -> {Bool.or(b, r) == False{} : Bool}:
  match b:
    case True{}:
      Equal.trans(Bool, b, Ck.is_marked(Counted(1n+c)), False{}, Equal.sym(Bool, Ck.is_marked(Counted(1n+c)), b, next_marked(c)), Equal.cong(Maybe<&2, Bool>, Bool, m => Ck.is_marked(m), Counted(1n+c), None{}, h))
    case False{}:
      go(h)

# a name of no def is not among the names
def none_there(ds: Defs(), +k: Name(), h: {Counted(Sl.Defs.count(ds, k)) == None{} : Maybe<&2, Bool>}) -> {Th.Names.has(Sl.Defs.names(ds), k) == False{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, T, _, _}, +rest}:
      count_none(Sd.Name.is_eq(n, k), Sl.Defs.count(rest, k), Th.Names.has(Sl.Defs.names(rest), k), h, g => none_there(rest, k, g))

def count_twice(n: Nat, h: {Counted(n) == Some{True{}} : Maybe<&2, Bool>}) -> K.Yes(Nat.is_gt(n, 1n)):
  match n:
    case 0n:
      %h : {Sd.Maybe.holds(None{}) == Sd.Maybe.holds(_) : Bool}
      {==}
    case 1n:
      %h : {Sd.Maybe.holds(Some{False{}}) == Sd.Maybe.holds(_) : Bool}
      {==}
    case 1n+1n+_:
      {==}

# A def that names a misnamed one
# -------------------------------

# the defs of pre, the last one first, and then rest
def Onto(pre: Defs(), rest: Defs()) -> Defs():
  match pre:
    case Nil{}:
      rest
    case Con{d, more}:
      Onto(more, Con{d, rest})

def name_up(pre: Defs(), +rest: Defs(), +by: Name(), +k: Name(), +h: K.Yes(Sp.Defs.name_it(D.Defs.keep(rest, [by]), k))) -> K.Yes(Sp.Defs.name_it(D.Defs.keep(Onto(pre, rest), [by]), k)):
  match pre:
    case Nil{}:
      h
    case Con{Bk.Def{+n, +T, +v, +o}, more}:
      name_up(more, Con{Bk.Def{n, T, v, o}, rest}, by, k, By.bool(Th.Names.has([by], n), b => K.Yes(Sp.Defs.name_it(D.Defs.keep.if(b, Bk.Def{n, T, v, o}, D.Defs.keep(rest, [by])), k)), Bo.or.r(Bool.or(Sp.Term.names_it(T, k), Sp.Term.names_it(v, k)), Sp.Defs.name_it(D.Defs.keep(rest, [by]), k), h), h))

def bad_ok(+book: Defs(), +open: Names(), +by: Name(), m: V.Misnamed, h: K.Yes(Sp.Defs.name_it(D.Defs.keep(book, [by]), N.Misnamed.k(m))), ok: N.Misnamed.Ok(Known(book), m)) -> Sp.Hint.Ok(D.Instance{book, open}, V.Misnamed.hint(m, Some{by})):
  match m:
    case V.Misnamed{True{}, +k}:
      Sp.And{h, count_twice(Sl.Defs.count(book, k), (%counted(book, k) : {_ == Some{True{}} : Maybe<&2, Bool>}; ok))}
    case V.Misnamed{False{}, +k}:
      Sp.And{h, none_there(book, k, (%counted(book, k) : {_ == None{} : Maybe<&2, Bool>}; ok))}

type Bad.Named<-names: Nm.Trie<Bool>, -here: Bool, -m: V.Misnamed> is Data:
  Bad.Named{e: K.Yes(here), ok: N.Misnamed.Ok(names, m)}

def bad_last(-names: Nm.Trie<Bool>, a: Bool, -b: Bool, -m: V.Misnamed, x: N.Bad<names, b, None{}, m>) -> Bad.Named<names, Bool.or(a, b), m>:
  match x:
    case N.Bad.here{e, ok}:
      Bad.Named{Bo.or.r(a, b, e), ok}
    case N.Bad.rest{e}:
      K.ff(Bad.Named<names, Bool.or(a, b), m>, (%e : {Maybe.is_some(&2, V.Misnamed, None{}) == Maybe.is_some(&2, V.Misnamed, _) : Bool}; {==}))

def bad_def(+names: Nm.Trie<Bool>, +T: Bk.Term, +v: Bk.Term, +m: V.Misnamed, x: N.Bad<names, Sp.Term.names_it(T, N.Misnamed.k(m)), V.Term.bad(v, names, None{}), m>) -> Bad.Named<names, Bool.or(Sp.Term.names_it(T, N.Misnamed.k(m)), Sp.Term.names_it(v, N.Misnamed.k(m))), m>:
  match x:
    case N.Bad.here{e, ok}:
      Bad.Named{Bo.or.l(Sp.Term.names_it(T, N.Misnamed.k(m)), Sp.Term.names_it(v, N.Misnamed.k(m)), e), ok}
    case N.Bad.rest{e}:
      bad_last(names, Sp.Term.names_it(T, N.Misnamed.k(m)), Sp.Term.names_it(v, N.Misnamed.k(m)), m, N.term_bad(v, names, None{}, m, e))

def bad_some(+pre: Defs(), +rest: Defs(), +open: Names(), +k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +m: V.Misnamed,
  x: Bad.Named<Known(Onto(pre, Con{Bk.Def{k, T, v, o}, rest})), Bool.or(Sp.Term.names_it(T, N.Misnamed.k(m)), Sp.Term.names_it(v, N.Misnamed.k(m))), m>) ->
  Sp.Hint.Ok(D.Instance{Onto(pre, Con{Bk.Def{k, T, v, o}, rest}), open}, V.Misnamed.hint(m, Some{k})):
  match x:
    case Bad.Named{e, ok}:
      +t1 = N.Misnamed.k(m)
      bad_ok(Onto(pre, Con{Bk.Def{k, T, v, o}, rest}), open, k, m, name_up(pre, Con{Bk.Def{k, T, v, o}, rest}, k, t1, (%Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Np.name.refl(k)) : K.Yes(Sp.Defs.name_it(D.Defs.keep.if(Bool.or(_, False{}), Bk.Def{k, T, v, o}, D.Defs.keep(rest, [k])), t1)); Bo.or.l(Bool.or(Sp.Term.names_it(T, t1), Sp.Term.names_it(v, t1)), Sp.Defs.name_it(D.Defs.keep(rest, [k]), t1), e))), ok)

def Good(+i: D.Instance, m: Maybe<&2, Sl.Hint>) -> Data:
  Sp.Maybe.Every(Sl.Hint, m, h => Sp.Hint.Ok(i, h))

def Listed(+i: D.Instance, hs: List<&2, Sl.Hint>) -> Data:
  Sp.Every(Sl.Hint, hs, h => Sp.Hint.Ok(i, h))

def bad_all(rest: Defs(), +pre: Defs(), +open: Names()) -> Listed(D.Instance{Onto(pre, rest), open}, V.Hints.bad(rest, Known(Onto(pre, rest)))):
  match rest:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +more}:
      +t3 = bad_all(more, Con{Bk.Def{k, T, v, o}, pre}, open)
      +t1 = Onto(pre, Con{Bk.Def{k, T, v, o}, more})
      +names = Known(Onto(pre, rest))
      +t2 = V.Term.bad(T, names, V.Term.bad(v, names, None{}))
      {\{None: g2 => t3; \{Some: _ => g2 => Sp.And{g2, t3}; \{}}} : @h2: Maybe<&2, Sl.Hint> -> @g2: Good(D.Instance{Onto(pre, rest), open}, h2) -> Listed(D.Instance{Onto(pre, rest), open}, V.Hint.cons(h2, V.Hints.bad(more, names)))}(V.Hint.bad(t2, k), {\{None: e2 => Unit{}; \{Some: +m2 => e2 => bad_some(pre, more, open, k, T, v, o, m2, bad_def(Known(t1), T, v, m2, N.term_bad(T, Known(t1), V.Term.bad(v, Known(t1), None{}), m2, e2))); \{}}} : @m3: Maybe<&2, V.Misnamed> -> @e2: {V.Term.bad(T, Known(t1), V.Term.bad(v, Known(t1), None{})) == m3 : Maybe<&2, V.Misnamed>} -> Good(D.Instance{t1, open}, V.Hint.bad(m3, k))}(t2, {==}))

# Lists of true hints
# -------------------

def put_all(b: Bool, +i: D.Instance, -h: Sl.Hint, -rest: List<&2, Sl.Hint>, x: Sp.Hint.Ok(i, h), a: Listed(i, rest)) -> Listed(i, V.Hint.put(b, h, rest)):
  match b:
    case True{}:
      a
    case False{}:
      Sp.And{x, a}

def within_all(hs: List<&2, Sl.Hint>, +i: D.Instance, +s: Nm.Trie<Bool>, a: Listed(i, hs)) -> Listed(i, V.Hints.within(hs, s)):
  match hs a:
    case Nil{} _:
      Unit{}
    case Con{+h, +rest} Sp.And{x, b}:
      put_all(Bool.not(Y.Marks.has(V.Hint.name(h), s)), i, h, V.Hints.within(rest, s), x, within_all(rest, i, s, b))

def once_all(hs: List<&2, Sl.Hint>, +i: D.Instance, +seen: Nm.Trie<Bool>, a: Listed(i, hs)) -> Listed(i, V.Hints.once(hs, seen)):
  match hs a:
    case Nil{} _:
      Unit{}
    case Con{+h, +rest} Sp.And{x, b}:
      put_all(Y.Marks.has(V.Hint.key(h), seen), i, h, V.Hints.once(rest, Y.Marks.put(V.Hint.key(h), seen)), x, once_all(rest, i, Y.Marks.put(V.Hint.key(h), seen), b))

def append_all(hs: List<&2, Sl.Hint>, +i: D.Instance, +gs: List<&2, Sl.Hint>, a: Listed(i, hs), b: Listed(i, gs)) -> Listed(i, Te.append.of2(hs, gs)):
  match hs a:
    case Nil{} _:
      b
    case Con{_, +rest} Sp.And{x, c}:
      Sp.And{x, append_all(rest, i, gs, c, b)}

def said_if(r: Bool, +i: D.Instance, -choices: Choices(), -k: Name(), +c: Word(8n), e: {Te.refuses.to_u32(c) == r : Bool}, h: K.No(Sd.Byte.is_eq(c, Sd.Byte.from_u32(49))), x: Sp.Said.Of<i, choices, k, c>) ->
  Sp.Hint.Ok(i, V.Hint.said.if(r, choices, k, c)):
  match r:
    case True{}:
      Sp.And{e, x}
    case False{}:
      +t1 = Sd.Byte.to_u32(c)
      Sp.And{K.not.f(Bool.or(U32.is_eq(t1, 49), Te.refuses.to_u32(c)), Bo.or.no(U32.is_eq(t1, 49), Te.refuses.to_u32(c), By.bool.of(U32.is_eq(t1, 49), b => K.No(b), +e2 => (%h : {True{} == _ : Bool}; (%Equal.sym(Word(8n), c, Sd.Byte.from_u32(49), (%Dg.pad.low(8n, 24n, c) : {_ == Sd.Byte.from_u32(49) : Word(8n)}; Equal.cong(U32, Word(8n), n => Sd.Byte.from_u32(n), t1, 49, Q.eq.of(t1, 49, e2)))) : {True{} == Sd.Byte.is_eq(_, Sd.Byte.from_u32(49)) : Bool} {==})), e2 => {==}), e)), x}

# the part of the instance in the world w, and its choices
def Kept(i: D.Instance, w: Terms(), ks: Names()) -> Defs():
  D.Defs.keep(D.Instance.fill(i, w), ks)

def Chosen(+i: D.Instance, w: Terms(), ks: Names()) -> Choices():
  Of(Kept(i, w, ks), Sl.Instance.open(i))

# js: the names of a part, and the ones in it that no def of the book has
def said_part(-i: D.Instance, +w: Terms(), +js: Names(), -ds: Defs(), -k: Name(), -b: Word(8n), +j: Nat, +ej: {ds == Kept(i, w, js) : Defs()}, closed: K.Yes(Sl.Defs.within(ds, js)),
  fit: K.Yes(Sl.Choices.fit(Of(ds, Sl.Instance.open(i)), Sl.Instance.open(i), Te.names.book(i))), at: Sp.Def.At<ds, j, k>, told: Sl.Told<ds, j, b>) -> Sp.Said.Of<i, Of(ds, Sl.Instance.open(i)), k, b>:
  Sp.Said.Of{w, js, j, (%ej : K.Yes(Sl.Defs.within(_, js)); closed), (%ej : {Of(ds, Sl.Instance.open(i)) == Of(_, Sl.Instance.open(i)) : Choices()}; {==}), fit,
    (%ej : Sp.Def.At<_, j, k>; at), (%ej : Sl.Told<_, j, b>; told)}

def Whys(-ds: Defs(), why: List<&2, V.Why>) -> Data:
  Sp.Every(V.Why, why, y => Sp.Why.Ok(ds, y))

def said_all(why: List<&2, V.Why>, +s: Nm.Trie<Bool>, +rest: List<&2, Sl.Hint>, +i: D.Instance, +w: Terms(), +ks: Names(), +js: Names(), +ej: {Kept(i, w, ks) == Kept(i, w, js) : Defs()}, +closed: K.Yes(Sl.Defs.within(Kept(i, w, ks), js)),
  +fit: K.Yes(Sl.Choices.fit(Chosen(i, w, ks), Sl.Instance.open(i), Te.names.book(i))), x: Whys(Kept(i, w, ks), why), a: Listed(i, rest)) -> Listed(i, V.Whys.hints(why, Chosen(i, w, ks), s, rest)):
  match why x:
    case Nil{} _:
      a
    case Con{V.Why{+j, +k, +b}, +more} Sp.And{y, z}:
      said_all(more, s, V.Why.put.hint(Y.Marks.has(k, s), Chosen(i, w, ks), k, b, rest), i, w, ks, js, ej, closed, fit, z, {\{True: \{Sp.And: at => \{Sp.And: h => told => Sp.And{said_if(Te.refuses.to_u32(b), i, Chosen(i, w, ks), k, b, {==}, h, said_part(i, w, js, Kept(i, w, ks), k, b, j, ej, closed, fit, at, told)), a}; \{}}; \{}}; \{False: _ => a; \{}}} : @is_in2: Bool -> @x2: Sp.Why.Ok(Kept(i, w, ks), V.Why{j, k, b}) -> Listed(i, V.Why.put.hint(is_in2, Chosen(i, w, ks), k, b, rest))}(Y.Marks.has(k, s), y))

def Closed(+i: D.Instance, w: Terms(), +ks: Names()) -> Bool:
  Cl.Defs.closed(Kept(i, w, ks), V.Marks.of(ks), Known(Sl.Instance.book(i)))

def Fits(+i: D.Instance, w: Terms(), ks: Names()) -> Bool:
  Sl.Choices.fit(Chosen(i, w, ks), Sl.Instance.open(i), Te.names.book(i))

def true_not(-A: Type, -b: Bool, h: {b == True{} : Bool}, e: {b == False{} : Bool}) -> A:
  K.ft(A, Equal.trans(Bool, True{}, b, False{}, Equal.sym(Bool, b, True{}, h), e))

def known_if(n: Nat, +ds: Defs(), +k: Name(), +e: {Sl.Defs.count(ds, k) == n : Nat}, h: {Th.Names.has(Sl.Defs.names(ds), k) == True{} : Bool}) -> {Y.Marks.has(k, Known(ds)) == True{} : Bool}:
  match n:
    case 0n:
      true_not({Y.Marks.has(k, Known(ds)) == True{} : Bool}, Th.Names.has(Sl.Defs.names(ds), k), h, none_there(ds, k, Equal.cong(Nat, Maybe<&2, Bool>, m => Counted(m), Sl.Defs.count(ds, k), 0n, e)))
    case 1n++p:
      Equal.trans(Bool, Y.Marks.has(k, Known(ds)), Ck.is_marked(Counted(1n+p)), True{},
        Equal.cong(Maybe<&2, Bool>, Bool, m => Ck.is_marked(m), Nm.Trie.get(Bool, k, Known(ds)), Counted(1n+p), Equal.trans(Maybe<&2, Bool>, Nm.Trie.get(Bool, k, Known(ds)), Counted(Sl.Defs.count(ds, k)), Counted(1n+p),
          counted(ds, k), Equal.cong(Nat, Maybe<&2, Bool>, m => Counted(m), Sl.Defs.count(ds, k), 1n+p, e))), next_marked(p))
def is_known(+ds: Defs(), +k: Name(), h: {Th.Names.has(Sl.Defs.names(ds), k) == True{} : Bool}) -> {Y.Marks.has(k, Known(ds)) == True{} : Bool}:
  known_if(Sl.Defs.count(ds, k), ds, k, {==}, h)

def marked_all(ds: Defs(), +names: Nm.Trie<Bool>, +all: Defs(), +en: {names == Known(all) : Nm.Trie<Bool>}, +h: K.Yes(Te.within.names2(ds, all))) -> O.Marked(ds, names):
  match ds:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+k, T, _, _}, +more}:
      Sp.And{
        (%Equal.sym(Nm.Trie<Bool>, names, Known(all), en) : K.Yes(Y.Marks.has(k, _)); is_known(all, k, K.and.l(Te.has.names(all, k), Te.within.names2(more, all), h))),
        marked_all(more, names, all, en, K.and.r(Te.has.names(all, k), Te.within.names2(more, all), h))}

def fill_names(ds: Defs(), +open: Names(), +w: Terms()) -> {Sl.Defs.names(Fill(ds, open, w)) == Sl.Defs.names(ds) : Names()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, T, _, _}, +more}:
      Equal.cong(Names(), Names(), x => Con{k, x}, Sl.Defs.names(Fill(more, open, w)), Sl.Defs.names(more), fill_names(more, open, w))

def Outer(+i: D.Instance, w: Terms(), +ks: Names()) -> Names():
  O.Defs.out(Kept(i, w, ks), Known(Sl.Instance.book(i)), ks)

def outer_keep(i: D.Instance, +w: Terms(), +ks: Names()) -> {Kept(i, w, ks) == Kept(i, w, Outer(i, w, ks)) : Defs()}:
  match i:
    case D.Instance{+book, +open}:
      Equal.sym(Defs(), Kept(i, w, Outer(i, w, ks)), Kept(i, w, ks),
        O.keep_same(Fill(book, open, w), Kept(i, w, ks), Known(book), ks,
          marked_all(Fill(book, open, w), Known(book), book, {==},
            (%Equal.sym(Names(), Sl.Defs.names(Fill(book, open, w)), Sl.Defs.names(book), fill_names(book, open, w)) : K.Yes(Th.Names.within(_, Sl.Defs.names(book))); O.in_self(Sl.Defs.names(book))))))

def outer_within(+i: D.Instance, +w: Terms(), +ks: Names(), c: K.Yes(Closed(i, w, ks))) -> K.Yes(Sl.Defs.within(Kept(i, w, ks), Outer(i, w, ks))):
  +t1 = Outer(i, w, ks)
  O.defs_within(Kept(i, w, ks), ks, Known(Sl.Instance.book(i)), ks, t1, O.defs_tail(Kept(i, w, ks), Known(Sl.Instance.book(i)), ks, t1, O.in_self(t1)), c, O.in_self(t1))

def or_no_r(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      K.ft({b == False{} : Bool}, h)
    case False{}:
      h

def no_or(a: Bool, -b: Bool, h: {a == False{} : Bool}, g: {b == False{} : Bool}) -> {Bool.or(a, b) == False{} : Bool}:
  match a:
    case True{}:
      K.ft({a == False{} : Bool}, h)
    case False{}:
      g

def or_no_l(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      {==}

def not_is(a: Bool, h: {Bool.not(a) == True{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      K.ff({a == False{} : Bool}, h)
    case False{}:
      {==}
