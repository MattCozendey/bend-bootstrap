import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../solver_contract/spec.bend as Contract
import ../../impl.bend as S
import ../../spec.bend as D
import ../../laws.bend as Old
import ../laws.bend as L
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../rest.bend as Y
import ../../../Compiler/shared/wasm/numop.bend as Q
import ./solver_closed.bend as Cl
import ./read_letter.bend as Rl
import ./solver_check.bend as Ck
import ./solver_every.bend as E
import ./solver_names.bend as N
import ./solver_out.bend as O
import ./solver_run.bend as Rn
import ./solver_whole.bend as Wh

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

def not_same(a: Bool, h: {a == False{} : Bool}) -> {Bool.not(a) == True{} : Bool}:
  match a:
    case True{}:
      K.ft({False{} == True{} : Bool}, h)
    case False{}:
      {==}

def not_is(a: Bool, h: {Bool.not(a) == True{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def or_no_l(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      {==}

def or_no_r(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      K.ft({b == False{} : Bool}, h)
    case False{}:
      h

def no_or(a: Bool, -b: Bool, h: {a == False{} : Bool}, g: {b == False{} : Bool}) -> {Bool.or(a, b) == False{} : Bool}:
  match a:
    case True{}:
      K.ft({True{} == False{} : Bool}, h)
    case False{}:
      g

# one name is in ks, and the other one is not
def differ_if(b: Bool, +ks: Names(), +k: Name(), +j: Name(), +e: {Sd.Name.is_eq(k, j) == b : Bool}, hk: {Th.Names.has(ks, k) == False{} : Bool}, hj: {Th.Names.has(ks, j) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Equal.trans(Bool, True{}, Th.Names.has(ks, k), False{}, (%Equal.sym(Name(), k, j, Np.name.eq(k, j, e)) : {True{} == Th.Names.has(ks, _) : Bool}; Equal.sym(Bool, Th.Names.has(ks, j), True{}, hj)), hk)
    case False{}:
      {==}

def differ(+ks: Names(), +k: Name(), +j: Name(), hk: {Th.Names.has(ks, k) == False{} : Bool}, hj: {Th.Names.has(ks, j) == True{} : Bool}) -> {Sd.Name.is_eq(k, j) == False{} : Bool}:
  differ_if(Sd.Name.is_eq(k, j), ks, k, j, {==}, hk, hj)

# a name that is not there is not there after a drop
def drop_none.if(b: Bool, +j: Name(), +rest: Names(), +k: Name(), h: {Th.Names.has(rest, k) == False{} : Bool}, g: {Sd.Name.is_eq(j, k) == False{} : Bool}) -> {Th.Names.has(Sl.Names.drop.if(b, j, rest), k) == False{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      no_or(Sd.Name.is_eq(j, k), Th.Names.has(rest, k), g, h)

def drop_none(ks: Names(), +d: Name(), +k: Name(), +h: {Th.Names.has(ks, k) == False{} : Bool}) -> {Th.Names.has(Sl.Names.drop(ks, d), k) == False{} : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      drop_none.if(Sd.Name.is_eq(j, d), j, Sl.Names.drop(rest, d), k, drop_none(rest, d, k, or_no_r(Sd.Name.is_eq(j, k), Th.Names.has(rest, k), h)), or_no_l(Sd.Name.is_eq(j, k), Th.Names.has(rest, k), h))

# the dropped name is gone
def drop_gone.if(b: Bool, +j: Name(), +rest: Names(), +k: Name(), +e: {Sd.Name.is_eq(j, k) == b : Bool}, h: {Th.Names.has(rest, k) == False{} : Bool}) -> {Th.Names.has(Sl.Names.drop.if(b, j, rest), k) == False{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      no_or(Sd.Name.is_eq(j, k), Th.Names.has(rest, k), e, h)

def drop_gone(ks: Names(), +k: Name()) -> {Th.Names.has(Sl.Names.drop(ks, k), k) == False{} : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      drop_gone.if(Sd.Name.is_eq(j, k), j, Sl.Names.drop(rest, k), k, {==}, drop_gone(rest, k))

def fit_apart(cs: Choices(), +open: Names(), +names: Names(), +k: Name(), +hk: {Th.Names.has(open, k) == False{} : Bool}, +h: {Sl.Choices.fit(cs, open, names) == True{} : Bool}) -> {Apart(cs, k) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{Sl.Choice{+j, +v}, +rest}:
      K.and.i(Bool.not(Sd.Name.is_eq(k, j)), Apart(rest, k),
        not_same(Sd.Name.is_eq(k, j), differ(open, k, j, hk, K.and.l(Th.Names.has(open, j), Th.Names.has(names, j), K.and.l(Bool.and(Th.Names.has(open, j), Th.Names.has(names, j)), Sl.Choices.fit(rest, Sl.Names.drop(open, j), names), h)))),
        fit_apart(rest, Sl.Names.drop(open, j), names, k, drop_none(open, j, k, hk), K.and.r(Bool.and(Th.Names.has(open, j), Th.Names.has(names, j)), Sl.Choices.fit(rest, Sl.Names.drop(open, j), names), h)))

def fit_distinct(cs: Choices(), +open: Names(), +names: Names(), +h: {Sl.Choices.fit(cs, open, names) == True{} : Bool}) -> {Distinct(cs) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{Sl.Choice{+j, +v}, +rest}:
      +g = K.and.r(Bool.and(Th.Names.has(open, j), Th.Names.has(names, j)), Sl.Choices.fit(rest, Sl.Names.drop(open, j), names), h)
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

def one_in(-i: S.Instance, -w: Terms(), -k: Name(), -v: Bk.Term, x: Sl.Choice.In(i, w, Sl.Choice{k, v})) -> Body<D.Instance.fill(i, w), k, v>:
  (_, y) = x
  (d, z) = y
  (get, e) = z
  Body{d, get, e}

def in_of(cs: Choices(), -i: S.Instance, -w: Terms(), x: Sl.Choices.In(i, w, cs)) -> In(cs, D.Instance.fill(i, w)):
  match cs:
    case Nil{}:
      Unit{}
    case Con{Sl.Choice{k, v}, rest}:
      (a, b) = x
      Sp.And{one_in(i, w, k, v, a), in_of(rest, i, w, b)}

def get_past(b: Bool, -d: Bk.Def, -r: Maybe<Bk.Def>, h: {b == False{} : Bool}) -> {Ev.Book.get.if(b, d, r) == r : Maybe<Bk.Def>}:
  match b:
    case True{}:
      K.ft({Some{d} == r : Maybe<Bk.Def>}, h)
    case False{}:
      {==}

def body_past(+n: Name(), -T: Bk.Term, -u: Bk.Term, -o: Bool, -rest: Defs(), +k: Name(), -v: Bk.Term, h: {Sd.Name.is_eq(n, k) == False{} : Bool}, x: Body<Con{Bk.Def{n, T, u, o}, rest}, k, v>) -> Body<rest, k, v>:
  match x:
    case Body{d, get, e}:
      Body{d, (%get_past(Sd.Name.is_eq(n, k), Bk.Def{n, T, u, o}, Ev.Book.get(rest, k), h) : {_ == Some{d} : Maybe<Bk.Def>}; get), e}

def in_past(cs: Choices(), +n: Name(), -T: Bk.Term, -u: Bk.Term, -o: Bool, -rest: Defs(), +h: {Apart(cs, n) == True{} : Bool}, x: In(cs, Con{Bk.Def{n, T, u, o}, rest})) -> In(cs, rest):
  match cs x:
    case Nil{} _:
      Unit{}
    case Con{Sl.Choice{+k, v}, +more} Sp.And{a, b}:
      Sp.And{body_past(n, T, u, o, rest, k, v, not_is(Sd.Name.is_eq(n, k), K.and.l(Bool.not(Sd.Name.is_eq(n, k)), Apart(more, n), h)), a), in_past(more, n, T, u, o, rest, K.and.r(Bool.not(Sd.Name.is_eq(n, k)), Apart(more, n), h), b)}

def Of(ds: Defs(), open: Names()) -> Choices():
  V.Choices.of(ds, open)

# the choices of defs of ks are of names of ks that are open
def apart_if(a: Bool, b: Bool, +open: Names(), +n: Name(), +k: Name(), T: Bk.Term, +v: Bk.Term, o: Bool, +more: Defs(), +eb: {Th.Names.has(open, n) == b : Bool},
  ne: {Bool.and(a, b) == True{} : Bool} -> {Sd.Name.is_eq(k, n) == False{} : Bool}, h: {Apart(Of(more, open), k) == True{} : Bool}) -> {Apart(Of(D.Defs.keep.if(a, Bk.Def{n, T, v, o}, more), open), k) == True{} : Bool}:
  match a b:
    case False{} _:
      h
    case True{} True{}:
      %Equal.sym(Bool, Th.Names.has(open, n), True{}, eb) : {Apart(V.Choices.if(_, n, v, Of(more, open)), k) == True{} : Bool}
      K.and.i(Bool.not(Sd.Name.is_eq(k, n)), Apart(Of(more, open), k), not_same(Sd.Name.is_eq(k, n), ne({==})), h)
    case True{} False{}:
      %Equal.sym(Bool, Th.Names.has(open, n), False{}, eb) : {Apart(V.Choices.if(_, n, v, Of(more, open)), k) == True{} : Bool}
      h

def other(b: Bool, +ks: Names(), +open: Names(), +k: Name(), +n: Name(), +e: {Sd.Name.is_eq(k, n) == b : Bool}, no: {Bool.and(Th.Names.has(ks, k), Th.Names.has(open, k)) == False{} : Bool}, h: {Bool.and(Th.Names.has(ks, n), Th.Names.has(open, n)) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Equal.trans(Bool, True{}, Bool.and(Th.Names.has(ks, k), Th.Names.has(open, k)), False{},
        (%Equal.sym(Name(), k, n, Np.name.eq(k, n, e)) : {True{} == Bool.and(Th.Names.has(ks, _), Th.Names.has(open, _)) : Bool}; Equal.sym(Bool, Bool.and(Th.Names.has(ks, n), Th.Names.has(open, n)), True{}, h)), no)
    case False{}:
      {==}

# k is not in ks, or not open
def apart_kept(ds: Defs(), +ks: Names(), +open: Names(), +k: Name(), +no: {Bool.and(Th.Names.has(ks, k), Th.Names.has(open, k)) == False{} : Bool}) -> {Apart(Of(D.Defs.keep(ds, ks), open), k) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      apart_if(Th.Names.has(ks, n), Th.Names.has(open, n), open, n, k, T, v, o, D.Defs.keep(rest, ks), {==},
        h => other(Sd.Name.is_eq(k, n), ks, open, k, n, {==}, no, h), apart_kept(rest, ks, open, k, no))

def world_past(b: Bool, -x: Bk.Term, -r: Bk.Term, h: {b == False{} : Bool}) -> {D.World.body.if(b, x, r) == r : Bk.Term}:
  match b:
    case True{}:
      K.ft({x == r : Bk.Term}, h)
    case False{}:
      {==}

def body_closed(open: Names(), w: Terms(), +k: Name(), +v: Bk.Term, +h: {Th.Names.has(open, k) == False{} : Bool}) -> {D.World.body(open, w, k, v) == v : Bk.Term}:
  match open w:
    case Nil{} _:
      {==}
    case Con{_, _} Nil{}:
      {==}
    case Con{+n, +names} Con{+x, +xs}:
      Equal.trans(Bk.Term, D.World.body.if(Sd.Name.is_eq(n, k), x, D.World.body(names, xs, k, v)), D.World.body(names, xs, k, v), v,
        world_past(Sd.Name.is_eq(n, k), x, D.World.body(names, xs, k, v), or_no_l(Sd.Name.is_eq(n, k), Th.Names.has(names, k), h)),
        body_closed(names, xs, k, v, or_no_r(Sd.Name.is_eq(n, k), Th.Names.has(names, k), h)))

def some_body(m: Maybe<Bk.Def>) -> Bk.Term:
  match m:
    case Some{d}:
      Sl.Def.body(d)
    case None{}:
      Bk.Term.Rfl{}

# the first def is the one of its name
def body_here(+k: Name(), -T: Bk.Term, -u: Bk.Term, -o: Bool, -rest: Defs(), -v: Bk.Term, x: Body<Con{Bk.Def{k, T, u, o}, rest}, k, v>) -> {u == v : Bk.Term}:
  match x:
    case Body{d, get, e}:
      Equal.trans(Bk.Term, u, Sl.Def.body(d), v,
        Equal.cong(Maybe<Bk.Def>, Bk.Term, m => some_body(m), Some{Bk.Def{k, T, u, o}}, Some{d},
          (%Np.name.refl(k) : {Ev.Book.get.if(_, Bk.Def{k, T, u, o}, Ev.Book.get(rest, k)) == Some{d} : Maybe<Bk.Def>}; get)), e)

def Fill(ds: Defs(), open: Names(), w: Terms()) -> Defs():
  D.Defs.fill(ds, open, w)

def same_open(+k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +open: Names(), +w: Terms(), +w2: Terms(), -more: Defs(), +kept: Defs(), +kept2: Defs(),
  +di: {Distinct(Con{Sl.Choice{k, D.World.body(open, w, k, v)}, Of(kept, open)}) == True{} : Bool},
  x: In(Con{Sl.Choice{k, D.World.body(open, w, k, v)}, Of(kept, open)}, Con{Bk.Def{k, T, D.World.body(open, w2, k, v), o}, more}),
  go: {Distinct(Of(kept, open)) == True{} : Bool} -> In(Of(kept, open), more) -> {kept == kept2 : Defs()}
) -> {Con{Bk.Def{k, T, D.World.body(open, w, k, v), o}, kept} == Con{Bk.Def{k, T, D.World.body(open, w2, k, v), o}, kept2} : Defs()}:
  match x:
    case Sp.And{a, b}:
      %body_here(k, T, D.World.body(open, w2, k, v), o, more, D.World.body(open, w, k, v), a) : {Con{Bk.Def{k, T, _, o}, kept} == Con{Bk.Def{k, T, D.World.body(open, w2, k, v), o}, kept2} : Defs()}
      %go(K.and.r(Apart(Of(kept, open), k), Distinct(Of(kept, open)), di), in_past(Of(kept, open), k, T, D.World.body(open, w2, k, v), o, more, K.and.l(Apart(Of(kept, open), k), Distinct(Of(kept, open)), di), b)) :
        {Con{Bk.Def{k, T, D.World.body(open, w2, k, v), o}, kept} == Con{Bk.Def{k, T, D.World.body(open, w2, k, v), o}, _} : Defs()}
      {==}

def same_shut(+k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +open: Names(), +w: Terms(), +w2: Terms(), +kept: Defs(), +kept2: Defs(), +no: {Th.Names.has(open, k) == False{} : Bool}, e: {kept == kept2 : Defs()}) ->
  {Con{Bk.Def{k, T, D.World.body(open, w, k, v), o}, kept} == Con{Bk.Def{k, T, D.World.body(open, w2, k, v), o}, kept2} : Defs()}:
  %e : {Con{Bk.Def{k, T, D.World.body(open, w, k, v), o}, kept} == Con{Bk.Def{k, T, D.World.body(open, w2, k, v), o}, _} : Defs()}
  Equal.cong(Bk.Term, Defs(), u => Con{Bk.Def{k, T, u, o}, kept}, D.World.body(open, w, k, v), D.World.body(open, w2, k, v),
    Equal.trans(Bk.Term, D.World.body(open, w, k, v), v, D.World.body(open, w2, k, v), body_closed(open, w, k, v, no), Equal.sym(Bk.Term, D.World.body(open, w2, k, v), v, body_closed(open, w2, k, v, no))))

# one def of the part. a: its name is in ks. b: it is a hole
def same_if(a: Bool, b: Bool, +k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +open: Names(), +w: Terms(), +w2: Terms(), -more: Defs(), +kept: Defs(), +kept2: Defs(), +eb: {Th.Names.has(open, k) == b : Bool},
  apart: {Bool.and(a, b) == False{} : Bool} -> {Apart(Of(kept, open), k) == True{} : Bool},
  +di: {Distinct(Of(D.Defs.keep.if(a, Bk.Def{k, T, D.World.body(open, w, k, v), o}, kept), open)) == True{} : Bool},
  x: In(Of(D.Defs.keep.if(a, Bk.Def{k, T, D.World.body(open, w, k, v), o}, kept), open), Con{Bk.Def{k, T, D.World.body(open, w2, k, v), o}, more}),
  go: {Distinct(Of(kept, open)) == True{} : Bool} -> In(Of(kept, open), more) -> {kept == kept2 : Defs()}
) -> {D.Defs.keep.if(a, Bk.Def{k, T, D.World.body(open, w, k, v), o}, kept) == D.Defs.keep.if(a, Bk.Def{k, T, D.World.body(open, w2, k, v), o}, kept2) : Defs()}:
  match a b:
    case False{} _:
      go(di, in_past(Of(kept, open), k, T, D.World.body(open, w2, k, v), o, more, apart({==}), x))
    case True{} False{}:
      same_shut(k, T, v, o, open, w, w2, kept, kept2, eb,
        go((%eb : {Distinct(V.Choices.if(_, k, D.World.body(open, w, k, v), Of(kept, open))) == True{} : Bool}; di),
          in_past(Of(kept, open), k, T, D.World.body(open, w2, k, v), o, more, apart({==}), (%eb : In(V.Choices.if(_, k, D.World.body(open, w, k, v), Of(kept, open)), Con{Bk.Def{k, T, D.World.body(open, w2, k, v), o}, more}); x))))
    case True{} True{}:
      same_open(k, T, v, o, open, w, w2, more, kept, kept2,
        (%eb : {Distinct(V.Choices.if(_, k, D.World.body(open, w, k, v), Of(kept, open))) == True{} : Bool}; di),
        (%eb : In(V.Choices.if(_, k, D.World.body(open, w, k, v), Of(kept, open)), Con{Bk.Def{k, T, D.World.body(open, w2, k, v), o}, more}); x), go)

# worlds that agree on the holes of the part have the same part
def same_part(ds: Defs(), +ks: Names(), +open: Names(), +w: Terms(), +w2: Terms(), +di: {Distinct(Of(D.Defs.keep(Fill(ds, open, w), ks), open)) == True{} : Bool}, x: In(Of(D.Defs.keep(Fill(ds, open, w), ks), open), Fill(ds, open, w2))) ->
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
  Sigma<{Sl.Defs.within(ds, ks) == True{} : Bool}, _ => Sigma<Nat, j => Sigma<Sl.Def.at(ds, j, k), _ => Sl.Told<ds, j, b>>>>

def heard(+ds: Defs(), +ks: Names(), -k: Name(), -b: Word(8n), j: Nat, closed: {Sl.Defs.within(ds, ks) == True{} : Bool}, at: Sp.Def.At<ds, j, k>, told: Sl.Told<ds, j, b>) -> Heard(ds, ks, k, b):
  match at:
    case Sp.Def.At{d, get, name}:
      (closed, (j, ((d, (get, name)), told)))

# book: the instance's. w: the world in which the core was asked. w2: another one
def said_in(+book: Defs(), +open: Names(), +w: Terms(), +ks: Names(), +k: Name(), -b: Word(8n), +j: Nat,
  +closed: {Sl.Defs.within(D.Defs.keep(Fill(book, open, w), ks), ks) == True{} : Bool},
  +fit: {Sl.Choices.fit(Of(D.Defs.keep(Fill(book, open, w), ks), open), open, Sl.Defs.names(book)) == True{} : Bool},
  +at: Sp.Def.At<D.Defs.keep(Fill(book, open, w), ks), j, k>, +told: Sl.Told<D.Defs.keep(Fill(book, open, w), ks), j, b>,
  w2: Terms(), x: Sl.Choices.In(S.Instance{book, open}, w2, Of(D.Defs.keep(Fill(book, open, w), ks), open))) -> Sl.Answered.In(S.Instance{book, open}, w2, k, b):
  (ks, (
    %same_part(book, ks, open, w, w2, fit_distinct(Of(D.Defs.keep(Fill(book, open, w), ks), open), open, Sl.Defs.names(book), fit), in_of(Of(D.Defs.keep(Fill(book, open, w), ks), open), S.Instance{book, open}, w2, x)) : Heard(_, ks, k, b)
    heard(D.Defs.keep(Fill(book, open, w), ks), ks, k, b, j, closed, at, told)))

def said_all_in(+book: Defs(), +open: Names(), +w: Terms(), +ks: Names(), +k: Name(), -b: Word(8n), +j: Nat,
  +closed: {Sl.Defs.within(D.Defs.keep(Fill(book, open, w), ks), ks) == True{} : Bool},
  +fit: {Sl.Choices.fit(Of(D.Defs.keep(Fill(book, open, w), ks), open), open, Sl.Defs.names(book)) == True{} : Bool},
  +at: Sp.Def.At<D.Defs.keep(Fill(book, open, w), ks), j, k>, +told: Sl.Told<D.Defs.keep(Fill(book, open, w), ks), j, b>) ->
  Sl.Answered.All(S.Instance{book, open}, Of(D.Defs.keep(Fill(book, open, w), ks), open), k, b):
  (fit, w2 => y => said_in(book, open, w, ks, k, b, j, closed, fit, at, told, w2, y))

def said_true(i: S.Instance, -choices: Choices(), +k: Name(), -b: Word(8n), x: Sp.Said.Of<i, choices, k, b>) -> Sl.Answered.All(i, choices, k, b):
  match i x:
    case S.Instance{+book, +open} Sp.Said.Of{+w, +ks, +j, +closed, +ec, +fit, +at, +told}:
      %Equal.sym(Choices(), choices, Of(D.Defs.keep(Fill(book, open, w), ks), open), ec) : Sl.Answered.All(S.Instance{book, open}, _, k, b)
      said_all_in(book, open, w, ks, k, b, j, closed, (%ec : {Sl.Choices.fit(_, open, Sl.Defs.names(book)) == True{} : Bool}; fit), at, told)

def named_by(+ds: Defs(), +by: Name(), +k: Name(), +h: {Sp.Defs.name_it(D.Defs.keep(ds, [by]), k) == True{} : Bool}) -> Sl.Uses(ds, by, k):
  ks => w => N.defs_named_within(D.Defs.keep(ds, [by]), ks, k, w, h)

def hint_true(+i: S.Instance, h: Sl.Hint, -left: U32, -q: S.Question, ok: Sp.Hint.Ok(i, h)) -> Sl.Hint.True(i, left, h, q):
  match h ok:
    case Sl.Hint.refused{choices, +k, +b} Sp.And{r, x}:
      (r, said_true(i, choices, k, b, x))
    case Sl.Hint.gave_up{choices, +k, +b} Sp.And{r, x}:
      (r, said_true(i, choices, k, b, x))
    case Sl.Hint.missing{Some{+by}, +k} Sp.And{n, c}:
      (named_by(Old.Instance.book(i), by, k, n), c)
    case Sl.Hint.twice{Some{+by}, +k} Sp.And{n, c}:
      (named_by(Old.Instance.book(i), by, k, n), c)
    case Sl.Hint.missing{None{}, k} no:
      K.ff(Sl.Hint.True(i, left, Sl.Hint.missing{None{}, k}, q), no)
    case Sl.Hint.twice{None{}, k} no:
      K.ff(Sl.Hint.True(i, left, Sl.Hint.twice{None{}, k}, q), no)
    case Sl.Hint.partial{filled, next} no:
      K.ff(Sl.Hint.True(i, left, Sl.Hint.partial{filled, next}, q), no)
    case Sl.Hint.fix{changed, next} no:
      K.ff(Sl.Hint.True(i, left, Sl.Hint.fix{changed, next}, q), no)
    case Sl.Hint.cut{choices} no:
      K.ff(Sl.Hint.True(i, left, Sl.Hint.cut{choices}, q), no)
    case Sl.Hint.fuel{k, units} no:
      K.ff(Sl.Hint.True(i, left, Sl.Hint.fuel{k, units}, q), no)
    case Sl.Hint.open{at, tag} no:
      K.ff(Sl.Hint.True(i, left, Sl.Hint.open{at, tag}, q), no)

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
  {Nm.Trie.get(Bool, k, Nm.Trie.set(Bool, n, Some{Y.Marks.has(n, s)}, s)) == Counted(Old.Defs.count.if(b, c)) : Maybe<&2, Bool>}:
  match b:
    case True{}:
      %Equal.sym(Name(), n, k, Np.name.eq(n, k, e)) : {Nm.Trie.get(Bool, k, Nm.Trie.set(Bool, _, Some{Y.Marks.has(_, s)}, s)) == Counted(1n+c) : Maybe<&2, Bool>}
      Equal.trans(Maybe<&2, Bool>, Nm.Trie.get(Bool, k, Nm.Trie.set(Bool, k, Some{Y.Marks.has(k, s)}, s)), Some{Y.Marks.has(k, s)}, Counted(1n+c), Np.get.same(Bool, k, Some{Y.Marks.has(k, s)}, s),
        Equal.trans(Maybe<&2, Bool>, Some{Y.Marks.has(k, s)}, Some{Ck.is_marked(Counted(c))}, Counted(1n+c),
          Equal.cong(Maybe<&2, Bool>, Maybe<&2, Bool>, m => Some{Ck.is_marked(m)}, Nm.Trie.get(Bool, k, s), Counted(c), ih), counted_next(c)))
    case False{}:
      Equal.trans(Maybe<&2, Bool>, Nm.Trie.get(Bool, k, Nm.Trie.set(Bool, n, Some{Y.Marks.has(n, s)}, s)), Nm.Trie.get(Bool, k, s), Counted(c),
        Np.get.other(Bool, k, n, Some{Y.Marks.has(n, s)}, s, Np.name.sym(n, k, e)), ih)

def Known(ds: Defs()) -> Nm.Trie<Bool>:
  V.Names.of(Sl.Defs.names(ds))

def counted(ds: Defs(), +k: Name()) -> {Nm.Trie.get(Bool, k, Known(ds)) == Counted(Old.Defs.count(ds, k)) : Maybe<&2, Bool>}:
  match ds:
    case Nil{}:
      Np.to.get(Bool, m => {m == None{} : Maybe<&2, Bool>}, k, Nm.Trie.empty{}, {==})
    case Con{Bk.Def{+n, T, v, o}, +rest}:
      count_put(Sd.Name.is_eq(n, k), n, k, Known(rest), Old.Defs.count(rest, k), {==}, counted(rest, k))

def count_none(b: Bool, +c: Nat, -r: Bool, h: {Counted(Old.Defs.count.if(b, c)) == None{} : Maybe<&2, Bool>}, go: {Counted(c) == None{} : Maybe<&2, Bool>} -> {r == False{} : Bool}) -> {Bool.or(b, r) == False{} : Bool}:
  match b:
    case True{}:
      Equal.trans(Bool, True{}, Ck.is_marked(Counted(1n+c)), False{}, Equal.sym(Bool, Ck.is_marked(Counted(1n+c)), True{}, next_marked(c)), Equal.cong(Maybe<&2, Bool>, Bool, m => Ck.is_marked(m), Counted(1n+c), None{}, h))
    case False{}:
      go(h)

# a name of no def is not among the names
def none_there(ds: Defs(), +k: Name(), h: {Counted(Old.Defs.count(ds, k)) == None{} : Maybe<&2, Bool>}) -> {Th.Names.has(Sl.Defs.names(ds), k) == False{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, T, v, o}, +rest}:
      count_none(Sd.Name.is_eq(n, k), Old.Defs.count(rest, k), Th.Names.has(Sl.Defs.names(rest), k), h, g => none_there(rest, k, g))

def is_twice(m: Maybe<&2, Bool>) -> Bool:
  match m:
    case Some{b}:
      b
    case None{}:
      False{}

def count_twice(n: Nat, h: {Counted(n) == Some{True{}} : Maybe<&2, Bool>}) -> {Nat.is_gt(n, 1n) == True{} : Bool}:
  match n:
    case 0n:
      Equal.cong(Maybe<&2, Bool>, Bool, m => is_twice(m), None{}, Some{True{}}, h)
    case 1n:
      Equal.cong(Maybe<&2, Bool>, Bool, m => is_twice(m), Some{False{}}, Some{True{}}, h)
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

def name_keep(b: Bool, -n: Name(), +T: Bk.Term, +v: Bk.Term, -o: Bool, -rest: Defs(), +k: Name(), h: {Sp.Defs.name_it(rest, k) == True{} : Bool}) -> {Sp.Defs.name_it(D.Defs.keep.if(b, Bk.Def{n, T, v, o}, rest), k) == True{} : Bool}:
  match b:
    case True{}:
      N.or.r(Bool.or(Sp.Term.names_it(T, k), Sp.Term.names_it(v, k)), Sp.Defs.name_it(rest, k), h)
    case False{}:
      h

def name_up(pre: Defs(), +rest: Defs(), +by: Name(), +k: Name(), h: {Sp.Defs.name_it(D.Defs.keep(rest, [by]), k) == True{} : Bool}) -> {Sp.Defs.name_it(D.Defs.keep(Onto(pre, rest), [by]), k) == True{} : Bool}:
  match pre:
    case Nil{}:
      h
    case Con{Bk.Def{+n, +T, +v, +o}, more}:
      name_up(more, Con{Bk.Def{n, T, v, o}, rest}, by, k, name_keep(Th.Names.has([by], n), n, T, v, o, D.Defs.keep(rest, [by]), k, h))

def name_here(+n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +rest: Defs(), +k: Name(), h: {Bool.or(Sp.Term.names_it(T, k), Sp.Term.names_it(v, k)) == True{} : Bool}) -> {Sp.Defs.name_it(D.Defs.keep(Con{Bk.Def{n, T, v, o}, rest}, [n]), k) == True{} : Bool}:
  %Equal.sym(Bool, Sd.Name.is_eq(n, n), True{}, Np.name.refl(n)) : {Sp.Defs.name_it(D.Defs.keep.if(Bool.or(_, False{}), Bk.Def{n, T, v, o}, D.Defs.keep(rest, [n])), k) == True{} : Bool}
  N.or.l(Bool.or(Sp.Term.names_it(T, k), Sp.Term.names_it(v, k)), Sp.Defs.name_it(D.Defs.keep(rest, [n]), k), h)

def bad_ok(+book: Defs(), +open: Names(), +by: Name(), m: V.Misnamed, h: {Sp.Defs.name_it(D.Defs.keep(book, [by]), N.Misnamed.k(m)) == True{} : Bool}, ok: N.Misnamed.Ok(Known(book), m)) -> Sp.Hint.Ok(S.Instance{book, open}, V.Misnamed.hint(m, Some{by})):
  match m:
    case V.Misnamed{True{}, +k}:
      Sp.And{h, count_twice(Old.Defs.count(book, k), (%counted(book, k) : {_ == Some{True{}} : Maybe<&2, Bool>}; ok))}
    case V.Misnamed{False{}, +k}:
      Sp.And{h, none_there(book, k, (%counted(book, k) : {_ == None{} : Maybe<&2, Bool>}; ok))}

type Bad.Named<-names: Nm.Trie<Bool>, -here: Bool, -m: V.Misnamed> is Data:
  Bad.Named{e: {here == True{} : Bool}, ok: N.Misnamed.Ok(names, m)}

def bad_last(-names: Nm.Trie<Bool>, a: Bool, -b: Bool, -m: V.Misnamed, x: N.Bad<names, b, None{}, m>) -> Bad.Named<names, Bool.or(a, b), m>:
  match x:
    case N.Bad.here{e, ok}:
      Bad.Named{N.or.r(a, b, e), ok}
    case N.Bad.rest{e}:
      K.ff(Bad.Named<names, Bool.or(a, b), m>, Equal.cong(Maybe<&2, V.Misnamed>, Bool, y => Maybe.is_some(&2, V.Misnamed, y), None{}, Some{m}, e))

def bad_def(+names: Nm.Trie<Bool>, +T: Bk.Term, +v: Bk.Term, +m: V.Misnamed, x: N.Bad<names, Sp.Term.names_it(T, N.Misnamed.k(m)), V.Term.bad(v, names, None{}), m>) -> Bad.Named<names, Bool.or(Sp.Term.names_it(T, N.Misnamed.k(m)), Sp.Term.names_it(v, N.Misnamed.k(m))), m>:
  match x:
    case N.Bad.here{e, ok}:
      Bad.Named{N.or.l(Sp.Term.names_it(T, N.Misnamed.k(m)), Sp.Term.names_it(v, N.Misnamed.k(m)), e), ok}
    case N.Bad.rest{e}:
      bad_last(names, Sp.Term.names_it(T, N.Misnamed.k(m)), Sp.Term.names_it(v, N.Misnamed.k(m)), m, N.term_bad(v, names, None{}, m, e))

def bad_some(+pre: Defs(), +rest: Defs(), +open: Names(), +k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +m: V.Misnamed,
  x: Bad.Named<Known(Onto(pre, Con{Bk.Def{k, T, v, o}, rest})), Bool.or(Sp.Term.names_it(T, N.Misnamed.k(m)), Sp.Term.names_it(v, N.Misnamed.k(m))), m>) ->
  Sp.Hint.Ok(S.Instance{Onto(pre, Con{Bk.Def{k, T, v, o}, rest}), open}, V.Misnamed.hint(m, Some{k})):
  match x:
    case Bad.Named{e, ok}:
      bad_ok(Onto(pre, Con{Bk.Def{k, T, v, o}, rest}), open, k, m, name_up(pre, Con{Bk.Def{k, T, v, o}, rest}, k, N.Misnamed.k(m), name_here(k, T, v, o, rest, N.Misnamed.k(m), e)), ok)

def Good(+i: S.Instance, m: Maybe<&2, Sl.Hint>) -> Data:
  Sp.Maybe.Every(Sl.Hint, m, h => Sp.Hint.Ok(i, h))

def All(+i: S.Instance, hints: Nm.Trie<Sl.Hint>) -> Data:
  Sp.Trie.Every(Sl.Hint, hints, h => Sp.Hint.Ok(i, h))

def bad_hint(m: Maybe<&2, V.Misnamed>, +pre: Defs(), +rest: Defs(), +open: Names(), +k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool,
  e: {V.Term.bad(T, Known(Onto(pre, Con{Bk.Def{k, T, v, o}, rest})), V.Term.bad(v, Known(Onto(pre, Con{Bk.Def{k, T, v, o}, rest})), None{})) == m : Maybe<&2, V.Misnamed>}) ->
  Good(S.Instance{Onto(pre, Con{Bk.Def{k, T, v, o}, rest}), open}, V.Hint.bad(m, k)):
  match m:
    case None{}:
      Unit{}
    case Some{+m}:
      bad_some(pre, rest, open, k, T, v, o, m,
        bad_def(Known(Onto(pre, Con{Bk.Def{k, T, v, o}, rest})), T, v, m, N.term_bad(T, Known(Onto(pre, Con{Bk.Def{k, T, v, o}, rest})), V.Term.bad(v, Known(Onto(pre, Con{Bk.Def{k, T, v, o}, rest})), None{}), m, e)))

def bad_one(is_in: Bool, +pre: Defs(), +rest: Defs(), +open: Names(), +k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool) ->
  Good(S.Instance{Onto(pre, Con{Bk.Def{k, T, v, o}, rest}), open}, V.Def.bad(is_in, k, T, v, Known(Onto(pre, Con{Bk.Def{k, T, v, o}, rest})))):
  match is_in:
    case True{}:
      bad_hint(V.Term.bad(T, Known(Onto(pre, Con{Bk.Def{k, T, v, o}, rest})), V.Term.bad(v, Known(Onto(pre, Con{Bk.Def{k, T, v, o}, rest})), None{})), pre, rest, open, k, T, v, o, {==})
    case False{}:
      Unit{}

def Listed(+i: S.Instance, hs: List<&2, Sl.Hint>) -> Data:
  Sp.Every(Sl.Hint, hs, h => Sp.Hint.Ok(i, h))

def cons_all(h: Maybe<&2, Sl.Hint>, +i: S.Instance, -rest: List<&2, Sl.Hint>, g: Good(i, h), a: Listed(i, rest)) -> Listed(i, V.Hint.cons(h, rest)):
  match h:
    case None{}:
      a
    case Some{h}:
      Sp.And{g, a}

def bad_all(rest: Defs(), +pre: Defs(), +open: Names(), +s: Nm.Trie<Bool>) -> Listed(S.Instance{Onto(pre, rest), open}, V.Hints.bad(rest, s, Known(Onto(pre, rest)))):
  match rest:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +more}:
      cons_all(V.Def.bad(Y.Marks.has(k, s), k, T, v, Known(Onto(pre, Con{Bk.Def{k, T, v, o}, more}))), S.Instance{Onto(pre, Con{Bk.Def{k, T, v, o}, more}), open}, V.Hints.bad(more, s, Known(Onto(pre, Con{Bk.Def{k, T, v, o}, more}))),
        bad_one(Y.Marks.has(k, s), pre, more, open, k, T, v, o), bad_all(more, Con{Bk.Def{k, T, v, o}, pre}, open, s))

# What the core said, as hints
# ----------------------------

# 49 is the letter 1
def one_letter(b: Bool, +c: Word(8n), +e: {U32.is_eq(Sd.Byte.to_u32(c), 49) == b : Bool}, h: {Sd.Byte.is_eq(c, Sd.Byte.from_u32(49)) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Equal.trans(Bool, True{}, Sd.Byte.is_eq(c, Sd.Byte.from_u32(49)), False{},
        (%Equal.sym(Word(8n), c, Sd.Byte.from_u32(49), Equal.trans(Word(8n), c, Sd.Byte.from_u32(Sd.Byte.to_u32(c)), Sd.Byte.from_u32(49),
            Equal.sym(Word(8n), Sd.Byte.from_u32(Sd.Byte.to_u32(c)), c, Rl.low_pad(8n, 24n, c)),
            Equal.cong(U32, Word(8n), n => Sd.Byte.from_u32(n), Sd.Byte.to_u32(c), 49, Q.eq.of(Sd.Byte.to_u32(c), 49, e)))) : {True{} == Sd.Byte.is_eq(_, Sd.Byte.from_u32(49)) : Bool}
          {==}), h)
    case False{}:
      {==}

def gives_up(+c: Word(8n), h: {Sd.Byte.is_eq(c, Sd.Byte.from_u32(49)) == False{} : Bool}, r: {Sl.Letter.refuses(Sd.Byte.to_u32(c)) == False{} : Bool}) -> {Sl.Letter.gives_up(Sd.Byte.to_u32(c)) == True{} : Bool}:
  not_same(Bool.or(U32.is_eq(Sd.Byte.to_u32(c), 49), Sl.Letter.refuses(Sd.Byte.to_u32(c))), no_or(U32.is_eq(Sd.Byte.to_u32(c), 49), Sl.Letter.refuses(Sd.Byte.to_u32(c)), one_letter(U32.is_eq(Sd.Byte.to_u32(c), 49), c, {==}, h), r))

def said_if(r: Bool, +i: S.Instance, -choices: Choices(), -k: Name(), +c: Word(8n), e: {Sl.Letter.refuses(Sd.Byte.to_u32(c)) == r : Bool}, h: {Sd.Byte.is_eq(c, Sd.Byte.from_u32(49)) == False{} : Bool}, x: Sp.Said.Of<i, choices, k, c>) ->
  Sp.Hint.Ok(i, V.Hint.said.if(r, choices, k, c)):
  match r:
    case True{}:
      Sp.And{e, x}
    case False{}:
      Sp.And{gives_up(c, h, e), x}

# the part of the instance in the world w, and its choices
def Kept(i: S.Instance, w: Terms(), ks: Names()) -> Defs():
  D.Defs.keep(D.Instance.fill(i, w), ks)

def Chosen(+i: S.Instance, w: Terms(), ks: Names()) -> Choices():
  Of(Kept(i, w, ks), Sl.Instance.open(i))

# js: the names of a part, and the ones in it that no def of the book has
def said_part(-i: S.Instance, +w: Terms(), +js: Names(), -ds: Defs(), -k: Name(), -b: Word(8n), +j: Nat, +ej: {ds == Kept(i, w, js) : Defs()}, closed: {Sl.Defs.within(ds, js) == True{} : Bool},
  fit: {Sl.Choices.fit(Of(ds, Sl.Instance.open(i)), Sl.Instance.open(i), Sl.Defs.names(Old.Instance.book(i))) == True{} : Bool}, at: Sp.Def.At<ds, j, k>, told: Sl.Told<ds, j, b>) -> Sp.Said.Of<i, Of(ds, Sl.Instance.open(i)), k, b>:
  Sp.Said.Of{w, js, j, (%ej : {Sl.Defs.within(_, js) == True{} : Bool}; closed), Equal.cong(Defs(), Choices(), x => Of(x, Sl.Instance.open(i)), ds, Kept(i, w, js), ej), fit,
    (%ej : Sp.Def.At<_, j, k>; at), (%ej : Sl.Told<_, j, b>; told)}

def why_hint(y: V.Why, +i: S.Instance, +w: Terms(), +ks: Names(), +js: Names(), +ej: {Kept(i, w, ks) == Kept(i, w, js) : Defs()}, +closed: {Sl.Defs.within(Kept(i, w, ks), js) == True{} : Bool},
  +fit: {Sl.Choices.fit(Chosen(i, w, ks), Sl.Instance.open(i), Sl.Defs.names(Old.Instance.book(i))) == True{} : Bool}, x: Sp.Why.Ok(Kept(i, w, ks), y)) -> Sp.Hint.Ok(i, V.Why.hint(y, Chosen(i, w, ks))):
  match y x:
    case V.Why{+j, +k, +b} Sp.And{at, Sp.And{h, told}}:
      said_if(Sl.Letter.refuses(Sd.Byte.to_u32(b)), i, Chosen(i, w, ks), k, b, {==}, h, said_part(i, w, js, Kept(i, w, ks), k, b, j, ej, closed, fit, at, told))

def Whys(-ds: Defs(), why: List<&2, V.Why>) -> Data:
  Sp.Every(V.Why, why, y => Sp.Why.Ok(ds, y))

def said_all(why: List<&2, V.Why>, +rest: List<&2, Sl.Hint>, +i: S.Instance, +w: Terms(), +ks: Names(), +js: Names(), +ej: {Kept(i, w, ks) == Kept(i, w, js) : Defs()}, +closed: {Sl.Defs.within(Kept(i, w, ks), js) == True{} : Bool},
  +fit: {Sl.Choices.fit(Chosen(i, w, ks), Sl.Instance.open(i), Sl.Defs.names(Old.Instance.book(i))) == True{} : Bool}, x: Whys(Kept(i, w, ks), why), a: Listed(i, rest)) -> Listed(i, V.Hints.said(why, Chosen(i, w, ks), rest)):
  match why x:
    case Nil{} _:
      a
    case Con{+y, +more} Sp.And{b, c}:
      said_all(more, Con{V.Why.hint(y, Chosen(i, w, ks)), rest}, i, w, ks, js, ej, closed, fit, c, Sp.And{why_hint(y, i, w, ks, js, ej, closed, fit, b), a})

def Closed(+i: S.Instance, w: Terms(), +ks: Names()) -> Bool:
  Cl.Defs.closed(Kept(i, w, ks), V.Marks.of(ks), Known(Old.Instance.book(i)))

def Fits(+i: S.Instance, w: Terms(), ks: Names()) -> Bool:
  Sl.Choices.fit(Chosen(i, w, ks), Sl.Instance.open(i), Sl.Defs.names(Old.Instance.book(i)))

def true_not(-A: Type, -b: Bool, h: {b == True{} : Bool}, e: {b == False{} : Bool}) -> A:
  K.ft(A, Equal.trans(Bool, True{}, b, False{}, Equal.sym(Bool, b, True{}, h), e))

def known_if(n: Nat, +ds: Defs(), +k: Name(), +e: {Old.Defs.count(ds, k) == n : Nat}, h: {Th.Names.has(Sl.Defs.names(ds), k) == True{} : Bool}) -> {Y.Marks.has(k, Known(ds)) == True{} : Bool}:
  match n:
    case 0n:
      true_not({Y.Marks.has(k, Known(ds)) == True{} : Bool}, Th.Names.has(Sl.Defs.names(ds), k), h, none_there(ds, k, Equal.cong(Nat, Maybe<&2, Bool>, m => Counted(m), Old.Defs.count(ds, k), 0n, e)))
    case 1n++p:
      Equal.trans(Bool, Y.Marks.has(k, Known(ds)), Ck.is_marked(Counted(1n+p)), True{},
        Equal.cong(Maybe<&2, Bool>, Bool, m => Ck.is_marked(m), Nm.Trie.get(Bool, k, Known(ds)), Counted(1n+p), Equal.trans(Maybe<&2, Bool>, Nm.Trie.get(Bool, k, Known(ds)), Counted(Old.Defs.count(ds, k)), Counted(1n+p),
          counted(ds, k), Equal.cong(Nat, Maybe<&2, Bool>, m => Counted(m), Old.Defs.count(ds, k), 1n+p, e))), next_marked(p))

def is_known(+ds: Defs(), +k: Name(), h: {Th.Names.has(Sl.Defs.names(ds), k) == True{} : Bool}) -> {Y.Marks.has(k, Known(ds)) == True{} : Bool}:
  known_if(Old.Defs.count(ds, k), ds, k, {==}, h)

def marked_all(ds: Defs(), +names: Nm.Trie<Bool>, +all: Defs(), +en: {names == Known(all) : Nm.Trie<Bool>}, +h: {Th.Names.within(Sl.Defs.names(ds), Sl.Defs.names(all)) == True{} : Bool}) -> O.Marked(ds, names):
  match ds:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+k, T, v, o}, +more}:
      Sp.And{
        (%Equal.sym(Nm.Trie<Bool>, names, Known(all), en) : {Y.Marks.has(k, _) == True{} : Bool}; is_known(all, k, K.and.l(Th.Names.has(Sl.Defs.names(all), k), Th.Names.within(Sl.Defs.names(more), Sl.Defs.names(all)), h))),
        marked_all(more, names, all, en, K.and.r(Th.Names.has(Sl.Defs.names(all), k), Th.Names.within(Sl.Defs.names(more), Sl.Defs.names(all)), h))}

def fill_names(ds: Defs(), +open: Names(), +w: Terms()) -> {Sl.Defs.names(Fill(ds, open, w)) == Sl.Defs.names(ds) : Names()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, T, v, o}, +more}:
      Equal.cong(Names(), Names(), x => Con{k, x}, Sl.Defs.names(Fill(more, open, w)), Sl.Defs.names(more), fill_names(more, open, w))

def Outer(+i: S.Instance, w: Terms(), +ks: Names()) -> Names():
  O.Defs.out(Kept(i, w, ks), Known(Old.Instance.book(i)), ks)

def outer_keep(i: S.Instance, +w: Terms(), +ks: Names()) -> {Kept(i, w, ks) == Kept(i, w, Outer(i, w, ks)) : Defs()}:
  match i:
    case S.Instance{+book, +open}:
      Equal.sym(Defs(), Kept(S.Instance{book, open}, w, Outer(S.Instance{book, open}, w, ks)), Kept(S.Instance{book, open}, w, ks),
        O.keep_same(Fill(book, open, w), Kept(S.Instance{book, open}, w, ks), Known(book), ks,
          marked_all(Fill(book, open, w), Known(book), book, {==},
            (%Equal.sym(Names(), Sl.Defs.names(Fill(book, open, w)), Sl.Defs.names(book), fill_names(book, open, w)) : {Th.Names.within(_, Sl.Defs.names(book)) == True{} : Bool}; O.in_self(Sl.Defs.names(book))))))

def outer_within(+i: S.Instance, +w: Terms(), +ks: Names(), c: {Closed(i, w, ks) == True{} : Bool}) -> {Sl.Defs.within(Kept(i, w, ks), Outer(i, w, ks)) == True{} : Bool}:
  O.defs_within(Kept(i, w, ks), ks, Known(Old.Instance.book(i)), ks, Outer(i, w, ks), O.defs_tail(Kept(i, w, ks), Known(Old.Instance.book(i)), ks, Outer(i, w, ks), O.in_self(Outer(i, w, ks))), c, O.in_self(Outer(i, w, ks)))

def first_all(sure: Bool, +i: S.Instance, +w: Terms(), +ks: Names(), +why: List<&2, V.Why>, +bad: List<&2, Sl.Hint>, +e: {Bool.and(Closed(i, w, ks), Fits(i, w, ks)) == sure : Bool}, x: Whys(Kept(i, w, ks), why), a: Listed(i, bad)) ->
  Listed(i, V.Hints.first(sure, Chosen(i, w, ks), why, bad)):
  match sure:
    case True{}:
      said_all(why, bad, i, w, ks, Outer(i, w, ks), outer_keep(i, w, ks), outer_within(i, w, ks, K.and.l(Closed(i, w, ks), Fits(i, w, ks), e)), K.and.r(Closed(i, w, ks), Fits(i, w, ks), e), x, a)
    case False{}:
      a

def of_part(i: S.Instance, +w: Terms(), +ks: Names(), +why: List<&2, V.Why>, x: Whys(Kept(i, w, ks), why)) -> Listed(i, V.Hints.of_part(V.Marks.of(ks), Kept(i, w, ks), i, Known(Old.Instance.book(i)), why)):
  match i:
    case S.Instance{+book, +open}:
      first_all(Bool.and(Closed(S.Instance{book, open}, w, ks), Fits(S.Instance{book, open}, w, ks)), S.Instance{book, open}, w, ks, why, V.Hints.bad(book, V.Marks.of(ks), Known(book)), {==}, x, bad_all(book, Nil{}, open, V.Marks.of(ks)))

# The defs that rest on one with a hint
# -------------------------------------

def AllPassed(+i: S.Instance, x: V.Passed) -> Data:
  match x:
    case V.Passed{hints, _}:
      All(i, hints)

def pass_put(known: Bool, h: Maybe<&2, Sl.Hint>, +i: S.Instance, +k: Name(), +hints: Nm.Trie<Sl.Hint>, -more: Bool, g: Good(i, h), a: All(i, hints)) -> AllPassed(i, V.Pass.put(known, h, k, hints, more)):
  match known h:
    case False{} Some{+h}:
      E.set(Sl.Hint, k, h, hints, h => Sp.Hint.Ok(i, h), g, a)
    case False{} None{}:
      a
    case True{} _:
      a

def pass_all(ds: Defs(), x: V.Passed, +i: S.Instance, a: AllPassed(i, x)) -> AllPassed(i, V.Hints.pass(ds, x)):
  match ds x:
    case Nil{} _:
      a
    case Con{Bk.Def{+k, +T, +v, _}, +rest} V.Passed{+hints, +more}:
      +b = a
      pass_all(rest, V.Pass.put(Maybe.is_some(&2, Sl.Hint, Nm.Trie.get(Sl.Hint, k, hints)), V.Term.hint(T, hints, V.Term.hint(v, hints, None{})), k, hints, more), i,
        pass_put(Maybe.is_some(&2, Sl.Hint, Nm.Trie.get(Sl.Hint, k, hints)), V.Term.hint(T, hints, V.Term.hint(v, hints, None{})), i, k, hints, more,
          N.term_hint(T, hints, V.Term.hint(v, hints, None{}), h => Sp.Hint.Ok(i, h), b, N.term_hint(v, hints, None{}, h => Sp.Hint.Ok(i, h), b, Unit{})), b))

def close_all(n: Nat, +ds: Defs(), x: V.Passed, +i: S.Instance, a: AllPassed(i, x)) -> All(i, V.Hints.close(n, ds, x)):
  match n x:
    case 0n V.Passed{hints, _}:
      a
    case 1n+m V.Passed{+hints, True{}}:
      close_all(m, ds, V.Hints.pass(ds, V.Passed{hints, False{}}), i, pass_all(ds, V.Passed{hints, False{}}, i, a))
    case 1n+m V.Passed{hints, False{}}:
      a

def trie_all(hs: List<&2, Sl.Hint>, +i: S.Instance, a: Listed(i, hs)) -> All(i, V.Hints.trie(hs)):
  match hs a:
    case Nil{} _:
      Unit{}
    case Con{+h, +rest} Sp.And{x, b}:
      E.set(Sl.Hint, V.Hint.name(h), h, V.Hints.trie(rest), h => Sp.Hint.Ok(i, h), x, trie_all(rest, i, b))

# each hint of the failure is true
def True.Failed(+i: S.Instance, f: V.Failed) -> Data:
  match f:
    case V.Failed{_, _, all, hints}:
      Sp.And<Listed(i, all), All(i, hints)>

def failed_kept(+i: S.Instance, +w: Terms(), +ks: Names(), -asked: Names(), -last: Bool, +why: List<&2, V.Why>, x: Whys(Kept(i, w, ks), why)) ->
  True.Failed(i, V.Failed.of(asked, last, V.Part{ks, V.Marks.of(ks)}, Kept(i, w, ks), i, Known(Old.Instance.book(i)), why)):
  +a = of_part(i, w, ks, why, x)
  Sp.And{a, close_all(List.length(&2, Bk.Def, Kept(i, w, ks)), Kept(i, w, ks), V.Passed{V.Hints.trie(V.Hints.of_part(V.Marks.of(ks), Kept(i, w, ks), i, Known(Old.Instance.book(i)), why)), True{}}, i,
    trie_all(V.Hints.of_part(V.Marks.of(ks), Kept(i, w, ks), i, Known(Old.Instance.book(i)), why), i, a))}

def failed_part(+i: S.Instance, +w: Terms(), +ks: Names(), -asked: Names(), -last: Bool, +why: List<&2, V.Why>, x: Whys(V.Defs.part(D.Instance.fill(i, w), V.Marks.of(ks)), why)) ->
  True.Failed(i, V.Failed.of(asked, last, V.Part{ks, V.Marks.of(ks)}, V.Defs.part(D.Instance.fill(i, w), V.Marks.of(ks)), i, Known(Old.Instance.book(i)), why)):
  %Equal.sym(Defs(), V.Defs.part(D.Instance.fill(i, w), V.Marks.of(ks)), Kept(i, w, ks), Ck.part_keep(D.Instance.fill(i, w), ks)) : True.Failed(i, V.Failed.of(asked, last, V.Part{ks, V.Marks.of(ks)}, _, i, Known(Old.Instance.book(i)), why))
  failed_kept(i, w, ks, asked, last, why, (%Ck.part_keep(D.Instance.fill(i, w), ks) : Whys(_, why); x))

def heard_whys(-ds: Defs(), -why: List<&2, V.Why>, -clean: Bool, x: Rn.Heard.Of<ds, why, clean>) -> Whys(ds, why):
  match x:
    case Rn.Heard.Of{w, _}:
      w

# what is asked rests on these defs
def Resting(i: S.Instance, w: Terms(), asked: Names()) -> Names():
  Y.Rest.names(D.Instance.fill(i, w), V.Marks.of(asked))

def failed_true(+i: S.Instance, +w: Terms(), +asked: Names(), -f: V.Failed, x: Sp.Failed.Of<i, w, asked, f>) -> True.Failed(i, f):
  match x:
    case Sp.Failed.Of{+big, +why, +gave_up, eh, ef}:
      +ks = Resting(i, w, asked)
      +ds = V.Defs.part(D.Instance.fill(i, w), V.Marks.of(ks))
      %Equal.sym(V.Failed, f, V.Failed.of(asked, Bool.or(big, Bool.not(gave_up)), V.Part{ks, V.Marks.of(ks)}, ds, i, Known(Old.Instance.book(i)), why), ef) : True.Failed(i, _)
      failed_part(i, w, ks, asked, Bool.or(big, Bool.not(gave_up)), why, heard_whys(ds, why, False{},
        (%eh : Rn.Heard.Ok(ds, _); Rn.core_heard(V.Sizes.of(big, ds), ds, Wh.whole_read(V.Sizes.of(big, ds), ds)))))
