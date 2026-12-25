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
import ./solver_check.bend as Ck
import ./solver_every.bend as E
import ./solver_names.bend as N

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

