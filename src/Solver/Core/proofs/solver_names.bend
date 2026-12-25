import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/shared/wasm/kit.bend as K
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ./solver_check.bend as Ck
import ./solver_every.bend as E

# The names in a term and in a book
# =================================

# A set, and the list of its names
# --------------------------------

def and_eq(-a: Bool, -b: Bool, -c: Bool, -d: Bool, e: {a == b : Bool}, f: {c == d : Bool}) -> {Bool.and(a, c) == Bool.and(b, d) : Bool}:
  %e : {Bool.and(a, c) == Bool.and(_, d) : Bool}
  %f : {Bool.and(a, c) == Bool.and(a, _) : Bool}
  {==}

def and_eq_three(a: Bool, -b: Bool, -c: Bool, -x: Bool, -y: Bool, -z: Bool, e: {x == a : Bool}, f: {y == b : Bool}, g: {z == c : Bool}) ->
  {Bool.and(x, Bool.and(y, z)) == Bool.and(Bool.and(a, b), c) : Bool}:
  match a:
    case True{}:
      and_eq(x, True{}, Bool.and(y, z), Bool.and(b, c), e, and_eq(y, b, z, c, f, g))
    case False{}:
      %Equal.sym(Bool, x, False{}, e) : {Bool.and(_, Bool.and(y, z)) == False{} : Bool}
      {==}

def closed_within(t: Bk.Term, +ks: List<&2, List<&2, Word(8n)>>) -> {V.Term.closed(t, V.Marks.of(ks)) == Sl.Term.within(t, ks) : Bool}:
  match t:
    case Bk.Term.Ref{+k}:
      Ck.marks(ks, k)
    case Bk.Term.Ann{+t1, +t2}:
      and_eq(V.Term.closed(t1, V.Marks.of(ks)), Sl.Term.within(t1, ks), V.Term.closed(t2, V.Marks.of(ks)), Sl.Term.within(t2, ks), closed_within(t1, ks), closed_within(t2, ks))
    case Bk.Term.Let{q, +t1, +t2}:
      and_eq(V.Term.closed(t1, V.Marks.of(ks)), Sl.Term.within(t1, ks), V.Term.closed(t2, V.Marks.of(ks)), Sl.Term.within(t2, ks), closed_within(t1, ks), closed_within(t2, ks))
    case Bk.Term.Typ{+t1}:
      closed_within(t1, ks)
    case Bk.Term.Min{+t1, +t2}:
      and_eq(V.Term.closed(t1, V.Marks.of(ks)), Sl.Term.within(t1, ks), V.Term.closed(t2, V.Marks.of(ks)), Sl.Term.within(t2, ks), closed_within(t1, ks), closed_within(t2, ks))
    case Bk.Term.All{q, +t1, +t2}:
      and_eq(V.Term.closed(t1, V.Marks.of(ks)), Sl.Term.within(t1, ks), V.Term.closed(t2, V.Marks.of(ks)), Sl.Term.within(t2, ks), closed_within(t1, ks), closed_within(t2, ks))
    case Bk.Term.Lam{q, +t1}:
      closed_within(t1, ks)
    case Bk.Term.App{q, +t1, +t2}:
      and_eq(V.Term.closed(t1, V.Marks.of(ks)), Sl.Term.within(t1, ks), V.Term.closed(t2, V.Marks.of(ks)), Sl.Term.within(t2, ks), closed_within(t1, ks), closed_within(t2, ks))
    case Bk.Term.Sig{q, +t1, +t2}:
      and_eq(V.Term.closed(t1, V.Marks.of(ks)), Sl.Term.within(t1, ks), V.Term.closed(t2, V.Marks.of(ks)), Sl.Term.within(t2, ks), closed_within(t1, ks), closed_within(t2, ks))
    case Bk.Term.Tup{q, +t1, +t2}:
      and_eq(V.Term.closed(t1, V.Marks.of(ks)), Sl.Term.within(t1, ks), V.Term.closed(t2, V.Marks.of(ks)), Sl.Term.within(t2, ks), closed_within(t1, ks), closed_within(t2, ks))
    case Bk.Term.Prj{+t1}:
      closed_within(t1, ks)
    case Bk.Term.Mat{q, +t1, +t2}:
      and_eq(V.Term.closed(t1, V.Marks.of(ks)), Sl.Term.within(t1, ks), V.Term.closed(t2, V.Marks.of(ks)), Sl.Term.within(t2, ks), closed_within(t1, ks), closed_within(t2, ks))
    case Bk.Term.Eql{+t1, +t2, +t3}:
      and_eq_three(Sl.Term.within(t1, ks), Sl.Term.within(t2, ks), Sl.Term.within(t3, ks), V.Term.closed(t1, V.Marks.of(ks)), V.Term.closed(t2, V.Marks.of(ks)), V.Term.closed(t3, V.Marks.of(ks)), closed_within(t1, ks), closed_within(t2, ks), closed_within(t3, ks))
    case Bk.Term.Rwt{+t1, +t2, +t3}:
      and_eq_three(Sl.Term.within(t1, ks), Sl.Term.within(t2, ks), Sl.Term.within(t3, ks), V.Term.closed(t1, V.Marks.of(ks)), V.Term.closed(t2, V.Marks.of(ks)), V.Term.closed(t3, V.Marks.of(ks)), closed_within(t1, ks), closed_within(t2, ks), closed_within(t3, ks))
    case Bk.Term.Var{i}:
      {==}
    case Bk.Term.Enu{ns}:
      {==}
    case Bk.Term.Lab{n}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Rfl{}:
      {==}

def defs_closed(ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>) -> {V.Defs.closed(ds, V.Marks.of(ks)) == Sl.Defs.within(ds, ks) : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{k, +T, +v, o}, +rest}:
      and_eq_three(Sl.Term.within(T, ks), Sl.Term.within(v, ks), Sl.Defs.within(rest, ks), V.Term.closed(T, V.Marks.of(ks)), V.Term.closed(v, V.Marks.of(ks)), V.Defs.closed(rest, V.Marks.of(ks)),
        closed_within(T, ks), closed_within(v, ks), defs_closed(rest, ks))

# A term within some names, that names k
# --------------------------------------

def or.l(-a: Bool, -b: Bool, h: {a == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, h) : {Bool.or(_, b) == True{} : Bool}
  {==}

def or.r(a: Bool, -b: Bool, h: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def Has(ks: List<&2, List<&2, Word(8n)>>, k: List<&2, Word(8n)>) -> Data:
  {Th.Names.has(ks, k) == True{} : Bool}

# a says it, or else b does
def or_has(a: Bool, -b: Bool, -G: Data, h: {Bool.or(a, b) == True{} : Bool}, l: {a == True{} : Bool} -> G, r: {b == True{} : Bool} -> G) -> G:
  match a:
    case True{}:
      l({==})
    case False{}:
      r(h)

def has_eq(+ks: List<&2, List<&2, Word(8n)>>, +n: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, h: Has(ks, n), e: {Sd.Name.is_eq(n, k) == True{} : Bool}) -> Has(ks, k):
  %Np.name.eq(n, k, e) : {Th.Names.has(ks, _) == True{} : Bool}
  h

def named_within(t: Bk.Term, +ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +w: {Sl.Term.within(t, ks) == True{} : Bool}, h: {Sp.Term.names_it(t, k) == True{} : Bool}) -> Has(ks, k):
  match t:
    case Bk.Term.Ref{+n}:
      has_eq(ks, n, k, w, h)
    case Bk.Term.Ann{+t1, +t2}:
      or_has(Sp.Term.names_it(t1, k), Sp.Term.names_it(t2, k), Has(ks, k), h, x2 => named_within(t1, ks, k, K.and.l(Sl.Term.within(t1, ks), Sl.Term.within(t2, ks), w), x2), y2 => named_within(t2, ks, k, K.and.r(Sl.Term.within(t1, ks), Sl.Term.within(t2, ks), w), y2))
    case Bk.Term.Let{q, +t1, +t2}:
      or_has(Sp.Term.names_it(t1, k), Sp.Term.names_it(t2, k), Has(ks, k), h, x2 => named_within(t1, ks, k, K.and.l(Sl.Term.within(t1, ks), Sl.Term.within(t2, ks), w), x2), y2 => named_within(t2, ks, k, K.and.r(Sl.Term.within(t1, ks), Sl.Term.within(t2, ks), w), y2))
    case Bk.Term.Typ{+t1}:
      named_within(t1, ks, k, w, h)
    case Bk.Term.Min{+t1, +t2}:
      or_has(Sp.Term.names_it(t1, k), Sp.Term.names_it(t2, k), Has(ks, k), h, x2 => named_within(t1, ks, k, K.and.l(Sl.Term.within(t1, ks), Sl.Term.within(t2, ks), w), x2), y2 => named_within(t2, ks, k, K.and.r(Sl.Term.within(t1, ks), Sl.Term.within(t2, ks), w), y2))
    case Bk.Term.All{q, +t1, +t2}:
      or_has(Sp.Term.names_it(t1, k), Sp.Term.names_it(t2, k), Has(ks, k), h, x2 => named_within(t1, ks, k, K.and.l(Sl.Term.within(t1, ks), Sl.Term.within(t2, ks), w), x2), y2 => named_within(t2, ks, k, K.and.r(Sl.Term.within(t1, ks), Sl.Term.within(t2, ks), w), y2))
    case Bk.Term.Lam{q, +t1}:
      named_within(t1, ks, k, w, h)
    case Bk.Term.App{q, +t1, +t2}:
      or_has(Sp.Term.names_it(t1, k), Sp.Term.names_it(t2, k), Has(ks, k), h, x2 => named_within(t1, ks, k, K.and.l(Sl.Term.within(t1, ks), Sl.Term.within(t2, ks), w), x2), y2 => named_within(t2, ks, k, K.and.r(Sl.Term.within(t1, ks), Sl.Term.within(t2, ks), w), y2))
    case Bk.Term.Sig{q, +t1, +t2}:
      or_has(Sp.Term.names_it(t1, k), Sp.Term.names_it(t2, k), Has(ks, k), h, x2 => named_within(t1, ks, k, K.and.l(Sl.Term.within(t1, ks), Sl.Term.within(t2, ks), w), x2), y2 => named_within(t2, ks, k, K.and.r(Sl.Term.within(t1, ks), Sl.Term.within(t2, ks), w), y2))
    case Bk.Term.Tup{q, +t1, +t2}:
      or_has(Sp.Term.names_it(t1, k), Sp.Term.names_it(t2, k), Has(ks, k), h, x2 => named_within(t1, ks, k, K.and.l(Sl.Term.within(t1, ks), Sl.Term.within(t2, ks), w), x2), y2 => named_within(t2, ks, k, K.and.r(Sl.Term.within(t1, ks), Sl.Term.within(t2, ks), w), y2))
    case Bk.Term.Prj{+t1}:
      named_within(t1, ks, k, w, h)
    case Bk.Term.Mat{q, +t1, +t2}:
      or_has(Sp.Term.names_it(t1, k), Sp.Term.names_it(t2, k), Has(ks, k), h, x2 => named_within(t1, ks, k, K.and.l(Sl.Term.within(t1, ks), Sl.Term.within(t2, ks), w), x2), y2 => named_within(t2, ks, k, K.and.r(Sl.Term.within(t1, ks), Sl.Term.within(t2, ks), w), y2))
    case Bk.Term.Eql{+t1, +t2, +t3}:
      or_has(Sp.Term.names_it(t1, k), Bool.or(Sp.Term.names_it(t2, k), Sp.Term.names_it(t3, k)), Has(ks, k), h, x3 => named_within(t1, ks, k, K.and.l(Sl.Term.within(t1, ks), Sl.Term.within(t2, ks), K.and.l(Bool.and(Sl.Term.within(t1, ks), Sl.Term.within(t2, ks)), Sl.Term.within(t3, ks), w)), x3), y3 => or_has(Sp.Term.names_it(t2, k), Sp.Term.names_it(t3, k), Has(ks, k), y3, x2 => named_within(t2, ks, k, K.and.r(Sl.Term.within(t1, ks), Sl.Term.within(t2, ks), K.and.l(Bool.and(Sl.Term.within(t1, ks), Sl.Term.within(t2, ks)), Sl.Term.within(t3, ks), w)), x2), y2 => named_within(t3, ks, k, K.and.r(Bool.and(Sl.Term.within(t1, ks), Sl.Term.within(t2, ks)), Sl.Term.within(t3, ks), w), y2)))
    case Bk.Term.Rwt{+t1, +t2, +t3}:
      or_has(Sp.Term.names_it(t1, k), Bool.or(Sp.Term.names_it(t2, k), Sp.Term.names_it(t3, k)), Has(ks, k), h, x3 => named_within(t1, ks, k, K.and.l(Sl.Term.within(t1, ks), Sl.Term.within(t2, ks), K.and.l(Bool.and(Sl.Term.within(t1, ks), Sl.Term.within(t2, ks)), Sl.Term.within(t3, ks), w)), x3), y3 => or_has(Sp.Term.names_it(t2, k), Sp.Term.names_it(t3, k), Has(ks, k), y3, x2 => named_within(t2, ks, k, K.and.r(Sl.Term.within(t1, ks), Sl.Term.within(t2, ks), K.and.l(Bool.and(Sl.Term.within(t1, ks), Sl.Term.within(t2, ks)), Sl.Term.within(t3, ks), w)), x2), y2 => named_within(t3, ks, k, K.and.r(Bool.and(Sl.Term.within(t1, ks), Sl.Term.within(t2, ks)), Sl.Term.within(t3, ks), w), y2)))
    case Bk.Term.Var{i}:
      K.ff(Has(ks, k), h)
    case Bk.Term.Enu{ns}:
      K.ff(Has(ks, k), h)
    case Bk.Term.Lab{n}:
      K.ff(Has(ks, k), h)
    case Bk.Term.Efq{}:
      K.ff(Has(ks, k), h)
    case Bk.Term.Rfl{}:
      K.ff(Has(ks, k), h)

def defs_named_within(ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +w: {Sl.Defs.within(ds, ks) == True{} : Bool}, h: {Sp.Defs.name_it(ds, k) == True{} : Bool}) -> Has(ks, k):
  match ds:
    case Nil{}:
      K.ff(Has(ks, k), h)
    case Con{Bk.Def{n, +T, +v, o}, +rest}:
      +wh = K.and.l(Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)), Sl.Defs.within(rest, ks), w)
      or_has(Bool.or(Sp.Term.names_it(T, k), Sp.Term.names_it(v, k)), Sp.Defs.name_it(rest, k), Has(ks, k), h,
        x => or_has(Sp.Term.names_it(T, k), Sp.Term.names_it(v, k), Has(ks, k), x,
          y => named_within(T, ks, k, K.and.l(Sl.Term.within(T, ks), Sl.Term.within(v, ks), wh), y),
          y => named_within(v, ks, k, K.and.r(Sl.Term.within(T, ks), Sl.Term.within(v, ks), wh), y)),
        x => defs_named_within(rest, ks, k, K.and.r(Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)), Sl.Defs.within(rest, ks), w), x))

# The first misnamed one of a term
# --------------------------------

# whether a name with this mark is there twice, or not at all
def Mark(twice: Bool) -> Maybe<&2, Bool>:
  match twice:
    case True{}:
      Some{True{}}
    case False{}:
      None{}

def Misnamed.Ok(+names: Nm.Trie<Bool>, m: V.Misnamed) -> Data:
  match m:
    case V.Misnamed{twice, +k}:
      {Nm.Trie.get(Bool, k, names) == Mark(twice) : Maybe<&2, Bool>}

def Misnamed.k(m: V.Misnamed) -> List<&2, Word(8n)>:
  match m:
    case V.Misnamed{_, k}:
      k

type Bad<-names: Nm.Trie<Bool>, -here: Bool, -rest: Maybe<&2, V.Misnamed>, -m: V.Misnamed> is Data:
  Bad.here{e: {here == True{} : Bool}, ok: Misnamed.Ok(names, m)}
  Bad.rest{e: {rest == Some{m} : Maybe<&2, V.Misnamed>}}

def some_or(x: Maybe<&2, V.Misnamed>, d: V.Misnamed) -> V.Misnamed:
  match x:
    case Some{a}:
      a
    case None{}:
      d

def some_eq(+a: V.Misnamed, -b: V.Misnamed, h: {Some{a} == Some{b} : Maybe<&2, V.Misnamed>}) -> {a == b : V.Misnamed}:
  Equal.cong(Maybe<&2, V.Misnamed>, V.Misnamed, x => some_or(x, a), Some{a}, Some{b}, h)

def name_bad(+names: Nm.Trie<Bool>, +k: List<&2, Word(8n)>, x: Maybe<&2, Bool>, -rest: Maybe<&2, V.Misnamed>, +m: V.Misnamed, ex: {Nm.Trie.get(Bool, k, names) == x : Maybe<&2, Bool>},
  h: {V.Name.bad(x, k, rest) == Some{m} : Maybe<&2, V.Misnamed>}) -> Bad<names, Sd.Name.is_eq(k, Misnamed.k(m)), rest, m>:
  match x:
    case Some{False{}}:
      Bad.rest{h}
    case Some{True{}}:
      %some_eq(V.Misnamed{True{}, k}, m, h) : Bad<names, Sd.Name.is_eq(k, Misnamed.k(_)), rest, _>
      Bad.here{Np.name.refl(k), ex}
    case None{}:
      %some_eq(V.Misnamed{False{}, k}, m, h) : Bad<names, Sd.Name.is_eq(k, Misnamed.k(_)), rest, _>
      Bad.here{Np.name.refl(k), ex}

def bad_right(-names: Nm.Trie<Bool>, a: Bool, -b: Bool, -rest: Maybe<&2, V.Misnamed>, -m: V.Misnamed, x: Bad<names, b, rest, m>) -> Bad<names, Bool.or(a, b), rest, m>:
  match x:
    case Bad.here{e, ok}:
      Bad.here{or.r(a, b, e), ok}
    case Bad.rest{e}:
      Bad.rest{e}

# a names it, or else what follows a says who does
def bad_then(-names: Nm.Trie<Bool>, a: Bool, -b: Bool, -mid: Maybe<&2, V.Misnamed>, -rest: Maybe<&2, V.Misnamed>, -m: V.Misnamed, x: Bad<names, a, mid, m>,
  go: {mid == Some{m} : Maybe<&2, V.Misnamed>} -> Bad<names, b, rest, m>) -> Bad<names, Bool.or(a, b), rest, m>:
  match x:
    case Bad.here{e, ok}:
      Bad.here{or.l(a, b, e), ok}
    case Bad.rest{e}:
      bad_right(names, a, b, rest, m, go(e))

def term_bad(t: Bk.Term, +names: Nm.Trie<Bool>, -rest: Maybe<&2, V.Misnamed>, +m: V.Misnamed, h: {V.Term.bad(t, names, rest) == Some{m} : Maybe<&2, V.Misnamed>}) ->
  Bad<names, Sp.Term.names_it(t, Misnamed.k(m)), rest, m>:
  match t:
    case Bk.Term.Ref{+k}:
      name_bad(names, k, Nm.Trie.get(Bool, k, names), rest, m, {==}, h)
    case Bk.Term.Ann{+t1, +t2}:
      bad_then(names, Sp.Term.names_it(t1, Misnamed.k(m)), Sp.Term.names_it(t2, Misnamed.k(m)), V.Term.bad(t2, names, rest), rest, m, term_bad(t1, names, V.Term.bad(t2, names, rest), m, h), x2 => term_bad(t2, names, rest, m, x2))
    case Bk.Term.Let{q, +t1, +t2}:
      bad_then(names, Sp.Term.names_it(t1, Misnamed.k(m)), Sp.Term.names_it(t2, Misnamed.k(m)), V.Term.bad(t2, names, rest), rest, m, term_bad(t1, names, V.Term.bad(t2, names, rest), m, h), x2 => term_bad(t2, names, rest, m, x2))
    case Bk.Term.Typ{+t1}:
      term_bad(t1, names, rest, m, h)
    case Bk.Term.Min{+t1, +t2}:
      bad_then(names, Sp.Term.names_it(t1, Misnamed.k(m)), Sp.Term.names_it(t2, Misnamed.k(m)), V.Term.bad(t2, names, rest), rest, m, term_bad(t1, names, V.Term.bad(t2, names, rest), m, h), x2 => term_bad(t2, names, rest, m, x2))
    case Bk.Term.All{q, +t1, +t2}:
      bad_then(names, Sp.Term.names_it(t1, Misnamed.k(m)), Sp.Term.names_it(t2, Misnamed.k(m)), V.Term.bad(t2, names, rest), rest, m, term_bad(t1, names, V.Term.bad(t2, names, rest), m, h), x2 => term_bad(t2, names, rest, m, x2))
    case Bk.Term.Lam{q, +t1}:
      term_bad(t1, names, rest, m, h)
    case Bk.Term.App{q, +t1, +t2}:
      bad_then(names, Sp.Term.names_it(t1, Misnamed.k(m)), Sp.Term.names_it(t2, Misnamed.k(m)), V.Term.bad(t2, names, rest), rest, m, term_bad(t1, names, V.Term.bad(t2, names, rest), m, h), x2 => term_bad(t2, names, rest, m, x2))
    case Bk.Term.Sig{q, +t1, +t2}:
      bad_then(names, Sp.Term.names_it(t1, Misnamed.k(m)), Sp.Term.names_it(t2, Misnamed.k(m)), V.Term.bad(t2, names, rest), rest, m, term_bad(t1, names, V.Term.bad(t2, names, rest), m, h), x2 => term_bad(t2, names, rest, m, x2))
    case Bk.Term.Tup{q, +t1, +t2}:
      bad_then(names, Sp.Term.names_it(t1, Misnamed.k(m)), Sp.Term.names_it(t2, Misnamed.k(m)), V.Term.bad(t2, names, rest), rest, m, term_bad(t1, names, V.Term.bad(t2, names, rest), m, h), x2 => term_bad(t2, names, rest, m, x2))
    case Bk.Term.Prj{+t1}:
      term_bad(t1, names, rest, m, h)
    case Bk.Term.Mat{q, +t1, +t2}:
      bad_then(names, Sp.Term.names_it(t1, Misnamed.k(m)), Sp.Term.names_it(t2, Misnamed.k(m)), V.Term.bad(t2, names, rest), rest, m, term_bad(t1, names, V.Term.bad(t2, names, rest), m, h), x2 => term_bad(t2, names, rest, m, x2))
    case Bk.Term.Eql{+t1, +t2, +t3}:
      bad_then(names, Sp.Term.names_it(t1, Misnamed.k(m)), Bool.or(Sp.Term.names_it(t2, Misnamed.k(m)), Sp.Term.names_it(t3, Misnamed.k(m))), V.Term.bad(t2, names, V.Term.bad(t3, names, rest)), rest, m, term_bad(t1, names, V.Term.bad(t2, names, V.Term.bad(t3, names, rest)), m, h), x3 => bad_then(names, Sp.Term.names_it(t2, Misnamed.k(m)), Sp.Term.names_it(t3, Misnamed.k(m)), V.Term.bad(t3, names, rest), rest, m, term_bad(t2, names, V.Term.bad(t3, names, rest), m, x3), x2 => term_bad(t3, names, rest, m, x2)))
    case Bk.Term.Rwt{+t1, +t2, +t3}:
      bad_then(names, Sp.Term.names_it(t1, Misnamed.k(m)), Bool.or(Sp.Term.names_it(t2, Misnamed.k(m)), Sp.Term.names_it(t3, Misnamed.k(m))), V.Term.bad(t2, names, V.Term.bad(t3, names, rest)), rest, m, term_bad(t1, names, V.Term.bad(t2, names, V.Term.bad(t3, names, rest)), m, h), x3 => bad_then(names, Sp.Term.names_it(t2, Misnamed.k(m)), Sp.Term.names_it(t3, Misnamed.k(m)), V.Term.bad(t3, names, rest), rest, m, term_bad(t2, names, V.Term.bad(t3, names, rest), m, x3), x2 => term_bad(t3, names, rest, m, x2)))
    case Bk.Term.Var{i}:
      Bad.rest{h}
    case Bk.Term.Enu{ns}:
      Bad.rest{h}
    case Bk.Term.Lab{n}:
      Bad.rest{h}
    case Bk.Term.Efq{}:
      Bad.rest{h}
    case Bk.Term.Rfl{}:
      Bad.rest{h}

# Why a def that a term names can not be proven
# ---------------------------------------------

def hint_or(m: Maybe<&2, Sl.Hint>, -rest: Maybe<&2, Sl.Hint>, -P: Sl.Hint -> Data, x: Sp.Maybe.Every(Sl.Hint, m, P), y: Sp.Maybe.Every(Sl.Hint, rest, P)) -> Sp.Maybe.Every(Sl.Hint, V.Hint.or(m, rest), P):
  match m:
    case Some{h}:
      x
    case None{}:
      y

def term_hint(t: Bk.Term, +s: Nm.Trie<Sl.Hint>, -rest: Maybe<&2, Sl.Hint>, -P: Sl.Hint -> Data, +e: Sp.Trie.Every(Sl.Hint, s, P), y: Sp.Maybe.Every(Sl.Hint, rest, P)) -> Sp.Maybe.Every(Sl.Hint, V.Term.hint(t, s, rest), P):
  match t:
    case Bk.Term.Ref{+k}:
      hint_or(Nm.Trie.get(Sl.Hint, k, s), rest, P, E.get(Sl.Hint, k, s, P, e), y)
    case Bk.Term.Ann{+t1, +t2}:
      term_hint(t1, s, V.Term.hint(t2, s, rest), P, e, term_hint(t2, s, rest, P, e, y))
    case Bk.Term.Let{q, +t1, +t2}:
      term_hint(t1, s, V.Term.hint(t2, s, rest), P, e, term_hint(t2, s, rest, P, e, y))
    case Bk.Term.Typ{+t1}:
      term_hint(t1, s, rest, P, e, y)
    case Bk.Term.Min{+t1, +t2}:
      term_hint(t1, s, V.Term.hint(t2, s, rest), P, e, term_hint(t2, s, rest, P, e, y))
    case Bk.Term.All{q, +t1, +t2}:
      term_hint(t1, s, V.Term.hint(t2, s, rest), P, e, term_hint(t2, s, rest, P, e, y))
    case Bk.Term.Lam{q, +t1}:
      term_hint(t1, s, rest, P, e, y)
    case Bk.Term.App{q, +t1, +t2}:
      term_hint(t1, s, V.Term.hint(t2, s, rest), P, e, term_hint(t2, s, rest, P, e, y))
    case Bk.Term.Sig{q, +t1, +t2}:
      term_hint(t1, s, V.Term.hint(t2, s, rest), P, e, term_hint(t2, s, rest, P, e, y))
    case Bk.Term.Tup{q, +t1, +t2}:
      term_hint(t1, s, V.Term.hint(t2, s, rest), P, e, term_hint(t2, s, rest, P, e, y))
    case Bk.Term.Prj{+t1}:
      term_hint(t1, s, rest, P, e, y)
    case Bk.Term.Mat{q, +t1, +t2}:
      term_hint(t1, s, V.Term.hint(t2, s, rest), P, e, term_hint(t2, s, rest, P, e, y))
    case Bk.Term.Eql{+t1, +t2, +t3}:
      term_hint(t1, s, V.Term.hint(t2, s, V.Term.hint(t3, s, rest)), P, e, term_hint(t2, s, V.Term.hint(t3, s, rest), P, e, term_hint(t3, s, rest, P, e, y)))
    case Bk.Term.Rwt{+t1, +t2, +t3}:
      term_hint(t1, s, V.Term.hint(t2, s, V.Term.hint(t3, s, rest)), P, e, term_hint(t2, s, V.Term.hint(t3, s, rest), P, e, term_hint(t3, s, rest, P, e, y)))
    case Bk.Term.Var{i}:
      y
    case Bk.Term.Enu{ns}:
      y
    case Bk.Term.Lab{n}:
      y
    case Bk.Term.Efq{}:
      y
    case Bk.Term.Rfl{}:
      y
