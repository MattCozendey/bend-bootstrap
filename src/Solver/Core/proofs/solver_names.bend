import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/proofs/kit.bend as K
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ./solver_every.bend as E
import ./term_refs.bend as Tr

# The names in a term and in a book
# =================================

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
  Tr.with_term(t, u => @+w0: {Sl.Term.within(u, ks) == True{} : Bool} -> {Sp.Term.names_it(u, k) == True{} : Bool} -> Has(ks, k), +u => +w0 => h0 =>
    Tr.rand_or_yes(~List<&2, List<&2, Word(8n)>>, ~List<&2, Word(8n)>, ~False{}, ~(ks0 => n => Th.Names.has(ks0, n)), ~(k0 => n => Sd.Name.is_eq(n, k0)), ~(ks0 => k0 => Has(ks0, k0)),
      ~(ks0 => k0 => n => hw => he => has_eq(ks0, n, k0, hw, he)),
      ks, k, Tr.rtree(u), (%Tr.within_eq(ks, u) : {_ == True{} : Bool}; w0), (%Tr.names_it_eq(k, u) : {_ == True{} : Bool}; h0)))(w, h)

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

def bad_step(+ns: Nm.Trie<Bool>, +k: List<&2, Word(8n)>, +r: Maybe<&2, V.Misnamed>) -> Maybe<&2, V.Misnamed>:
  V.Name.bad(Nm.Trie.get(Bool, k, ns), k, r)

def term_bad_go(x: Tr.RTree, +names: Nm.Trie<Bool>, -rest: Maybe<&2, V.Misnamed>, +m: V.Misnamed,
  h: {Tr.rfold(~Nm.Trie<Bool>, ~Maybe<&2, V.Misnamed>, ~bad_step, names, x, rest) == Some{m} : Maybe<&2, V.Misnamed>}) ->
  Bad<names, Tr.ror(~List<&2, Word(8n)>, ~(k0 => n => Sd.Name.is_eq(n, k0)), Misnamed.k(m), x), rest, m>:
  match x:
    case Tr.RTree.nil{}:
      Bad.rest{h}
    case Tr.RTree.ref{+k}:
      name_bad(names, k, Nm.Trie.get(Bool, k, names), rest, m, {==}, h)
    case Tr.RTree.two{+t1, +t2}:
      +km = Misnamed.k(m)
      -r2 = Tr.rfold(~Nm.Trie<Bool>, ~Maybe<&2, V.Misnamed>, ~bad_step, names, t2, rest)
      bad_then(names, Tr.ror(~List<&2, Word(8n)>, ~(k0 => n => Sd.Name.is_eq(n, k0)), km, t1), Tr.ror(~List<&2, Word(8n)>, ~(k0 => n => Sd.Name.is_eq(n, k0)), km, t2), r2, rest, m,
        term_bad_go(t1, names, r2, m, h), x2 => term_bad_go(t2, names, rest, m, x2))
    case Tr.RTree.tri{+t1, +t2, +t3}:
      +km = Misnamed.k(m)
      -r3 = Tr.rfold(~Nm.Trie<Bool>, ~Maybe<&2, V.Misnamed>, ~bad_step, names, t3, rest)
      -r2 = Tr.rfold(~Nm.Trie<Bool>, ~Maybe<&2, V.Misnamed>, ~bad_step, names, t2, r3)
      +b1 = Tr.ror(~List<&2, Word(8n)>, ~(k0 => n => Sd.Name.is_eq(n, k0)), km, t1)
      +b2 = Tr.ror(~List<&2, Word(8n)>, ~(k0 => n => Sd.Name.is_eq(n, k0)), km, t2)
      +b3 = Tr.ror(~List<&2, Word(8n)>, ~(k0 => n => Sd.Name.is_eq(n, k0)), km, t3)
      bad_then(names, b1, Bool.or(b2, b3), r2, rest, m, term_bad_go(t1, names, r2, m, h),
        x3 => bad_then(names, b2, b3, r3, rest, m, term_bad_go(t2, names, r3, m, x3), x2 => term_bad_go(t3, names, rest, m, x2)))

def term_bad(t: Bk.Term, +names: Nm.Trie<Bool>, -rest: Maybe<&2, V.Misnamed>, +m: V.Misnamed, h: {V.Term.bad(t, names, rest) == Some{m} : Maybe<&2, V.Misnamed>}) ->
  Bad<names, Sp.Term.names_it(t, Misnamed.k(m)), rest, m>:
  Tr.with_term(t, u => {V.Term.bad(u, names, rest) == Some{m} : Maybe<&2, V.Misnamed>} -> Bad<names, Sp.Term.names_it(u, Misnamed.k(m)), rest, m>, +u => h0 =>
    (%Equal.sym(Bool, Sp.Term.names_it(u, Misnamed.k(m)), Tr.ror(~List<&2, Word(8n)>, ~(k0 => n => Sd.Name.is_eq(n, k0)), Misnamed.k(m), Tr.rtree(u)), Tr.names_it_eq(Misnamed.k(m), u)) : Bad<names, _, rest, m>
      term_bad_go(Tr.rtree(u), names, rest, m, (%Tr.bad_eq(names, u, rest) : {_ == Some{m} : Maybe<&2, V.Misnamed>}; h0))))(h)
