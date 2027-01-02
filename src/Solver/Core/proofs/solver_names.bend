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
import ../../../Shared/proofs/split.bend as By
import ../../../Theory/swaps.bend as Sw
import ./refs.bend as Rf
import ../../../Shared/proofs/bools.bend as Bo
import ./terms.bend as Te

# The names in a term and in a book
# =================================

# A term within some names, that names k
# --------------------------------------
def Has(ks: List<&2, List<&2, Word(8n)>>, k: List<&2, Word(8n)>) -> Data:
  K.Yes(Th.Names.has(ks, k))

# a says it, or else b does
def or_has(a: Bool, -b: Bool, -G: Data, h: K.Yes(Bool.or(a, b)), l: K.Yes(a) -> G, r: K.Yes(b) -> G) -> G:
  match a:
    case True{}:
      l({==})
    case False{}:
      r(h)

def named_within(+t: Bk.Term, +ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +w: K.Yes(Sl.Term.within(t, ks)), h: K.Yes(Sp.Term.names_it(t, k))) -> Has(ks, k):
  Rf.has(t, Rf.Test.list{ks}, w, k, By.bool.of(Th.Names.has(Sw.Term.refs(t, Nil{}), k), b => K.Yes(b), _ => {==}, e => Rf.true_no(K.Yes(False{}), Sp.Term.names_it(t, k), K.not.t(Sp.Term.names_it(t, k), Rf.head(t, Rf.Test.other{k}, Nil{}, Rf.other_all(Sw.Term.refs(t, Nil{}), k, e))), h)))

def defs_named_within(ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +w: K.Yes(Sl.Defs.within(ds, ks)), h: K.Yes(Sp.Defs.name_it(ds, k))) -> Has(ks, k):
  match ds:
    case Nil{}:
      K.ff(Has(ks, k), h)
    case Con{Bk.Def{_, +T, +v, _}, +rest}:
      +wh = K.and.l(Te.and.within(T, ks, v), Sl.Defs.within(rest, ks), w)
      or_has(Bool.or(Sp.Term.names_it(T, k), Sp.Term.names_it(v, k)), Sp.Defs.name_it(rest, k), Has(ks, k), h,
        x => or_has(Sp.Term.names_it(T, k), Sp.Term.names_it(v, k), Has(ks, k), x,
          y => named_within(T, ks, k, K.and.l(Sl.Term.within(T, ks), Sl.Term.within(v, ks), wh), y),
          y => named_within(v, ks, k, K.and.r(Sl.Term.within(T, ks), Sl.Term.within(v, ks), wh), y)),
        x => defs_named_within(rest, ks, k, K.and.r(Te.and.within(T, ks, v), Sl.Defs.within(rest, ks), w), x))

# The first misnamed one of a term
# --------------------------------

# whether a name with this mark is there twice, or not at all
def Mark(twice: Bool) -> Maybe<&2, Bool>:
  match twice:
    case True{}:
      Some{twice}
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
  Bad.here{e: K.Yes(here), ok: Misnamed.Ok(names, m)}
  Bad.rest{e: {rest == Some{m} : Maybe<&2, V.Misnamed>}}

def some_eq(+a: V.Misnamed, -b: V.Misnamed, h: {Some{a} == Some{b} : Maybe<&2, V.Misnamed>}) -> {a == b : V.Misnamed}:
  Equal.cong(Maybe<&2, V.Misnamed>, V.Misnamed, x => By.maybe(V.Misnamed, x, x2 => V.Misnamed, a, a2 => a2), Some{a}, Some{b}, h)

# a names it, or else what follows a says who does
def bad_then(-names: Nm.Trie<Bool>, a: Bool, -b: Bool, -mid: Maybe<&2, V.Misnamed>, -rest: Maybe<&2, V.Misnamed>, -m: V.Misnamed, x: Bad<names, a, mid, m>,
  go: {mid == Some{m} : Maybe<&2, V.Misnamed>} -> Bad<names, b, rest, m>) -> Bad<names, Bool.or(a, b), rest, m>:
  match x:
    case Bad.here{e, ok}:
      Bad.here{Bo.or.l(a, b, e), ok}
    case Bad.rest{e}:
      {\{Bad.here: e2 => ok2 => Bad.here{Bo.or.r(a, b, e2), ok2}; \{Bad.rest: w2976 => Bad.rest{w2976}; \{}}} : @x2: Bad<names, b, rest, m> -> Bad<names, Bool.or(a, b), rest, m>}(go(e))

def bads(ks: List<&2, List<&2, Word(8n)>>, +names: Nm.Trie<Bool>, -rest: Maybe<&2, V.Misnamed>, +m: V.Misnamed, h: {Rf.Bads(ks, names, rest) == Some{m} : Maybe<&2, V.Misnamed>}) -> Bad<names, Th.Names.has(ks, Misnamed.k(m)), rest, m>:
  match ks:
    case Nil{}:
      Bad.rest{h}
    case Con{+k, +more}:
      -t1 = Rf.Bads(more, names, rest)
      bad_then(names, Sd.Name.is_eq(k, Misnamed.k(m)), Th.Names.has(more, Misnamed.k(m)), t1, rest, m,
        {\{Some: \{False: ex2 => h2 => Bad.rest{h2}; \{True: ex2 => h2 => (%some_eq(V.Misnamed{True{}, k}, m, h2) : Bad<names, Sd.Name.is_eq(k, Misnamed.k(_)), t1, _>; Bad.here{Np.name.refl(k), ex2}); \{}}}; \{None: ex2 => h2 => (%some_eq(V.Misnamed{False{}, k}, m, h2) : Bad<names, Sd.Name.is_eq(k, Misnamed.k(_)), t1, _>; Bad.here{Np.name.refl(k), ex2}); \{}}} : @x4: Maybe<&2, Bool> -> @ex2: {Nm.Trie.get(Bool, k, names) == x4 : Maybe<&2, Bool>} -> @h2: {V.Name.bad(x4, k, t1) == Some{m} : Maybe<&2, V.Misnamed>} -> Bad<names, Sd.Name.is_eq(k, Misnamed.k(m)), t1, m>}(Nm.Trie.get(Bool, k, names), {==}, h),
        g => bads(more, names, rest, m, g))

def bad_named(+t: Bk.Term, -names: Nm.Trie<Bool>, -rest: Maybe<&2, V.Misnamed>, +m: V.Misnamed, x: Bad<names, Th.Names.has(Sw.Term.refs(t, Nil{}), Misnamed.k(m)), rest, m>) -> Bad<names, Sp.Term.names_it(t, Misnamed.k(m)), rest, m>:
  match x:
    case Bad.here{+e, ok}:
      Bad.here{By.bool.of(Sp.Term.names_it(t, Misnamed.k(m)), b => K.Yes(b), _ => {==}, e2 => Rf.no_self(K.Yes(False{}), Misnamed.k(m), Rf.has(t, Rf.Test.other{Misnamed.k(m)}, K.not.f(Sp.Term.names_it(t, Misnamed.k(m)), e2), Misnamed.k(m), e))), ok}
    case Bad.rest{e}:
      Bad.rest{e}

def term_bad(+t: Bk.Term, +names: Nm.Trie<Bool>, -rest: Maybe<&2, V.Misnamed>, +m: V.Misnamed, h: {V.Term.bad(t, names, rest) == Some{m} : Maybe<&2, V.Misnamed>}) ->
  Bad<names, Sp.Term.names_it(t, Misnamed.k(m)), rest, m>:
  bad_named(t, names, rest, m, bads(Sw.Term.refs(t, Nil{}), names, rest, m, (%Rf.bad_is(t, names, rest) : {_ == Some{m} : Maybe<&2, V.Misnamed>}; h)))
def or.l(-a: Bool, -b: Bool, h: {a == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, h) : {Bool.or(_, b) == True{} : Bool}
  {==}

def or.r(a: Bool, -b: Bool, h: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h
