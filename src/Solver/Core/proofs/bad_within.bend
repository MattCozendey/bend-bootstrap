import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Shared/proofs/kit.bend as K
import ../rest.bend as Y
import ../solver.bend as V
import ../solver_laws.bend as Sl
import ./solver_named.bend as Bo

# A book with no misnamed def names only its own defs
# ====================================================
#
# When no term of the book names a def that is not there (Hints.bad of ../solver.bend is empty), each name in a def is
# one of the book: the book is closed under what it names, as the core that stays needs.

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Bad() -> Data:
  Maybe<&2, V.Misnamed>

# no name of t is misnamed, and nor was any before it (rest)
type Ok<-t: Bk.Term, -ks: Names(), -rest: Bad()> is Data:
  Ok{r: {rest == None{} : Bad()}, w: {Sl.Term.within(t, ks) == True{} : Bool}}

def no_bad(-G: Data, -m: V.Misnamed, h: {Some{m} == None{} : Bad()}) -> G:
  K.ft(G, Equal.cong(Bad(), Bool, x => Maybe.is_some(&2, V.Misnamed, x), Some{m}, None{}, h))

def ref_ok(m: Maybe<&2, Bool>, +ks: Names(), +k: Name(), -rest: Bad(), em: {Nm.Trie.get(Bool, k, V.Names.of(ks)) == m : Maybe<&2, Bool>}, h: {V.Name.bad(m, k, rest) == None{} : Bad()}) -> Ok<Bk.Term.Ref{k}, ks, rest>:
  match m:
    case Some{False{}}:
      Ok{h, Equal.trans(Bool, Th.Names.has(ks, k), Y.Marks.has(k, V.Names.of(ks)), True{}, Equal.sym(Bool, Y.Marks.has(k, V.Names.of(ks)), Th.Names.has(ks, k), Bo.named(ks, k)),
        (%Equal.sym(Maybe<&2, Bool>, Nm.Trie.get(Bool, k, V.Names.of(ks)), Some{False{}}, em) : {Maybe.is_some(&2, Bool, _) == True{} : Bool}; {==}))}
    case Some{True{}}:
      no_bad(Ok<Bk.Term.Ref{k}, ks, rest>, V.Misnamed{True{}, k}, h)
    case None{}:
      no_bad(Ok<Bk.Term.Ref{k}, ks, rest>, V.Misnamed{False{}, k}, h)

def ok_of(-t: Bk.Term, -ks: Names(), -rest: Bad(), -wb: Bool, ew: {wb == Sl.Term.within(t, ks) : Bool}, r: {rest == None{} : Bad()}, w: {wb == True{} : Bool}) -> Ok<t, ks, rest>:
  Ok{r, (%ew : {_ == True{} : Bool}; w)}

def two_next(+a: Bk.Term, +b: Bk.Term, -t: Bk.Term, +ks: Names(), -rest: Bad(), ew: {Bool.and(Sl.Term.within(a, ks), Sl.Term.within(b, ks)) == Sl.Term.within(t, ks) : Bool},
  w1: {Sl.Term.within(a, ks) == True{} : Bool}, y: Ok<b, ks, rest>) -> Ok<t, ks, rest>:
  match y:
    case Ok{r2, w2}:
      ok_of(t, ks, rest, Bool.and(Sl.Term.within(a, ks), Sl.Term.within(b, ks)), ew, r2, K.and.i(Sl.Term.within(a, ks), Sl.Term.within(b, ks), w1, w2))

def two(+a: Bk.Term, +b: Bk.Term, -t: Bk.Term, +ks: Names(), -rest: Bad(), ew: {Bool.and(Sl.Term.within(a, ks), Sl.Term.within(b, ks)) == Sl.Term.within(t, ks) : Bool},
  x: Ok<a, ks, V.Term.bad(b, V.Names.of(ks), rest)>, go: {V.Term.bad(b, V.Names.of(ks), rest) == None{} : Bad()} -> Ok<b, ks, rest>) -> Ok<t, ks, rest>:
  match x:
    case Ok{r1, w1}:
      two_next(a, b, t, ks, rest, ew, w1, go(r1))

def one(+a: Bk.Term, -t: Bk.Term, +ks: Names(), -rest: Bad(), ew: {Sl.Term.within(a, ks) == Sl.Term.within(t, ks) : Bool}, x: Ok<a, ks, rest>) -> Ok<t, ks, rest>:
  match x:
    case Ok{r, w}:
      ok_of(t, ks, rest, Sl.Term.within(a, ks), ew, r, w)

# no name of the term is misnamed: each one is in ks
def three_c(+a: Bk.Term, +b: Bk.Term, +c: Bk.Term, -t: Bk.Term, +ks: Names(), -rest: Bad(),
  ew: {Bool.and(Bool.and(Sl.Term.within(a, ks), Sl.Term.within(b, ks)), Sl.Term.within(c, ks)) == Sl.Term.within(t, ks) : Bool},
  w1: {Sl.Term.within(a, ks) == True{} : Bool}, w2: {Sl.Term.within(b, ks) == True{} : Bool}, z: Ok<c, ks, rest>) -> Ok<t, ks, rest>:
  match z:
    case Ok{r3, w3}:
      +ab = Bool.and(Sl.Term.within(a, ks), Sl.Term.within(b, ks))
      ok_of(t, ks, rest, Bool.and(ab, Sl.Term.within(c, ks)), ew, r3, K.and.i(ab, Sl.Term.within(c, ks), K.and.i(Sl.Term.within(a, ks), Sl.Term.within(b, ks), w1, w2), w3))

def three_b(+a: Bk.Term, +b: Bk.Term, +c: Bk.Term, -t: Bk.Term, +ks: Names(), -rest: Bad(),
  ew: {Bool.and(Bool.and(Sl.Term.within(a, ks), Sl.Term.within(b, ks)), Sl.Term.within(c, ks)) == Sl.Term.within(t, ks) : Bool},
  w1: {Sl.Term.within(a, ks) == True{} : Bool}, y: Ok<b, ks, V.Term.bad(c, V.Names.of(ks), rest)>, gc: {V.Term.bad(c, V.Names.of(ks), rest) == None{} : Bad()} -> Ok<c, ks, rest>) -> Ok<t, ks, rest>:
  match y:
    case Ok{r2, w2}:
      three_c(a, b, c, t, ks, rest, ew, w1, w2, gc(r2))

def three(+a: Bk.Term, +b: Bk.Term, +c: Bk.Term, -t: Bk.Term, +ks: Names(), -rest: Bad(),
  ew: {Bool.and(Bool.and(Sl.Term.within(a, ks), Sl.Term.within(b, ks)), Sl.Term.within(c, ks)) == Sl.Term.within(t, ks) : Bool},
  x: Ok<a, ks, V.Term.bad(b, V.Names.of(ks), V.Term.bad(c, V.Names.of(ks), rest))>,
  gb: {V.Term.bad(b, V.Names.of(ks), V.Term.bad(c, V.Names.of(ks), rest)) == None{} : Bad()} -> Ok<b, ks, V.Term.bad(c, V.Names.of(ks), rest)>,
  gc: {V.Term.bad(c, V.Names.of(ks), rest) == None{} : Bad()} -> Ok<c, ks, rest>) -> Ok<t, ks, rest>:
  match x:
    case Ok{r1, w1}:
      three_b(a, b, c, t, ks, rest, ew, w1, gb(r1), gc)

def within(t: Bk.Term, +ks: Names(), -rest: Bad(), h: {V.Term.bad(t, V.Names.of(ks), rest) == None{} : Bad()}) -> Ok<t, ks, rest>:
  match t:
    case Bk.Term.Var{_}:
      Ok{h, {==}}
    case Bk.Term.Ref{+k}:
      ref_ok(Nm.Trie.get(Bool, k, V.Names.of(ks)), ks, k, rest, {==}, h)
    case Bk.Term.Ann{+x, +T}:
      two(x, T, Bk.Term.Ann{x, T}, ks, rest, {==}, within(x, ks, V.Term.bad(T, V.Names.of(ks), rest), h), e => within(T, ks, rest, e))
    case Bk.Term.Let{+q, +v, +f}:
      two(v, f, Bk.Term.Let{q, v, f}, ks, rest, {==}, within(v, ks, V.Term.bad(f, V.Names.of(ks), rest), h), e => within(f, ks, rest, e))
    case Bk.Term.Typ{+q}:
      one(q, Bk.Term.Typ{q}, ks, rest, {==}, within(q, ks, rest, h))
    case Bk.Term.Min{+a, +b}:
      two(a, b, Bk.Term.Min{a, b}, ks, rest, {==}, within(a, ks, V.Term.bad(b, V.Names.of(ks), rest), h), e => within(b, ks, rest, e))
    case Bk.Term.All{+q, +A, +B}:
      two(A, B, Bk.Term.All{q, A, B}, ks, rest, {==}, within(A, ks, V.Term.bad(B, V.Names.of(ks), rest), h), e => within(B, ks, rest, e))
    case Bk.Term.Lam{+q, +f}:
      one(f, Bk.Term.Lam{q, f}, ks, rest, {==}, within(f, ks, rest, h))
    case Bk.Term.App{+q, +f, +x}:
      two(f, x, Bk.Term.App{q, f, x}, ks, rest, {==}, within(f, ks, V.Term.bad(x, V.Names.of(ks), rest), h), e => within(x, ks, rest, e))
    case Bk.Term.Sig{+q, +A, +B}:
      two(A, B, Bk.Term.Sig{q, A, B}, ks, rest, {==}, within(A, ks, V.Term.bad(B, V.Names.of(ks), rest), h), e => within(B, ks, rest, e))
    case Bk.Term.Tup{+q, +a, +b}:
      two(a, b, Bk.Term.Tup{q, a, b}, ks, rest, {==}, within(a, ks, V.Term.bad(b, V.Names.of(ks), rest), h), e => within(b, ks, rest, e))
    case Bk.Term.Prj{+x}:
      one(x, Bk.Term.Prj{x}, ks, rest, {==}, within(x, ks, rest, h))
    case Bk.Term.Enu{_}:
      Ok{h, {==}}
    case Bk.Term.Lab{_}:
      Ok{h, {==}}
    case Bk.Term.Mat{+k, +x, +m}:
      two(x, m, Bk.Term.Mat{k, x, m}, ks, rest, {==}, within(x, ks, V.Term.bad(m, V.Names.of(ks), rest), h), e => within(m, ks, rest, e))
    case Bk.Term.Efq{}:
      Ok{h, {==}}
    case Bk.Term.Eql{+a, +b, +T}:
      three(a, b, T, Bk.Term.Eql{a, b, T}, ks, rest, {==}, within(a, ks, V.Term.bad(b, V.Names.of(ks), V.Term.bad(T, V.Names.of(ks), rest)), h),
        e => within(b, ks, V.Term.bad(T, V.Names.of(ks), rest), e), e => within(T, ks, rest, e))
    case Bk.Term.Rfl{}:
      Ok{h, {==}}
    case Bk.Term.Rwt{+e, +P, +f}:
      three(e, P, f, Bk.Term.Rwt{e, P, f}, ks, rest, {==}, within(e, ks, V.Term.bad(P, V.Names.of(ks), V.Term.bad(f, V.Names.of(ks), rest)), h),
        g => within(P, ks, V.Term.bad(f, V.Names.of(ks), rest), g), g => within(f, ks, rest, g))

# The defs
# --------
