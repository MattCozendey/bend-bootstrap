import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/swaps.bend as Sw
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/split.bend as By
import ../edit.bend as E
import ../rest.bend as Y
import ../../spec.bend as D
import ../solver.bend as V
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ./meaning.bend as Mg
import ./solver_closed.bend as Cl
import ../../../Theory/proofs/act.bend as Ac
import ../../../Shared/proofs/bools.bend as Bo
import ./terms.bend as Te

# The names in a term
# ===================
#
# Sw.Term.refs(t, l) has the names in the term t, in order, and then l. A test of the names of a term asks nothing else of
# the term: it is the same test of each name of this list. So what holds of names goes by the list, and not by the forms
# of a term.

def refs.subst(t: Bk.Term, xs: List<&2, Bk.Term>, d: Nat, m: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  Sw.Term.refs(Ev.Term.subst(t, xs, d), m)

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def Marks() -> Data:
  Nm.Trie<Bool>

type Test is Data:
  # the name is in the list; closed; not in the set; below the level; not the name k0
  Test.list{ks: Names()}
  Test.closed{s: Marks(), names: Marks()}
  Test.clear{s: Marks()}
  Test.below{l: Nat}
  Test.other{k0: Name()}

def Test.name(e: Test, +k: Name()) -> Bool:
  match e:
    case Test.list{ks}:
      Th.Names.has(ks, k)
    case Test.closed{s, names}:
      Cl.Name.is_closed(k, s, names)
    case Test.clear{s}:
      Bool.not(Y.Marks.has(k, s))
    case Test.below{l}:
      Mg.Name.below(k, l)
    case Test.other{k0}:
      Bool.not(Sd.Name.is_eq(k, k0))

def Test.term(e: Test, t: Bk.Term) -> Bool:
  match e:
    case Test.list{ks}:
      Sl.Term.within(t, ks)
    case Test.closed{s, names}:
      Cl.Term.closed(t, s, names)
    case Test.clear{s}:
      Bool.not(E.Term.hits(t, s))
    case Test.below{l}:
      Mg.Term.below(t, l)
    case Test.other{k0}:
      Bool.not(Sp.Term.names_it(t, k0))

def and.term(+e: Test, x: Bk.Term, T: Bk.Term) -> Bool:
  Bool.and(Test.term(e, x), Test.term(e, T))


def Test.all(+e: Test, ks: Names()) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{k, rest}:
      Bool.and(Test.name(e, k), Test.all(e, rest))

# the test of a term is the test of its parts
def Test.Parts(+e: Test, t: Bk.Term) -> Data:
  match t:
    case Bk.Term.Var{i}:
      K.Yes(Test.term(e, Bk.Term.Var{i}))
    case Bk.Term.Ref{k}:
      {Test.term(e, Bk.Term.Ref{k}) == Test.name(e, k) : Bool}
    case Bk.Term.Ann{x, T}:
      {Test.term(e, Bk.Term.Ann{x, T}) == and.term(e, x, T) : Bool}
    case Bk.Term.Let{q, v, f}:
      {Test.term(e, Bk.Term.Let{q, v, f}) == and.term(e, v, f) : Bool}
    case Bk.Term.Typ{x}:
      {Test.term(e, Bk.Term.Typ{x}) == Test.term(e, x) : Bool}
    case Bk.Term.Min{a, b}:
      {Test.term(e, Bk.Term.Min{a, b}) == and.term(e, a, b) : Bool}
    case Bk.Term.All{q, A, B}:
      {Test.term(e, Bk.Term.All{q, A, B}) == and.term(e, A, B) : Bool}
    case Bk.Term.Lam{q, f}:
      {Test.term(e, Bk.Term.Lam{q, f}) == Test.term(e, f) : Bool}
    case Bk.Term.App{q, f, x}:
      {Test.term(e, Bk.Term.App{q, f, x}) == and.term(e, f, x) : Bool}
    case Bk.Term.Sig{q, A, B}:
      {Test.term(e, Bk.Term.Sig{q, A, B}) == and.term(e, A, B) : Bool}
    case Bk.Term.Tup{q, a, b}:
      {Test.term(e, Bk.Term.Tup{q, a, b}) == and.term(e, a, b) : Bool}
    case Bk.Term.Prj{x}:
      {Test.term(e, Bk.Term.Prj{x}) == Test.term(e, x) : Bool}
    case Bk.Term.Enu{ks}:
      K.Yes(Test.term(e, Bk.Term.Enu{ks}))
    case Bk.Term.Lab{k}:
      K.Yes(Test.term(e, Bk.Term.Lab{k}))
    case Bk.Term.Mat{k, g, w}:
      {Test.term(e, Bk.Term.Mat{k, g, w}) == and.term(e, g, w) : Bool}
    case Bk.Term.Efq{}:
      K.Yes(Test.term(e, Bk.Term.Efq{}))
    case Bk.Term.Eql{a, b, T}:
      {Test.term(e, Bk.Term.Eql{a, b, T}) == Bool.and(Test.term(e, a), and.term(e, b, T)) : Bool}
    case Bk.Term.Rfl{}:
      K.Yes(Test.term(e, Bk.Term.Rfl{}))
    case Bk.Term.Rwt{y, P, f}:
      {Test.term(e, Bk.Term.Rwt{y, P, f}) == Bool.and(Test.term(e, y), and.term(e, P, f)) : Bool}
def nor(a: Bool, -b: Bool) -> {Bool.not(Bool.or(a, b)) == Bool.and(Bool.not(a), Bool.not(b)) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def nor3(a: Bool, b: Bool, -c: Bool) -> {Bool.not(Bool.or(a, Bool.or(b, c))) == Bool.and(Bool.not(a), Bool.and(Bool.not(b), Bool.not(c))) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      nor(b, c)
def parts.list(t: Bk.Term, +ks: Names()) -> Test.Parts(Test.list{ks}, t):
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{a, b, T}:
      K.assoc(Sl.Term.within(a, ks), Sl.Term.within(b, ks), Sl.Term.within(T, ks))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{y, P, f}:
      K.assoc(Sl.Term.within(y, ks), Sl.Term.within(P, ks), Sl.Term.within(f, ks))

def parts.closed(t: Bk.Term, -s: Marks(), -names: Marks()) -> Test.Parts(Test.closed{s, names}, t):
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def parts.clear(t: Bk.Term, +s: Marks()) -> Test.Parts(Test.clear{s}, t):
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{x, T}:
      nor(E.Term.hits(x, s), E.Term.hits(T, s))
    case Bk.Term.Let{_, v, f}:
      nor(E.Term.hits(v, s), E.Term.hits(f, s))
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{a, b}:
      nor(E.Term.hits(a, s), E.Term.hits(b, s))
    case Bk.Term.All{_, A, B}:
      nor(E.Term.hits(A, s), E.Term.hits(B, s))
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, f, x}:
      nor(E.Term.hits(f, s), E.Term.hits(x, s))
    case Bk.Term.Sig{_, A, B}:
      nor(E.Term.hits(A, s), E.Term.hits(B, s))
    case Bk.Term.Tup{_, a, b}:
      nor(E.Term.hits(a, s), E.Term.hits(b, s))
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, g, w}:
      nor(E.Term.hits(g, s), E.Term.hits(w, s))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{a, b, T}:
      nor3(E.Term.hits(a, s), E.Term.hits(b, s), E.Term.hits(T, s))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{y, P, f}:
      nor3(E.Term.hits(y, s), E.Term.hits(P, s), E.Term.hits(f, s))

def parts.below(t: Bk.Term, -l: Nat) -> Test.Parts(Test.below{l}, t):
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def parts.other(t: Bk.Term, +k0: Name()) -> Test.Parts(Test.other{k0}, t):
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{x, T}:
      nor(Sp.Term.names_it(x, k0), Sp.Term.names_it(T, k0))
    case Bk.Term.Let{_, v, f}:
      nor(Sp.Term.names_it(v, k0), Sp.Term.names_it(f, k0))
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{a, b}:
      nor(Sp.Term.names_it(a, k0), Sp.Term.names_it(b, k0))
    case Bk.Term.All{_, A, B}:
      nor(Sp.Term.names_it(A, k0), Sp.Term.names_it(B, k0))
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, f, x}:
      nor(Sp.Term.names_it(f, k0), Sp.Term.names_it(x, k0))
    case Bk.Term.Sig{_, A, B}:
      nor(Sp.Term.names_it(A, k0), Sp.Term.names_it(B, k0))
    case Bk.Term.Tup{_, a, b}:
      nor(Sp.Term.names_it(a, k0), Sp.Term.names_it(b, k0))
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, g, w}:
      nor(Sp.Term.names_it(g, k0), Sp.Term.names_it(w, k0))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{a, b, T}:
      nor3(Sp.Term.names_it(a, k0), Sp.Term.names_it(b, k0), Sp.Term.names_it(T, k0))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{y, P, f}:
      nor3(Sp.Term.names_it(y, k0), Sp.Term.names_it(P, k0), Sp.Term.names_it(f, k0))

def parts(e: Test, t: Bk.Term) -> Test.Parts(e, t):
  match e:
    case Test.list{ks}:
      parts.list(t, ks)
    case Test.closed{s, names}:
      parts.closed(t, s, names)
    case Test.clear{s}:
      parts.clear(t, s)
    case Test.below{l}:
      parts.below(t, l)
    case Test.other{k0}:
      parts.other(t, k0)

# ks has the names of w, and then l
def To(+e: Test, +w: Bk.Term, l: Names(), ks: Names()) -> Data:
  {Bool.and(Test.term(e, w), Test.all(e, l)) == Test.all(e, ks) : Bool}

def Is(+e: Test, +x: Bk.Term, +l: Names()) -> Data:
  To(e, x, l, Sw.Term.refs(x, l))

def one(-e: Test, -w: Bk.Term, -b: Bool, -l: Names(), h: {Test.term(e, w) == b : Bool}) -> {Bool.and(Test.term(e, w), Test.all(e, l)) == Bool.and(b, Test.all(e, l)) : Bool}:
  Equal.cong(Bool, Bool, a => Bool.and(a, Test.all(e, l)), Test.term(e, w), b, h)

def two.at(a: Bool, -b: Bool, -c: Bool, -m: Bool, -n: Bool, h: {Bool.and(a, m) == n : Bool}, g: {Bool.and(b, c) == m : Bool}) -> {Bool.and(Bool.and(a, b), c) == n : Bool}:
  match a:
    case True{}:
      %h : {Bool.and(b, c) == _ : Bool}
      g
    case False{}:
      h

# a term w of the two parts x and y, or of three
def two(+e: Test, -w: Bk.Term, +x: Bk.Term, +y: Bk.Term, +l: Names(), h: {Test.term(e, w) == and.term(e, x, y) : Bool}, f: Is(e, x, Sw.Term.refs(y, l)), g: Is(e, y, l)) -> To(e, w, l, Te.refs.refs(x, y, l)):
  %Equal.sym(Bool, Test.term(e, w), and.term(e, x, y), h) : {Bool.and(_, Test.all(e, l)) == Test.all(e, Te.refs.refs(x, y, l)) : Bool}
  two.at(Test.term(e, x), Test.term(e, y), Test.all(e, l), Test.all(e, Sw.Term.refs(y, l)), Test.all(e, Te.refs.refs(x, y, l)), f, g)

def three(+e: Test, -w: Bk.Term, +x: Bk.Term, +y: Bk.Term, +z: Bk.Term, +l: Names(), h: {Test.term(e, w) == Bool.and(Test.term(e, x), and.term(e, y, z)) : Bool}, f: Is(e, x, Te.refs.refs(y, z, l)), g: Is(e, y, Sw.Term.refs(z, l)), j: Is(e, z, l)) -> To(e, w, l, Sw.Term.refs(x, Te.refs.refs(y, z, l))):
  -t1 = Te.refs.refs(y, z, l)
  %Equal.sym(Bool, Test.term(e, w), Bool.and(Test.term(e, x), and.term(e, y, z)), h) : {Bool.and(_, Test.all(e, l)) == Test.all(e, Sw.Term.refs(x, t1)) : Bool}
  two.at(Test.term(e, x), and.term(e, y, z), Test.all(e, l), Test.all(e, t1), Test.all(e, Sw.Term.refs(x, t1)), f,
    two.at(Test.term(e, y), Test.term(e, z), Test.all(e, l), Test.all(e, Sw.Term.refs(z, l)), Test.all(e, t1), g, j))

# the walk of all forms
def goes(t: Bk.Term, +e: Test, +l: Names()) -> Is(e, t, l):
  match t:
    case Bk.Term.Var{+i}:
      one(e, Bk.Term.Var{i}, True{}, l, parts(e, Bk.Term.Var{i}))
    case Bk.Term.Ref{+k}:
      one(e, Bk.Term.Ref{k}, Test.name(e, k), l, parts(e, Bk.Term.Ref{k}))
    case Bk.Term.Ann{+x, +T}:
      two(e, Bk.Term.Ann{x, T}, x, T, l, parts(e, Bk.Term.Ann{x, T}), goes(x, e, Sw.Term.refs(T, l)), goes(T, e, l))
    case Bk.Term.Let{+q, +v, +f}:
      two(e, Bk.Term.Let{q, v, f}, v, f, l, parts(e, Bk.Term.Let{q, v, f}), goes(v, e, Sw.Term.refs(f, l)), goes(f, e, l))
    case Bk.Term.Typ{+x}:
      %goes(x, e, l) : {Bool.and(Test.term(e, Bk.Term.Typ{x}), Test.all(e, l)) == _ : Bool}
      one(e, Bk.Term.Typ{x}, Test.term(e, x), l, parts(e, Bk.Term.Typ{x}))
    case Bk.Term.Min{+a, +b}:
      two(e, Bk.Term.Min{a, b}, a, b, l, parts(e, Bk.Term.Min{a, b}), goes(a, e, Sw.Term.refs(b, l)), goes(b, e, l))
    case Bk.Term.All{+q, +A, +B}:
      two(e, Bk.Term.All{q, A, B}, A, B, l, parts(e, Bk.Term.All{q, A, B}), goes(A, e, Sw.Term.refs(B, l)), goes(B, e, l))
    case Bk.Term.Lam{+q, +f}:
      %goes(f, e, l) : {Bool.and(Test.term(e, Bk.Term.Lam{q, f}), Test.all(e, l)) == _ : Bool}
      one(e, Bk.Term.Lam{q, f}, Test.term(e, f), l, parts(e, Bk.Term.Lam{q, f}))
    case Bk.Term.App{+q, +f, +x}:
      two(e, Bk.Term.App{q, f, x}, f, x, l, parts(e, Bk.Term.App{q, f, x}), goes(f, e, Sw.Term.refs(x, l)), goes(x, e, l))
    case Bk.Term.Sig{+q, +A, +B}:
      two(e, Bk.Term.Sig{q, A, B}, A, B, l, parts(e, Bk.Term.Sig{q, A, B}), goes(A, e, Sw.Term.refs(B, l)), goes(B, e, l))
    case Bk.Term.Tup{+q, +a, +b}:
      two(e, Bk.Term.Tup{q, a, b}, a, b, l, parts(e, Bk.Term.Tup{q, a, b}), goes(a, e, Sw.Term.refs(b, l)), goes(b, e, l))
    case Bk.Term.Prj{+x}:
      %goes(x, e, l) : {Bool.and(Test.term(e, Bk.Term.Prj{x}), Test.all(e, l)) == _ : Bool}
      one(e, Bk.Term.Prj{x}, Test.term(e, x), l, parts(e, Bk.Term.Prj{x}))
    case Bk.Term.Enu{+ks}:
      one(e, Bk.Term.Enu{ks}, True{}, l, parts(e, Bk.Term.Enu{ks}))
    case Bk.Term.Lab{+k}:
      one(e, Bk.Term.Lab{k}, True{}, l, parts(e, Bk.Term.Lab{k}))
    case Bk.Term.Mat{+k, +g, +w}:
      two(e, Bk.Term.Mat{k, g, w}, g, w, l, parts(e, Bk.Term.Mat{k, g, w}), goes(g, e, Sw.Term.refs(w, l)), goes(w, e, l))
    case Bk.Term.Efq{}:
      one(e, Bk.Term.Efq{}, True{}, l, parts(e, Bk.Term.Efq{}))
    case Bk.Term.Eql{+a, +b, +T}:
      three(e, Bk.Term.Eql{a, b, T}, a, b, T, l, parts(e, Bk.Term.Eql{a, b, T}), goes(a, e, Te.refs.refs(b, T, l)), goes(b, e, Sw.Term.refs(T, l)), goes(T, e, l))
    case Bk.Term.Rfl{}:
      one(e, Bk.Term.Rfl{}, True{}, l, parts(e, Bk.Term.Rfl{}))
    case Bk.Term.Rwt{+y, +P, +f}:
      three(e, Bk.Term.Rwt{y, P, f}, y, P, f, l, parts(e, Bk.Term.Rwt{y, P, f}), goes(y, e, Te.refs.refs(P, f, l)), goes(P, e, Sw.Term.refs(f, l)), goes(f, e, l))

def Good(+e: Test, +t: Bk.Term) -> Data:
  K.Yes(Test.term(e, t))

# What holds of each name
# -----------------------

def Has(ks: Names(), k: Name()) -> Data:
  K.Yes(Th.Names.has(ks, k))

def Yes(+e: Test, +k: Name()) -> Data:
  K.Yes(Test.name(e, k))

def all_has(ks: Names(), +e: Test, +k: Name(), +h: K.Yes(Test.all(e, ks)), hk: Has(ks, k)) -> Yes(e, k):
  match ks:
    case Nil{}:
      K.ff(Yes(e, k), hk)
    case Con{+j, +rest}:
      By.bool.of(Sd.Name.is_eq(j, k), b => @x: K.Yes(Te.or.of2(b, rest, k)) -> Yes(e, k), +eb => x => (%Np.name.eq(j, k, eb) : Yes(e, _); K.and.l(Test.name(e, j), Test.all(e, rest), h)), eb => x => all_has(rest, e, k, K.and.r(Test.name(e, j), Test.all(e, rest), h), x))(hk)

# a name of ks that fails the test
def Fails(ks: Names(), +e: Test) -> Data:
  Sigma<&2, &2, Name(), k => K.P2(Has(ks, k), K.No(Test.name(e, k)))>

def Found(b: Bool, ks: Names(), e: Test) -> Data:
  match b:
    case True{}:
      Unit
    case False{}:
      Fails(ks, e)

def found_next(+j: Name(), +rest: Names(), +e: Test, x: Fails(rest, e)) -> Fails(Con{j, rest}, e):
  (+k, y) = x
  (h, f) = y
  (k, (Bo.or.r(Sd.Name.is_eq(j, k), Th.Names.has(rest, k), h), f))

def found(ks: Names(), +e: Test) -> Found(Test.all(e, ks), ks, e):
  match ks:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      By.bool.of(Test.name(e, j), b => Found(Bool.and(b, Test.all(e, rest)), Con{j, rest}, e), _ =>
        By.bool(Test.all(e, rest), b => Found(b, rest, e) -> Found(b, Con{j, rest}, e), _ => Unit{}, x => found_next(j, rest, e, x))(found(rest, e)),
        f => (j, (Bo.or.l(Sd.Name.is_eq(j, j), Th.Names.has(rest, j), Np.name.refl(j)), f)))

def fails_no(-G: Type, -ks: Names(), +e: Test, x: Fails(ks, e), f: @+k: Name() -> @+o: Has(ks, k) -> Yes(e, k)) -> G:
  (+k, y) = x
  (+h, no) = y
  K.ff(G, (%no : {_ == True{} : Bool}; f(k, h)))

# the test holds of a list, and of a term, when it holds of each name there
def all(+ks: Names(), +e: Test, f: @+k: Name() -> @+o: Has(ks, k) -> Yes(e, k)) -> K.Yes(Test.all(e, ks)):
  By.bool(Test.all(e, ks), b => Found(b, ks, e) -> (@+k: Name() -> @+o: Has(ks, k) -> Yes(e, k)) -> K.Yes(b), _ => _ => {==}, x => g => fails_no(K.Yes(False{}), ks, e, x, g))(found(ks, e), f)

def Of(+t: Bk.Term, +k: Name()) -> Data:
  Has(Sw.Term.refs(t, Nil{}), k)

def tail(+t: Bk.Term, +e: Test, +l: Names(), h: K.Yes(Test.all(e, Sw.Term.refs(t, l)))) -> K.Yes(Test.all(e, l)):
  K.and.r(Test.term(e, t), Test.all(e, l), (%Equal.sym(Bool, Bool.and(Test.term(e, t), Test.all(e, l)), Test.all(e, Sw.Term.refs(t, l)), goes(t, e, l)) : K.Yes(_); h))

def head(+t: Bk.Term, +e: Test, +l: Names(), h: K.Yes(Test.all(e, Sw.Term.refs(t, l)))) -> Good(e, t):
  K.and.l(Test.term(e, t), Test.all(e, l), (%Equal.sym(Bool, Bool.and(Test.term(e, t), Test.all(e, l)), Test.all(e, Sw.Term.refs(t, l)), goes(t, e, l)) : K.Yes(_); h))

def both(+t: Bk.Term, +e: Test, +l: Names(), h: Good(e, t), hl: K.Yes(Test.all(e, l))) -> K.Yes(Test.all(e, Sw.Term.refs(t, l))):
  %goes(t, e, l) : K.Yes(_)
  K.and.i(Test.term(e, t), Test.all(e, l), h, hl)

def every(+t: Bk.Term, +e: Test, f: @+k: Name() -> @+o: Of(t, k) -> Yes(e, k)) -> Good(e, t):
  head(t, e, Nil{}, all(Sw.Term.refs(t, Nil{}), e, f))

def has(+t: Bk.Term, +e: Test, h: Good(e, t), +k: Name(), hk: Of(t, k)) -> Yes(e, k):
  all_has(Sw.Term.refs(t, Nil{}), e, k, both(t, e, Nil{}, h, {==}), hk)

# Under a shift and a substitution
# --------------------------------

# a shift keeps the names
def shifted(t: Bk.Term, +d: Nat, +c: Nat, +l: Names(), +m: Names(), e: {l == m : Names()}) -> {Sw.Term.refs(Ev.Term.shift(t, d, c), l) == Sw.Term.refs(t, m) : Names()}:
  match t:
    case Bk.Term.Var{_}:
      e
    case Bk.Term.Ref{+k}:
      %e : {Con{k, l} == Con{k, _} : Names()}
      {==}
    case Bk.Term.Ann{+x, +T}:
      shifted(x, d, c, Sw.Term.refs(Ev.Term.shift(T, d, c), l), Sw.Term.refs(T, m), shifted(T, d, c, l, m, e))
    case Bk.Term.Let{_, +v, +f}:
      shifted(v, d, c, Sw.Term.refs(Ev.Term.shift(f, d, 1n+c), l), Sw.Term.refs(f, m), shifted(f, d, 1n+c, l, m, e))
    case Bk.Term.Typ{+x}:
      shifted(x, d, c, l, m, e)
    case Bk.Term.Min{+a, +b}:
      shifted(a, d, c, Sw.Term.refs(Ev.Term.shift(b, d, c), l), Sw.Term.refs(b, m), shifted(b, d, c, l, m, e))
    case Bk.Term.All{_, +A, +B}:
      shifted(A, d, c, Sw.Term.refs(Ev.Term.shift(B, d, 1n+c), l), Sw.Term.refs(B, m), shifted(B, d, 1n+c, l, m, e))
    case Bk.Term.Lam{_, +f}:
      shifted(f, d, 1n+c, l, m, e)
    case Bk.Term.App{_, +f, +x}:
      shifted(f, d, c, Sw.Term.refs(Ev.Term.shift(x, d, c), l), Sw.Term.refs(x, m), shifted(x, d, c, l, m, e))
    case Bk.Term.Sig{_, +A, +B}:
      shifted(A, d, c, Sw.Term.refs(Ev.Term.shift(B, d, 1n+c), l), Sw.Term.refs(B, m), shifted(B, d, 1n+c, l, m, e))
    case Bk.Term.Tup{_, +a, +b}:
      shifted(a, d, c, Sw.Term.refs(Ev.Term.shift(b, d, c), l), Sw.Term.refs(b, m), shifted(b, d, c, l, m, e))
    case Bk.Term.Prj{+x}:
      shifted(x, d, c, l, m, e)
    case Bk.Term.Enu{_}:
      e
    case Bk.Term.Lab{_}:
      e
    case Bk.Term.Mat{_, +g, +w}:
      shifted(g, d, c, Sw.Term.refs(Ev.Term.shift(w, d, c), l), Sw.Term.refs(w, m), shifted(w, d, c, l, m, e))
    case Bk.Term.Efq{}:
      e
    case Bk.Term.Eql{+a, +b, +T}:
      shifted(a, d, c, Sw.Term.refs(Ev.Term.shift(b, d, c), Sw.Term.refs(Ev.Term.shift(T, d, c), l)), Te.refs.refs(b, T, m), shifted(b, d, c, Sw.Term.refs(Ev.Term.shift(T, d, c), l), Sw.Term.refs(T, m), shifted(T, d, c, l, m, e)))
    case Bk.Term.Rfl{}:
      e
    case Bk.Term.Rwt{+y, +P, +f}:
      shifted(y, d, c, Sw.Term.refs(Ev.Term.shift(P, d, 2n+c), Sw.Term.refs(Ev.Term.shift(f, d, c), l)), Te.refs.refs(P, f, m), shifted(P, d, 2n+c, Sw.Term.refs(Ev.Term.shift(f, d, c), l), Sw.Term.refs(f, m), shifted(f, d, c, l, m, e)))

def shift_ok(+t: Bk.Term, +d: Nat, +c: Nat, +e: Test, h: Good(e, t)) -> Good(e, Ev.Term.shift(t, d, c)):
  head(Ev.Term.shift(t, d, c), e, Nil{}, (%Equal.sym(Names(), Sw.Term.refs(Ev.Term.shift(t, d, c), Nil{}), Sw.Term.refs(t, Nil{}), shifted(t, d, c, Nil{}, Nil{}, {==})) : K.Yes(Test.all(e, _)); both(t, e, Nil{}, h, {==})))

def Test.terms(+e: Test, xs: List<&2, Bk.Term>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, rest}:
      Bool.and(Test.term(e, x), Test.terms(e, rest))

def sub_ok(xs: List<&2, Bk.Term>, +i: Nat, +e: Test, +h: K.Yes(Test.terms(e, xs))) -> Good(e, Ev.Env.sub(xs, i)):
  match xs i:
    case Nil{} j:
      parts(e, Bk.Term.Var{j})
    case Con{+x, +rest} 0n:
      K.and.l(Test.term(e, x), Test.terms(e, rest), h)
    case Con{+x, +rest} 1n+p:
      sub_ok(rest, p, e, K.and.r(Test.term(e, x), Test.terms(e, rest), h))

# a substitution of terms that pass keeps the test, and a term of which an instance passes passes
def into(t: Bk.Term, +xs: List<&2, Bk.Term>, +d: Nat, +e: Test, +l: Names(), +m: Names(), +hx: K.Yes(Test.terms(e, xs)), +h: K.Yes(Test.all(e, Sw.Term.refs(t, l))), +hm: K.Yes(Test.all(e, m))) -> K.Yes(Test.all(e, refs.subst(t, xs, d, m))):
  match t:
    case Bk.Term.Var{+i}:
      both(Ev.Term.lift(xs, d, i), e, m, By.nat(d, d2 => Good(e, Ev.Term.lift(xs, d2, i)), sub_ok(xs, i, e, hx), +p => By.bool(Nat.is_lt(i, 1n+p), b => Good(e, Ev.Term.lift.at(b, i, Ev.Term.shift(Ev.Env.sub(xs, Nat.sub(i, 1n+p)), 1n+p, 0n))), parts(e, Bk.Term.Var{i}), shift_ok(Ev.Env.sub(xs, Nat.sub(i, 1n+p)), 1n+p, 0n, e, sub_ok(xs, Nat.sub(i, 1n+p), e, hx)))), hm)
    case Bk.Term.Ref{+k}:
      K.and.i(Test.name(e, k), Test.all(e, m), K.and.l(Test.name(e, k), Test.all(e, l), h), hm)
    case Bk.Term.Ann{+x, +T}:
      into(x, xs, d, e, Sw.Term.refs(T, l), refs.subst(T, xs, d, m), hx, h, into(T, xs, d, e, l, m, hx, tail(x, e, Sw.Term.refs(T, l), h), hm))
    case Bk.Term.Let{_, +v, +f}:
      into(v, xs, d, e, Sw.Term.refs(f, l), Sw.Term.refs(Ev.Term.subst(f, xs, 1n+d), m), hx, h, into(f, xs, 1n+d, e, l, m, hx, tail(v, e, Sw.Term.refs(f, l), h), hm))
    case Bk.Term.Typ{+x}:
      into(x, xs, d, e, l, m, hx, h, hm)
    case Bk.Term.Min{+a, +b}:
      into(a, xs, d, e, Sw.Term.refs(b, l), refs.subst(b, xs, d, m), hx, h, into(b, xs, d, e, l, m, hx, tail(a, e, Sw.Term.refs(b, l), h), hm))
    case Bk.Term.All{_, +A, +B}:
      into(A, xs, d, e, Sw.Term.refs(B, l), Sw.Term.refs(Ev.Term.subst(B, xs, 1n+d), m), hx, h, into(B, xs, 1n+d, e, l, m, hx, tail(A, e, Sw.Term.refs(B, l), h), hm))
    case Bk.Term.Lam{_, +f}:
      into(f, xs, 1n+d, e, l, m, hx, h, hm)
    case Bk.Term.App{_, +f, +x}:
      into(f, xs, d, e, Sw.Term.refs(x, l), refs.subst(x, xs, d, m), hx, h, into(x, xs, d, e, l, m, hx, tail(f, e, Sw.Term.refs(x, l), h), hm))
    case Bk.Term.Sig{_, +A, +B}:
      into(A, xs, d, e, Sw.Term.refs(B, l), Sw.Term.refs(Ev.Term.subst(B, xs, 1n+d), m), hx, h, into(B, xs, 1n+d, e, l, m, hx, tail(A, e, Sw.Term.refs(B, l), h), hm))
    case Bk.Term.Tup{_, +a, +b}:
      into(a, xs, d, e, Sw.Term.refs(b, l), refs.subst(b, xs, d, m), hx, h, into(b, xs, d, e, l, m, hx, tail(a, e, Sw.Term.refs(b, l), h), hm))
    case Bk.Term.Prj{+x}:
      into(x, xs, d, e, l, m, hx, h, hm)
    case Bk.Term.Enu{_}:
      hm
    case Bk.Term.Lab{_}:
      hm
    case Bk.Term.Mat{_, +g, +w}:
      into(g, xs, d, e, Sw.Term.refs(w, l), refs.subst(w, xs, d, m), hx, h, into(w, xs, d, e, l, m, hx, tail(g, e, Sw.Term.refs(w, l), h), hm))
    case Bk.Term.Efq{}:
      hm
    case Bk.Term.Eql{+a, +b, +T}:
      into(a, xs, d, e, Te.refs.refs(b, T, l), Sw.Term.refs(Ev.Term.subst(b, xs, d), refs.subst(T, xs, d, m)), hx, h, into(b, xs, d, e, Sw.Term.refs(T, l), refs.subst(T, xs, d, m), hx, tail(a, e, Te.refs.refs(b, T, l), h), into(T, xs, d, e, l, m, hx, tail(b, e, Sw.Term.refs(T, l), tail(a, e, Te.refs.refs(b, T, l), h)), hm)))
    case Bk.Term.Rfl{}:
      hm
    case Bk.Term.Rwt{+y, +P, +f}:
      into(y, xs, d, e, Te.refs.refs(P, f, l), Sw.Term.refs(Ev.Term.subst(P, xs, 2n+d), refs.subst(f, xs, d, m)), hx, h, into(P, xs, 2n+d, e, Sw.Term.refs(f, l), refs.subst(f, xs, d, m), hx, tail(y, e, Te.refs.refs(P, f, l), h), into(f, xs, d, e, l, m, hx, tail(P, e, Sw.Term.refs(f, l), tail(y, e, Te.refs.refs(P, f, l), h)), hm)))

def back(t: Bk.Term, +xs: List<&2, Bk.Term>, +d: Nat, +e: Test, +l: Names(), +m: Names(), +h: K.Yes(Test.all(e, refs.subst(t, xs, d, l))), +hm: K.Yes(Test.all(e, m))) -> K.Yes(Test.all(e, Sw.Term.refs(t, m))):
  match t:
    case Bk.Term.Var{_}:
      hm
    case Bk.Term.Ref{+k}:
      K.and.i(Test.name(e, k), Test.all(e, m), K.and.l(Test.name(e, k), Test.all(e, l), h), hm)
    case Bk.Term.Ann{+x, +T}:
      back(x, xs, d, e, refs.subst(T, xs, d, l), Sw.Term.refs(T, m), h, back(T, xs, d, e, l, m, tail(Ev.Term.subst(x, xs, d), e, refs.subst(T, xs, d, l), h), hm))
    case Bk.Term.Let{_, +v, +f}:
      back(v, xs, d, e, Sw.Term.refs(Ev.Term.subst(f, xs, 1n+d), l), Sw.Term.refs(f, m), h, back(f, xs, 1n+d, e, l, m, tail(Ev.Term.subst(v, xs, d), e, Sw.Term.refs(Ev.Term.subst(f, xs, 1n+d), l), h), hm))
    case Bk.Term.Typ{+x}:
      back(x, xs, d, e, l, m, h, hm)
    case Bk.Term.Min{+a, +b}:
      back(a, xs, d, e, refs.subst(b, xs, d, l), Sw.Term.refs(b, m), h, back(b, xs, d, e, l, m, tail(Ev.Term.subst(a, xs, d), e, refs.subst(b, xs, d, l), h), hm))
    case Bk.Term.All{_, +A, +B}:
      back(A, xs, d, e, Sw.Term.refs(Ev.Term.subst(B, xs, 1n+d), l), Sw.Term.refs(B, m), h, back(B, xs, 1n+d, e, l, m, tail(Ev.Term.subst(A, xs, d), e, Sw.Term.refs(Ev.Term.subst(B, xs, 1n+d), l), h), hm))
    case Bk.Term.Lam{_, +f}:
      back(f, xs, 1n+d, e, l, m, h, hm)
    case Bk.Term.App{_, +f, +x}:
      back(f, xs, d, e, refs.subst(x, xs, d, l), Sw.Term.refs(x, m), h, back(x, xs, d, e, l, m, tail(Ev.Term.subst(f, xs, d), e, refs.subst(x, xs, d, l), h), hm))
    case Bk.Term.Sig{_, +A, +B}:
      back(A, xs, d, e, Sw.Term.refs(Ev.Term.subst(B, xs, 1n+d), l), Sw.Term.refs(B, m), h, back(B, xs, 1n+d, e, l, m, tail(Ev.Term.subst(A, xs, d), e, Sw.Term.refs(Ev.Term.subst(B, xs, 1n+d), l), h), hm))
    case Bk.Term.Tup{_, +a, +b}:
      back(a, xs, d, e, refs.subst(b, xs, d, l), Sw.Term.refs(b, m), h, back(b, xs, d, e, l, m, tail(Ev.Term.subst(a, xs, d), e, refs.subst(b, xs, d, l), h), hm))
    case Bk.Term.Prj{+x}:
      back(x, xs, d, e, l, m, h, hm)
    case Bk.Term.Enu{_}:
      hm
    case Bk.Term.Lab{_}:
      hm
    case Bk.Term.Mat{_, +g, +w}:
      back(g, xs, d, e, refs.subst(w, xs, d, l), Sw.Term.refs(w, m), h, back(w, xs, d, e, l, m, tail(Ev.Term.subst(g, xs, d), e, refs.subst(w, xs, d, l), h), hm))
    case Bk.Term.Efq{}:
      hm
    case Bk.Term.Eql{+a, +b, +T}:
      +t2 = refs.subst(T, xs, d, l)
      +t1 = Sw.Term.refs(Ev.Term.subst(b, xs, d), t2)
      back(a, xs, d, e, t1, Te.refs.refs(b, T, m), h, back(b, xs, d, e, t2, Sw.Term.refs(T, m), tail(Ev.Term.subst(a, xs, d), e, t1, h), back(T, xs, d, e, l, m, tail(Ev.Term.subst(b, xs, d), e, t2, tail(Ev.Term.subst(a, xs, d), e, t1, h)), hm)))
    case Bk.Term.Rfl{}:
      hm
    case Bk.Term.Rwt{+y, +P, +f}:
      +t4 = refs.subst(f, xs, d, l)
      +t3 = Sw.Term.refs(Ev.Term.subst(P, xs, 2n+d), t4)
      back(y, xs, d, e, t3, Te.refs.refs(P, f, m), h, back(P, xs, 2n+d, e, t4, Sw.Term.refs(f, m), tail(Ev.Term.subst(y, xs, d), e, t3, h), back(f, xs, d, e, l, m, tail(Ev.Term.subst(P, xs, 2n+d), e, t4, tail(Ev.Term.subst(y, xs, d), e, t3, h)), hm)))

def subst_ok(+t: Bk.Term, +xs: List<&2, Bk.Term>, +d: Nat, +e: Test, h: Good(e, t), hx: K.Yes(Test.terms(e, xs))) -> Good(e, Ev.Term.subst(t, xs, d)):
  head(Ev.Term.subst(t, xs, d), e, Nil{}, into(t, xs, d, e, Nil{}, Nil{}, hx, both(t, e, Nil{}, h, {==}), {==}))

def subst_back(+t: Bk.Term, +xs: List<&2, Bk.Term>, +d: Nat, +e: Test, h: Good(e, Ev.Term.subst(t, xs, d))) -> Good(e, t):
  head(t, e, Nil{}, back(t, xs, d, e, Nil{}, Nil{}, both(Ev.Term.subst(t, xs, d), e, Nil{}, h, {==}), {==}))

def inst_ok(+f: Bk.Term, +v: Bk.Term, +e: Test, hf: Good(e, f), hv: Good(e, v)) -> Good(e, Ev.Term.inst(f, v)):
  subst_ok(f, [v], 0n, e, hf, K.and.i(Test.term(e, v), True{}, hv, {==}))
# Passes over the names
# ---------------------

# the list has the names of the other one
def within(ks: Names(), +js: Names()) -> {Test.all(Test.list{js}, ks) == Th.Names.within(ks, js) : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      %within(rest, js) : {Bool.and(Th.Names.has(js, k), Test.all(Test.list{js}, rest)) == Bool.and(Th.Names.has(js, k), _) : Bool}
      {==}

# the search for a name that is no def's, or of more than one
def Bads(ks: Names(), +names: Marks(), rest: Maybe<&2, V.Misnamed>) -> Maybe<&2, V.Misnamed>:
  match ks:
    case Nil{}:
      rest
    case Con{+k, more}:
      V.Name.bad(Nm.Trie.get(Bool, k, names), k, Bads(more, names, rest))

def bad(t: Bk.Term, +names: Marks(), +l: Names(), -s: Maybe<&2, V.Misnamed>, -rest: Maybe<&2, V.Misnamed>, e: {s == Bads(l, names, rest) : Maybe<&2, V.Misnamed>}) -> {V.Term.bad(t, names, s) == Bads(Sw.Term.refs(t, l), names, rest) : Maybe<&2, V.Misnamed>}:
  match t:
    case Bk.Term.Var{_}:
      e
    case Bk.Term.Ref{+k}:
      Equal.cong(Maybe<&2, V.Misnamed>, Maybe<&2, V.Misnamed>, m => V.Name.bad(Nm.Trie.get(Bool, k, names), k, m), s, Bads(l, names, rest), e)
    case Bk.Term.Ann{+x, +T}:
      bad(x, names, Sw.Term.refs(T, l), V.Term.bad(T, names, s), rest, bad(T, names, l, s, rest, e))
    case Bk.Term.Let{_, +v, +f}:
      bad(v, names, Sw.Term.refs(f, l), V.Term.bad(f, names, s), rest, bad(f, names, l, s, rest, e))
    case Bk.Term.Typ{+x}:
      bad(x, names, l, s, rest, e)
    case Bk.Term.Min{+a, +b}:
      bad(a, names, Sw.Term.refs(b, l), V.Term.bad(b, names, s), rest, bad(b, names, l, s, rest, e))
    case Bk.Term.All{_, +A, +B}:
      bad(A, names, Sw.Term.refs(B, l), V.Term.bad(B, names, s), rest, bad(B, names, l, s, rest, e))
    case Bk.Term.Lam{_, +f}:
      bad(f, names, l, s, rest, e)
    case Bk.Term.App{_, +f, +x}:
      bad(f, names, Sw.Term.refs(x, l), V.Term.bad(x, names, s), rest, bad(x, names, l, s, rest, e))
    case Bk.Term.Sig{_, +A, +B}:
      bad(A, names, Sw.Term.refs(B, l), V.Term.bad(B, names, s), rest, bad(B, names, l, s, rest, e))
    case Bk.Term.Tup{_, +a, +b}:
      bad(a, names, Sw.Term.refs(b, l), V.Term.bad(b, names, s), rest, bad(b, names, l, s, rest, e))
    case Bk.Term.Prj{+x}:
      bad(x, names, l, s, rest, e)
    case Bk.Term.Enu{_}:
      e
    case Bk.Term.Lab{_}:
      e
    case Bk.Term.Mat{_, +g, +w}:
      bad(g, names, Sw.Term.refs(w, l), V.Term.bad(w, names, s), rest, bad(w, names, l, s, rest, e))
    case Bk.Term.Efq{}:
      e
    case Bk.Term.Eql{+a, +b, +T}:
      bad(a, names, Te.refs.refs(b, T, l), V.Term.bad(b, names, V.Term.bad(T, names, s)), rest, bad(b, names, Sw.Term.refs(T, l), V.Term.bad(T, names, s), rest, bad(T, names, l, s, rest, e)))
    case Bk.Term.Rfl{}:
      e
    case Bk.Term.Rwt{+y, +P, +f}:
      bad(y, names, Te.refs.refs(P, f, l), V.Term.bad(P, names, V.Term.bad(f, names, s)), rest, bad(P, names, Sw.Term.refs(f, l), V.Term.bad(f, names, s), rest, bad(f, names, l, s, rest, e)))

def bad_is(+t: Bk.Term, +names: Marks(), -rest: Maybe<&2, V.Misnamed>) -> {V.Term.bad(t, names, rest) == Bads(Sw.Term.refs(t, Nil{}), names, rest) : Maybe<&2, V.Misnamed>}:
  bad(t, names, Nil{}, rest, rest, {==})

# the names, each one time
def Seens(ks: Names(), x: Y.Seen) -> Y.Seen:
  match ks:
    case Nil{}:
      x
    case Con{k, more}:
      Y.Seen.put(Seens(more, x), k)

def seen(t: Bk.Term, +l: Names(), -s: Y.Seen, -z: Y.Seen, e: {s == Seens(l, z) : Y.Seen}) -> {Y.Term.seen(t, s) == Seens(Sw.Term.refs(t, l), z) : Y.Seen}:
  match t:
    case Bk.Term.Var{_}:
      e
    case Bk.Term.Ref{+k}:
      %e : {Y.Seen.put(s, k) == Y.Seen.put(_, k) : Y.Seen}
      {==}
    case Bk.Term.Ann{+x, +T}:
      seen(x, Sw.Term.refs(T, l), Y.Term.seen(T, s), z, seen(T, l, s, z, e))
    case Bk.Term.Let{_, +v, +f}:
      seen(v, Sw.Term.refs(f, l), Y.Term.seen(f, s), z, seen(f, l, s, z, e))
    case Bk.Term.Typ{+x}:
      seen(x, l, s, z, e)
    case Bk.Term.Min{+a, +b}:
      seen(a, Sw.Term.refs(b, l), Y.Term.seen(b, s), z, seen(b, l, s, z, e))
    case Bk.Term.All{_, +A, +B}:
      seen(A, Sw.Term.refs(B, l), Y.Term.seen(B, s), z, seen(B, l, s, z, e))
    case Bk.Term.Lam{_, +f}:
      seen(f, l, s, z, e)
    case Bk.Term.App{_, +f, +x}:
      seen(f, Sw.Term.refs(x, l), Y.Term.seen(x, s), z, seen(x, l, s, z, e))
    case Bk.Term.Sig{_, +A, +B}:
      seen(A, Sw.Term.refs(B, l), Y.Term.seen(B, s), z, seen(B, l, s, z, e))
    case Bk.Term.Tup{_, +a, +b}:
      seen(a, Sw.Term.refs(b, l), Y.Term.seen(b, s), z, seen(b, l, s, z, e))
    case Bk.Term.Prj{+x}:
      seen(x, l, s, z, e)
    case Bk.Term.Enu{_}:
      e
    case Bk.Term.Lab{_}:
      e
    case Bk.Term.Mat{_, +g, +w}:
      seen(g, Sw.Term.refs(w, l), Y.Term.seen(w, s), z, seen(w, l, s, z, e))
    case Bk.Term.Efq{}:
      e
    case Bk.Term.Eql{+a, +b, +T}:
      seen(a, Te.refs.refs(b, T, l), Y.Term.seen(b, Y.Term.seen(T, s)), z, seen(b, Sw.Term.refs(T, l), Y.Term.seen(T, s), z, seen(T, l, s, z, e)))
    case Bk.Term.Rfl{}:
      e
    case Bk.Term.Rwt{+y, +P, +f}:
      seen(y, Te.refs.refs(P, f, l), Y.Term.seen(P, Y.Term.seen(f, s)), z, seen(P, Sw.Term.refs(f, l), Y.Term.seen(f, s), z, seen(f, l, s, z, e)))

def marked(t: Bk.Term, +l: Names(), -s: Marks(), e: {s == V.Marks.of(l) : Marks()}) -> {Y.Term.mark(t, s) == V.Marks.of(Sw.Term.refs(t, l)) : Marks()}:
  match t:
    case Bk.Term.Var{_}:
      e
    case Bk.Term.Ref{+k}:
      %e : {Y.Marks.put(k, s) == Y.Marks.put(k, _) : Marks()}
      {==}
    case Bk.Term.Ann{+x, +T}:
      marked(x, Sw.Term.refs(T, l), Y.Term.mark(T, s), marked(T, l, s, e))
    case Bk.Term.Let{_, +v, +f}:
      marked(v, Sw.Term.refs(f, l), Y.Term.mark(f, s), marked(f, l, s, e))
    case Bk.Term.Typ{+x}:
      marked(x, l, s, e)
    case Bk.Term.Min{+a, +b}:
      marked(a, Sw.Term.refs(b, l), Y.Term.mark(b, s), marked(b, l, s, e))
    case Bk.Term.All{_, +A, +B}:
      marked(A, Sw.Term.refs(B, l), Y.Term.mark(B, s), marked(B, l, s, e))
    case Bk.Term.Lam{_, +f}:
      marked(f, l, s, e)
    case Bk.Term.App{_, +f, +x}:
      marked(f, Sw.Term.refs(x, l), Y.Term.mark(x, s), marked(x, l, s, e))
    case Bk.Term.Sig{_, +A, +B}:
      marked(A, Sw.Term.refs(B, l), Y.Term.mark(B, s), marked(B, l, s, e))
    case Bk.Term.Tup{_, +a, +b}:
      marked(a, Sw.Term.refs(b, l), Y.Term.mark(b, s), marked(b, l, s, e))
    case Bk.Term.Prj{+x}:
      marked(x, l, s, e)
    case Bk.Term.Enu{_}:
      e
    case Bk.Term.Lab{_}:
      e
    case Bk.Term.Mat{_, +g, +w}:
      marked(g, Sw.Term.refs(w, l), Y.Term.mark(w, s), marked(w, l, s, e))
    case Bk.Term.Efq{}:
      e
    case Bk.Term.Eql{+a, +b, +T}:
      marked(a, Te.refs.refs(b, T, l), Y.Term.mark(b, Y.Term.mark(T, s)), marked(b, Sw.Term.refs(T, l), Y.Term.mark(T, s), marked(T, l, s, e)))
    case Bk.Term.Rfl{}:
      e
    case Bk.Term.Rwt{+y, +P, +f}:
      marked(y, Te.refs.refs(P, f, l), Y.Term.mark(P, Y.Term.mark(f, s)), marked(P, Sw.Term.refs(f, l), Y.Term.mark(f, s), marked(f, l, s, e)))

def hits_no(+t: Bk.Term, +s: Marks(), f: @+k: Name() -> @+o: Of(t, k) -> K.No(Y.Marks.has(k, s))) -> K.No(E.Term.hits(t, s)):
  K.not.t(E.Term.hits(t, s), every(t, Test.clear{s}, +k => o => K.not.f(Y.Marks.has(k, s), f(k, o))))

# a def that stays has one of the names
def keep_names(ds: List<&2, Bk.Def>, +ks: Names()) -> K.Yes(Th.Names.within(Te.names.keep(ds, ks), ks)):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      By.bool.of(Th.Names.has(ks, n), b => K.Yes(Th.Names.within(Sl.Defs.names(Te.if.Def(b, n, T, v, o, rest, ks)), ks)), e => K.and.i(Th.Names.has(ks, n), Th.Names.within(Te.names.keep(rest, ks), ks), e, keep_names(rest, ks)), e => keep_names(rest, ks))

# One name of a term
# ------------------

def true_no(-G: Type, -b: Bool, e: K.No(b), h: K.Yes(b)) -> G:
  K.ff(G, (%e : {_ == True{} : Bool}; h))

def no_self(-G: Type, +j: Name(), h: Yes(Test.other{j}, j)) -> G:
  true_no(G, Sd.Name.is_eq(j, j), K.not.t(Sd.Name.is_eq(j, j), h), Np.name.refl(j))

def other_all(+ks: Names(), +j: Name(), +no: K.No(Th.Names.has(ks, j))) -> K.Yes(Test.all(Test.other{j}, ks)):
  all(ks, Test.other{j}, +k => o => K.not.f(Sd.Name.is_eq(k, j), By.bool.of(Sd.Name.is_eq(k, j), b => K.No(b), e => true_no(K.No(True{}), Th.Names.has(ks, j), no, (%Np.name.eq(k, j, e) : Has(ks, _); o)), _ => {==})))

# a name of the list is one of the term, or one of the rest
def split(+t: Bk.Term, +l: Names(), +j: Name(), +h: Has(Sw.Term.refs(t, l), j)) -> K.Yes(Bool.or(Th.Names.has(l, j), Th.Names.has(Sw.Term.refs(t, Nil{}), j))):
  +t1 = Sw.Term.refs(t, Nil{})
  By.bool.of(Th.Names.has(l, j), b => K.Yes(Bool.or(b, Th.Names.has(t1, j))), _ => {==}, el => By.bool.of(Th.Names.has(t1, j), b => K.Yes(b), _ => {==}, +et =>
    no_self(K.Yes(False{}), j, all_has(Sw.Term.refs(t, l), Test.other{j}, j, both(t, Test.other{j}, l, head(t, Test.other{j}, Nil{}, other_all(t1, j, et)), other_all(l, j, el)), h))))
