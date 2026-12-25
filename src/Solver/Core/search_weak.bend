import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Theory/impl.bend as Th
import ./solver_laws.bend as Sl
import ./rest.bend as Y
import ./write.bend as Wr

# Laws that allow a program that does nothing
# ===========================================
#
# When all arms of a program end in one constant or in one of its arguments, and the core accepts laws of it with that body, then
# these laws do not tell the program from one that does nothing. Mostly they say too little, and sometimes the program
# is like that. The search can not know which, so this is told beside the answer: a found stays a found.

# argument: each arm gives back the same argument. constant: each arm gives the same constant
type Shape is Data:
  Shape.work{}
  Shape.constant{}
  Shape.argument{}

# the program k, and the laws that have a proof with such a body
type Weak is Data:
  Weak{k: List<&2, Word(8n)>, shape: Shape, laws: List<&2, List<&2, Word(8n)>>}

# what the arms of a body end in
type Leaf is Data:
  # it has no arm
  Leaf.none{}
  # different things, or one that is made of the arguments
  Leaf.work{}
  # a call of the program itself
  Leaf.self{}
  Leaf.argument{i: Nat}
  Leaf.constant{t: Bk.Term}

def Leaf.same(same: Bool, a: Leaf) -> Leaf:
  match same:
    case True{}:
      a
    case False{}:
      Leaf.work{}

def Leaf.both(a: Leaf, b: Leaf) -> Leaf:
  match a b:
    case Leaf.none{} b:
      b
    case a Leaf.none{}:
      a
    case Leaf.self{} Leaf.self{}:
      Leaf.self{}
    case Leaf.self{} Leaf.constant{t}:
      Leaf.constant{t}
    case Leaf.constant{t} Leaf.self{}:
      Leaf.constant{t}
    case Leaf.argument{+i} Leaf.argument{+j}:
      Leaf.same(Nat.is_eq(i, j), Leaf.argument{i})
    case Leaf.constant{+t} Leaf.constant{+u}:
      Leaf.same(Sd.Name.is_eq(Wr.Write.term(t, Nil{}), Wr.Write.term(u, Nil{})), Leaf.constant{t})
    case _ _:
      Leaf.work{}

# a variable under d binders of the body itself
def Leaf.var(i: Nat, d: Nat) -> Leaf:
  match i d:
    case i 0n:
      Leaf.argument{i}
    case 0n 1n+_:
      Leaf.work{}
    case 1n+i 1n+d:
      Leaf.var(i, d)

# whether t has a variable, a bound one too
def Term.uses(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Var{_}:
      True{}
    case Bk.Term.Ann{x, _}:
      Term.uses(x)
    case Bk.Term.Let{_, v, f}:
      Bool.or(Term.uses(v), Term.uses(f))
    case Bk.Term.Typ{q}:
      Term.uses(q)
    case Bk.Term.Min{a, b}:
      Bool.or(Term.uses(a), Term.uses(b))
    case Bk.Term.All{_, A, B}:
      Bool.or(Term.uses(A), Term.uses(B))
    case Bk.Term.Lam{_, f}:
      Term.uses(f)
    case Bk.Term.App{_, f, x}:
      Bool.or(Term.uses(f), Term.uses(x))
    case Bk.Term.Sig{_, A, B}:
      Bool.or(Term.uses(A), Term.uses(B))
    case Bk.Term.Tup{_, a, b}:
      Bool.or(Term.uses(a), Term.uses(b))
    case Bk.Term.Prj{h}:
      Term.uses(h)
    case Bk.Term.Mat{_, h, m}:
      Bool.or(Term.uses(h), Term.uses(m))
    case Bk.Term.Eql{a, b, T}:
      Bool.or(Term.uses(a), Bool.or(Term.uses(b), Term.uses(T)))
    case Bk.Term.Rwt{e, P, f}:
      Bool.or(Term.uses(e), Bool.or(Term.uses(P), Term.uses(f)))
    case _:
      False{}

# a term with no match on top. uses: it has a variable
def Leaf.end(uses: Bool, t: Bk.Term) -> Leaf:
  match uses:
    case True{}:
      Leaf.work{}
    case False{}:
      Leaf.constant{t}

def Head.is_self(t: Bk.Term, k: List<&2, Word(8n)>) -> Bool:
  match t:
    case Bk.Term.App{_, f, _}:
      Head.is_self(f, k)
    case Bk.Term.Ref{j}:
      Sd.Name.is_eq(j, k)
    case _:
      False{}

def Head.is_match(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.App{_, f, _}:
      Head.is_match(f)
    case Bk.Term.Prj{_}:
      True{}
    case Bk.Term.Mat{_, _, _}:
      True{}
    case _:
      False{}

# a call. own: of the program, arms: the head is a match, whose arms end in f, end: what it is else
def Leaf.call(own: Bool, arms: Bool, f: Leaf, end: Leaf) -> Leaf:
  match own arms:
    case True{} _:
      Leaf.self{}
    case False{} True{}:
      f
    case False{} False{}:
      end

# what t ends in, under d binders from the arguments of the program k on
def Leaf.of(t: Bk.Term, +d: Nat, +k: List<&2, Word(8n)>) -> Leaf:
  match t:
    case Bk.Term.Ann{x, _}:
      Leaf.of(x, d, k)
    case Bk.Term.Efq{}:
      Leaf.none{}
    case Bk.Term.Mat{_, h, m}:
      Leaf.both(Leaf.of(h, d, k), Leaf.of(m, d, k))
    case Bk.Term.Prj{h}:
      Leaf.of(h, d, k)
    case Bk.Term.Lam{_, f}:
      Leaf.of(f, 1n+d, k)
    case Bk.Term.Var{i}:
      Leaf.var(i, d)
    case Bk.Term.App{u, +f, +x}:
      Leaf.call(Head.is_self(f, k), Head.is_match(f), Leaf.of(f, d, k), Leaf.end(Bool.or(Term.uses(f), Term.uses(x)), Bk.Term.App{u, f, x}))
    case +t:
      Leaf.end(Term.uses(t), t)

def Leaf.shape(x: Leaf) -> Shape:
  match x:
    case Leaf.argument{_}:
      Shape.argument{}
    case Leaf.constant{_}:
      Shape.constant{}
    case _:
      Shape.work{}

# The body t of the type T, of the program k. under: it has an argument. A program with none is a constant, and that says
# nothing. When T has more arguments than t takes, t is a function, and may use them
def Term.shape(t: Bk.Term, T: Bk.Term, under: Bool, k: List<&2, Word(8n)>) -> Shape:
  match t T under:
    case Bk.Term.Ann{x, _} T under:
      Term.shape(x, T, under, k)
    case Bk.Term.Lam{_, f} Bk.Term.All{_, _, B} _:
      Term.shape(f, B, True{}, k)
    case _ Bk.Term.All{_, _, _} _:
      Shape.work{}
    case t _ True{}:
      Leaf.shape(Leaf.of(t, 0n, k))
    case _ _ False{}:
      Shape.work{}

def Type.pick(is_it: Bool, T: Bk.Term, rest: Bk.Term) -> Bk.Term:
  match is_it:
    case True{}:
      T
    case False{}:
      rest

# the type of the def k
def Defs.type(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Bk.Term:
  match ds:
    case Nil{}:
      Bk.Term.Efq{}
    case Con{Bk.Def{j, T, _, _}, rest}:
      Type.pick(Sd.Name.is_eq(j, k), T, Defs.type(rest, k))

def Laws.put(names: Bool, k: List<&2, Word(8n)>, rest: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match names:
    case True{}:
      Con{k, rest}
    case False{}:
      rest

# the defs of ds with a name in ks whose type names k
def Laws.of(ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>) -> List<&2, List<&2, Word(8n)>>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{+j, T, _, _}, rest}:
      Laws.put(Bool.and(Th.Names.has(ks, j), Bool.and(Bool.not(Sd.Name.is_eq(j, k)), Th.Names.has(Y.Term.refs(T), k))), j, Laws.of(rest, ks, k))

def Weak.put(laws: List<&2, List<&2, Word(8n)>>, shape: Shape, k: List<&2, Word(8n)>, rest: List<&2, Weak>) -> List<&2, Weak>:
  match laws shape:
    case Con{l, ls} Shape.constant{}:
      Con{Weak{k, Shape.constant{}, Con{l, ls}}, rest}
    case Con{l, ls} Shape.argument{}:
      Con{Weak{k, Shape.argument{}, Con{l, ls}}, rest}
    case _ _:
      rest

# cs: the bodies that the core accepted, of a found or of a partial result. ks: their names. ds: the defs of the book
def Weak.of(cs: List<&2, Sl.Choice>, +ks: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>) -> List<&2, Weak>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{Sl.Choice{+k, v}, rest}:
      Weak.put(Laws.of(ds, ks, k), Term.shape(v, Defs.type(ds, k), False{}, k), k, Weak.of(rest, ks, ds))
