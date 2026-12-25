import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Theory/impl.bend as Th
import ./solver_laws.bend as Sl
import ./rest.bend as Y

# Laws that allow a program that does nothing
# ===========================================
#
# When the body of a program is a constant or one of its arguments, and the core accepts laws of it with that body, then
# these laws do not tell the program from one that does nothing. Mostly they say too little, and sometimes the program
# is like that. The search can not know which, so this is told beside the answer: a found stays a found.

# argument: the body gives back one of its arguments. constant: it uses none of them
type Shape is Data:
  Shape.work{}
  Shape.constant{}
  Shape.argument{}

# the program k, and the laws that have a proof with such a body
type Weak is Data:
  Weak{k: List<&2, Word(8n)>, shape: Shape, laws: List<&2, List<&2, Word(8n)>>}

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

def Shape.constant.if(uses: Bool) -> Shape:
  match uses:
    case True{}:
      Shape.work{}
    case False{}:
      Shape.constant{}

# The body t of the type T. under: it has an argument. A program with none is a constant, and that says nothing. When T has
# more arguments than t takes, t is a function, and may use them
def Term.shape(t: Bk.Term, T: Bk.Term, under: Bool) -> Shape:
  match t T under:
    case Bk.Term.Ann{x, _} T under:
      Term.shape(x, T, under)
    case Bk.Term.Lam{_, f} Bk.Term.All{_, _, B} _:
      Term.shape(f, B, True{})
    case _ Bk.Term.All{_, _, _} _:
      Shape.work{}
    case Bk.Term.Var{_} _ True{}:
      Shape.argument{}
    case t _ True{}:
      Shape.constant.if(Term.uses(t))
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
      Weak.put(Laws.of(ds, ks, k), Term.shape(v, Defs.type(ds, k), False{}), k, Weak.of(rest, ks, ds))
