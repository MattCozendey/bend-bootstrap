import Base
import ../../Shared/shared.bend as Sd
import ../impl.bend as Bk

# Same
# ====
#
# Whether two terms are the same. A comparison stops at the first difference. proof.bend shows that terms that are the same
# are equal.

def Bool.then(a: Bool, b: Unit -> Bool) -> Bool:
  match a:
    case True{}:
      b(Unit{})
    case False{}:
      False{}

def Quan.same(p: Bk.Quan, q: Bk.Quan) -> Bool:
  match p q:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      True{}
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      True{}
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      True{}
    case _ _:
      False{}

def Names.same(ks: List<&2, List<&2, Word(8n)>>, js: List<&2, List<&2, Word(8n)>>) -> Bool:
  match ks js:
    case Nil{} Nil{}:
      True{}
    case Con{k, r} Con{j, s}:
      Bool.then(Sd.Name.is_eq(k, j), _ => Names.same(r, s))
    case _ _:
      False{}

def Term.same(t: Bk.Term, u: Bk.Term) -> Bool:
  match t u:
    case Bk.Term.Var{i} Bk.Term.Var{j}:
      Nat.is_eq(i, j)
    case Bk.Term.Ref{k} Bk.Term.Ref{j}:
      Sd.Name.is_eq(k, j)
    case Bk.Term.Ann{x, a} Bk.Term.Ann{y, b}:
      Bool.then(Term.same(x, y), _ => Term.same(a, b))
    case Bk.Term.Let{p, v, f} Bk.Term.Let{q, w, g}:
      Bool.then(Quan.same(p, q), _ => Bool.then(Term.same(v, w), _ => Term.same(f, g)))
    case Bk.Term.Typ{x} Bk.Term.Typ{y}:
      Term.same(x, y)
    case Bk.Term.Min{a, b} Bk.Term.Min{c, d}:
      Bool.then(Term.same(a, c), _ => Term.same(b, d))
    case Bk.Term.All{p, a, b} Bk.Term.All{q, c, d}:
      Bool.then(Quan.same(p, q), _ => Bool.then(Term.same(a, c), _ => Term.same(b, d)))
    case Bk.Term.Lam{p, f} Bk.Term.Lam{q, g}:
      Bool.then(Quan.same(p, q), _ => Term.same(f, g))
    case Bk.Term.App{p, f, x} Bk.Term.App{q, g, y}:
      Bool.then(Quan.same(p, q), _ => Bool.then(Term.same(f, g), _ => Term.same(x, y)))
    case Bk.Term.Sig{p, a, b} Bk.Term.Sig{q, c, d}:
      Bool.then(Quan.same(p, q), _ => Bool.then(Term.same(a, c), _ => Term.same(b, d)))
    case Bk.Term.Tup{p, a, b} Bk.Term.Tup{q, c, d}:
      Bool.then(Quan.same(p, q), _ => Bool.then(Term.same(a, c), _ => Term.same(b, d)))
    case Bk.Term.Prj{h} Bk.Term.Prj{i}:
      Term.same(h, i)
    case Bk.Term.Enu{ks} Bk.Term.Enu{js}:
      Names.same(ks, js)
    case Bk.Term.Lab{k} Bk.Term.Lab{j}:
      Sd.Name.is_eq(k, j)
    case Bk.Term.Mat{k, h, m} Bk.Term.Mat{j, i, n}:
      Bool.then(Sd.Name.is_eq(k, j), _ => Bool.then(Term.same(h, i), _ => Term.same(m, n)))
    case Bk.Term.Efq{} Bk.Term.Efq{}:
      True{}
    case Bk.Term.Eql{a, b, t2} Bk.Term.Eql{c, d, u2}:
      Bool.then(Term.same(a, c), _ => Bool.then(Term.same(b, d), _ => Term.same(t2, u2)))
    case Bk.Term.Rfl{} Bk.Term.Rfl{}:
      True{}
    case Bk.Term.Rwt{e, p, f} Bk.Term.Rwt{d, q, g}:
      Bool.then(Term.same(e, d), _ => Bool.then(Term.same(p, q), _ => Term.same(f, g)))
    case _ _:
      False{}

def Bool.same(a: Bool, b: Bool) -> Bool:
  match a b:
    case True{} True{}:
      True{}
    case False{} False{}:
      True{}
    case _ _:
      False{}

# body and type first (without name): a filled hole differs in the body
def Def.same_body(d: Bk.Def, e: Bk.Def) -> Bool:
  match d e:
    case Bk.Def{_, T, v, o} Bk.Def{_, U, w, p}:
      Bool.then(Bool.same(o, p), _ => Bool.then(Term.same(v, w), _ => Term.same(T, U)))

def Def.same(d: Bk.Def, e: Bk.Def) -> Bool:
  match d e:
    case Bk.Def{k, T, v, o} Bk.Def{j, U, w, p}:
      Bool.then(Bool.same(o, p), _ => Bool.then(Term.same(v, w), _ => Bool.then(Term.same(T, U), _ => Sd.Name.is_eq(k, j))))

