import Base
import ../../Book/impl.bend as Bk
import ../../Compiler/Names/impl.bend as Nm

# Server: one list for each name
# ==============================
#
# Book.read makes a new list of bytes for each name of the book, at each place: a book of a few
# thousand names holds hundreds of thousands of copies of them ("()" and "Succ" most). The server
# keeps the book it is given with one list for each name, the first that it reads: the same value.

# each name so far, under itself
def Names() -> Data:
  Nm.Trie<List<&2, Word(8n)>>

def Name.add.if(m: Maybe<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, s: Names) -> Names:
  match m:
    case Some{_}:
      s
    case None{}:
      Nm.Trie.set(List<&2, Word(8n)>, k, Some{k}, s)

def Name.add(+k: List<&2, Word(8n)>, +s: Names) -> Names:
  Name.add.if(Nm.Trie.get(List<&2, Word(8n)>, k, s), k, s)

def Names.add(ks: List<&2, List<&2, Word(8n)>>, s: Names) -> Names:
  match ks:
    case Nil{}:
      s
    case Con{k, rest}:
      Names.add(rest, Name.add(k, s))

def Term.add(t: Bk.Term, s: Names) -> Names:
  match t:
    case Bk.Term.Var{i}:
      s
    case Bk.Term.Ref{k}:
      Name.add(k, s)
    case Bk.Term.Ann{x, T}:
      Term.add(x, Term.add(T, s))
    case Bk.Term.Let{q, v, f}:
      Term.add(v, Term.add(f, s))
    case Bk.Term.Typ{q}:
      Term.add(q, s)
    case Bk.Term.Min{a, b}:
      Term.add(a, Term.add(b, s))
    case Bk.Term.All{q, A, B}:
      Term.add(A, Term.add(B, s))
    case Bk.Term.Lam{q, f}:
      Term.add(f, s)
    case Bk.Term.App{q, f, x}:
      Term.add(f, Term.add(x, s))
    case Bk.Term.Sig{q, A, B}:
      Term.add(A, Term.add(B, s))
    case Bk.Term.Tup{q, a, b}:
      Term.add(a, Term.add(b, s))
    case Bk.Term.Prj{h}:
      Term.add(h, s)
    case Bk.Term.Enu{ks}:
      Names.add(ks, s)
    case Bk.Term.Lab{k}:
      Name.add(k, s)
    case Bk.Term.Mat{k, h, m}:
      Term.add(h, Term.add(m, Name.add(k, s)))
    case Bk.Term.Efq{}:
      s
    case Bk.Term.Eql{a, b, T}:
      Term.add(a, Term.add(b, Term.add(T, s)))
    case Bk.Term.Rfl{}:
      s
    case Bk.Term.Rwt{e, P, f}:
      Term.add(e, Term.add(P, Term.add(f, s)))

def Defs.add(ds: List<&2, Bk.Def>, s: Names) -> Names:
  match ds:
    case Nil{}:
      s
    case Con{Bk.Def{k, T, v, _}, rest}:
      Defs.add(rest, Term.add(v, Term.add(T, Name.add(k, s))))

# the list of the name k in s
def Name.of(+k: List<&2, Word(8n)>, +s: Names) -> List<&2, Word(8n)>:
  Maybe.default(&2, List<&2, Word(8n)>, Nm.Trie.get(List<&2, Word(8n)>, k, s), k)

def Names.of(ks: List<&2, List<&2, Word(8n)>>, +s: Names) -> List<&2, List<&2, Word(8n)>>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{k, rest}:
      Con{Name.of(k, s), Names.of(rest, s)}

def Term.share(t: Bk.Term, +s: Names) -> Bk.Term:
  match t:
    case Bk.Term.Var{i}:
      Bk.Term.Var{i}
    case Bk.Term.Ref{k}:
      Bk.Term.Ref{Name.of(k, s)}
    case Bk.Term.Ann{x, T}:
      Bk.Term.Ann{Term.share(x, s), Term.share(T, s)}
    case Bk.Term.Let{q, v, f}:
      Bk.Term.Let{q, Term.share(v, s), Term.share(f, s)}
    case Bk.Term.Typ{q}:
      Bk.Term.Typ{Term.share(q, s)}
    case Bk.Term.Min{a, b}:
      Bk.Term.Min{Term.share(a, s), Term.share(b, s)}
    case Bk.Term.All{q, A, B}:
      Bk.Term.All{q, Term.share(A, s), Term.share(B, s)}
    case Bk.Term.Lam{q, f}:
      Bk.Term.Lam{q, Term.share(f, s)}
    case Bk.Term.App{q, f, x}:
      Bk.Term.App{q, Term.share(f, s), Term.share(x, s)}
    case Bk.Term.Sig{q, A, B}:
      Bk.Term.Sig{q, Term.share(A, s), Term.share(B, s)}
    case Bk.Term.Tup{q, a, b}:
      Bk.Term.Tup{q, Term.share(a, s), Term.share(b, s)}
    case Bk.Term.Prj{h}:
      Bk.Term.Prj{Term.share(h, s)}
    case Bk.Term.Enu{ks}:
      Bk.Term.Enu{Names.of(ks, s)}
    case Bk.Term.Lab{k}:
      Bk.Term.Lab{Name.of(k, s)}
    case Bk.Term.Mat{k, h, m}:
      Bk.Term.Mat{Name.of(k, s), Term.share(h, s), Term.share(m, s)}
    case Bk.Term.Efq{}:
      Bk.Term.Efq{}
    case Bk.Term.Eql{a, b, T}:
      Bk.Term.Eql{Term.share(a, s), Term.share(b, s), Term.share(T, s)}
    case Bk.Term.Rfl{}:
      Bk.Term.Rfl{}
    case Bk.Term.Rwt{e, P, f}:
      Bk.Term.Rwt{Term.share(e, s), Term.share(P, s), Term.share(f, s)}

def Defs.share(ds: List<&2, Bk.Def>, +s: Names) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{k, T, v, o}, rest}:
      Con{Bk.Def{Name.of(k, s), Term.share(T, s), Term.share(v, s), o}, Defs.share(rest, s)}

# the book ds with one list for each name
def Book.share(+ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  Defs.share(ds, Defs.add(ds, Nm.Trie.empty{}))

def Read.share(r: Maybe<List<&2, Bk.Def>>) -> Maybe<List<&2, Bk.Def>>:
  match r:
    case Some{+ds}:
      Some{Book.share(ds)}
    case None{}:
      None{}
