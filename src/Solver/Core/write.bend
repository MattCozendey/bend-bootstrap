import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk

# Write
# =====
#
# The bytes of a book, which Bk.Book.read of ../../Book/impl.bend reads back. Each def puts its bytes before
# the bytes rest.

def Write.token(tag: U32, rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Con{Sd.Byte.from_u32(tag), Con{Sd.Byte.from_u32(0), rest}}

def Write.quan(q: Bk.Quan, rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match q:
    case Bk.Quan.Q0{}:
      Write.token(0, rest)
    case Bk.Quan.Q1{}:
      Write.token(1, rest)
    case Bk.Quan.Q2{}:
      Write.token(2, rest)

def Write.nat(n: Nat, rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      Write.token(3, rest)
    case 1n+p:
      Write.nat(p, Write.token(4, rest))

def Write.name(k: List<&2, Word(8n)>, rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match k:
    case Nil{}:
      Write.token(5, rest)
    case Con{b, more}:
      Write.name(more, Con{Sd.Byte.from_u32(6), Con{b, rest}})

def Write.names(ks: List<&2, List<&2, Word(8n)>>, rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match ks:
    case Nil{}:
      Write.token(7, rest)
    case Con{k, more}:
      Write.names(more, Write.name(k, Write.token(8, rest)))

def Write.flag(b: Bool, rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match b:
    case False{}:
      Write.token(9, rest)
    case True{}:
      Write.token(10, rest)

def Write.term(t: Bk.Term, rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match t:
    case Bk.Term.Var{i}:
      Write.nat(i, Write.token(14, rest))
    case Bk.Term.Ref{k}:
      Write.name(k, Write.token(15, rest))
    case Bk.Term.Ann{x, T}:
      Write.term(x, Write.term(T, Write.token(16, rest)))
    case Bk.Term.Let{q, v, f}:
      Write.quan(q, Write.term(v, Write.term(f, Write.token(17, rest))))
    case Bk.Term.Typ{q}:
      Write.term(q, Write.token(18, rest))
    case Bk.Term.Min{a, b}:
      Write.term(a, Write.term(b, Write.token(19, rest)))
    case Bk.Term.All{q, A, B}:
      Write.quan(q, Write.term(A, Write.term(B, Write.token(20, rest))))
    case Bk.Term.Lam{q, f}:
      Write.quan(q, Write.term(f, Write.token(21, rest)))
    case Bk.Term.App{q, f, x}:
      Write.quan(q, Write.term(f, Write.term(x, Write.token(22, rest))))
    case Bk.Term.Sig{q, A, B}:
      Write.quan(q, Write.term(A, Write.term(B, Write.token(23, rest))))
    case Bk.Term.Tup{q, a, b}:
      Write.quan(q, Write.term(a, Write.term(b, Write.token(24, rest))))
    case Bk.Term.Prj{h}:
      Write.term(h, Write.token(25, rest))
    case Bk.Term.Enu{ks}:
      Write.names(ks, Write.token(26, rest))
    case Bk.Term.Lab{k}:
      Write.name(k, Write.token(27, rest))
    case Bk.Term.Mat{k, h, m}:
      Write.name(k, Write.term(h, Write.term(m, Write.token(28, rest))))
    case Bk.Term.Efq{}:
      Write.token(29, rest)
    case Bk.Term.Eql{a, b, T}:
      Write.term(a, Write.term(b, Write.term(T, Write.token(30, rest))))
    case Bk.Term.Rfl{}:
      Write.token(31, rest)
    case Bk.Term.Rwt{e, P, f}:
      Write.term(e, Write.term(P, Write.term(f, Write.token(32, rest))))

def Write.def(d: Bk.Def, rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match d:
    case Bk.Def{k, T, v, o}:
      Write.name(k, Write.term(T, Write.term(v, Write.flag(o, Write.token(13, rest)))))

def Write.defs(ds: List<&2, Bk.Def>, rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match ds:
    case Nil{}:
      Write.token(11, rest)
    case Con{d, more}:
      Write.defs(more, Write.def(d, Write.token(12, rest)))

def Write.book(ds: List<&2, Bk.Def>) -> List<&2, Word(8n)>:
  Write.defs(ds, Nil{})
