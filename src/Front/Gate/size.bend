import Base
import ../../Book/impl.bend as Bk

# Size
# ====
#
# How many bytes Write.book of ../../Solver/Core/write.bend would write for a book, without writing them. The count stops at
# most, so it never wraps. Each def here follows the one of the same name there: it takes the count n of the bytes that come
# after.

# each token has two bytes, and so has each letter of a name
def Size.token(+n: U32, most: U32) -> U32:
  Bool.pick(U32, U32.is_lt(n, most), U32.add(n, 2), n)

def Size.nat(i: Nat, n: U32, +most: U32) -> U32:
  match i:
    case 0n:
      Size.token(n, most)
    case 1n+p:
      Size.nat(p, Size.token(n, most), most)

def Size.name(k: List<&2, Word(8n)>, n: U32, +most: U32) -> U32:
  match k:
    case Nil{}:
      Size.token(n, most)
    case Con{_, more}:
      Size.name(more, Size.token(n, most), most)

def Size.names(ks: List<&2, List<&2, Word(8n)>>, n: U32, +most: U32) -> U32:
  match ks:
    case Nil{}:
      Size.token(n, most)
    case Con{k, more}:
      Size.names(more, Size.name(k, Size.token(n, most), most), most)

def Size.term(t: Bk.Term, n: U32, +most: U32) -> U32:
  match t:
    case Bk.Term.Var{i}:
      Size.nat(i, Size.token(n, most), most)
    case Bk.Term.Ref{k}:
      Size.name(k, Size.token(n, most), most)
    case Bk.Term.Ann{x, T}:
      Size.term(x, Size.term(T, Size.token(n, most), most), most)
    case Bk.Term.Let{_, v, f}:
      Size.token(Size.term(v, Size.term(f, Size.token(n, most), most), most), most)
    case Bk.Term.Typ{q}:
      Size.term(q, Size.token(n, most), most)
    case Bk.Term.Min{a, b}:
      Size.term(a, Size.term(b, Size.token(n, most), most), most)
    case Bk.Term.All{_, A, B}:
      Size.token(Size.term(A, Size.term(B, Size.token(n, most), most), most), most)
    case Bk.Term.Lam{_, f}:
      Size.token(Size.term(f, Size.token(n, most), most), most)
    case Bk.Term.App{_, f, x}:
      Size.token(Size.term(f, Size.term(x, Size.token(n, most), most), most), most)
    case Bk.Term.Sig{_, A, B}:
      Size.token(Size.term(A, Size.term(B, Size.token(n, most), most), most), most)
    case Bk.Term.Tup{_, a, b}:
      Size.token(Size.term(a, Size.term(b, Size.token(n, most), most), most), most)
    case Bk.Term.Prj{h}:
      Size.term(h, Size.token(n, most), most)
    case Bk.Term.Enu{ks}:
      Size.names(ks, Size.token(n, most), most)
    case Bk.Term.Lab{k}:
      Size.name(k, Size.token(n, most), most)
    case Bk.Term.Mat{k, h, m}:
      Size.name(k, Size.term(h, Size.term(m, Size.token(n, most), most), most), most)
    case Bk.Term.Efq{}:
      Size.token(n, most)
    case Bk.Term.Eql{a, b, T}:
      Size.term(a, Size.term(b, Size.term(T, Size.token(n, most), most), most), most)
    case Bk.Term.Rfl{}:
      Size.token(n, most)
    case Bk.Term.Rwt{e, P, f}:
      Size.term(e, Size.term(P, Size.term(f, Size.token(n, most), most), most), most)

def Size.def(d: Bk.Def, n: U32, +most: U32) -> U32:
  match d:
    case Bk.Def{k, T, v, _}:
      Size.name(k, Size.term(T, Size.term(v, Size.token(Size.token(n, most), most), most), most), most)

def Size.defs(ds: List<&2, Bk.Def>, n: U32, +most: U32) -> U32:
  match ds:
    case Nil{}:
      Size.token(n, most)
    case Con{d, more}:
      Size.defs(more, Size.def(d, Size.token(n, most), most), most)

# whether the bytes of the book ds are fewer than most
def Size.is_under(ds: List<&2, Bk.Def>, +most: U32) -> Bool:
  U32.is_lt(Size.defs(ds, 0, most), most)
