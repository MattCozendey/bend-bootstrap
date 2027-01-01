import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Compiler/Names/impl.bend as Nm

# Short
# =====
#
# The bytes of a book with each name once. The bytes of Write.book (../../Solver/Core/write.bend) have the name of a def
# again at each use, and are 5 to 7 times as many. ../short.ts makes those of these.
#
# First how many names there are, and each name: its size and its bytes. Then the defs, the last one first. A def and a term
# begin with a byte that says the kind, plus 32 for the quantity Q1 and 64 for Q2. Then come its numbers, and its parts. A name
# is its place among the names. A number has 7 bits in a byte, the lowest first, and 128 more in each byte but the last.
#
# Each def puts its bytes before those that are there. So the last name that is met gets the highest number.

def Bytes() -> Data:
  List<&2, Word(8n)>

# ids: the numbers of the n names so far. ks: these names, the last one first. out: the bytes after them
type St is Data:
  St{ids: Nm.Trie<U32>, n: U32, ks: List<&2, Bytes()>, out: Bytes()}

def Num.put(f: Nat, small: Bool, +n: U32, out: Bytes()) -> Bytes():
  match f small:
    case 0n _:
      out
    case 1n+_ True{}:
      Con{Sd.Byte.from_u32(n), out}
    case 1n+p False{}:
      +m = U32.shrn(n, 7n)
      Con{Sd.Byte.from_u32(U32.or(128, U32.and(n, 127))), Num.put(p, U32.is_lt(m, 128), m, out)}

# a U32 has at most 5 times 7 bits
def Num.write(+n: U32, out: Bytes()) -> Bytes():
  Num.put(5n, U32.is_lt(n, 128), n, out)

def St.kind(b: U32, s: St) -> St:
  match s:
    case St{ids, n, ks, out}:
      St{ids, n, ks, Con{Sd.Byte.from_u32(b), out}}

def Quan.bits(q: Bk.Quan) -> U32:
  match q:
    case Bk.Quan.Q0{}:
      0
    case Bk.Quan.Q1{}:
      32
    case Bk.Quan.Q2{}:
      64

def St.quan(b: U32, q: Bk.Quan, s: St) -> St:
  St.kind(U32.or(b, Quan.bits(q)), s)

def St.num(i: U32, s: St) -> St:
  match s:
    case St{ids, n, ks, out}:
      St{ids, n, ks, Num.write(i, out)}

def St.name.if(old: Maybe<&2, U32>, +k: Bytes(), s: St) -> St:
  match old s:
    case Some{i} s:
      St.num(i, s)
    case None{} St{ids, +n, ks, out}:
      St{Nm.Trie.set(U32, k, Some{n}, ids), U32.add(n, 1), Con{k, ks}, Num.write(n, out)}

def St.name(+k: Bytes(), +s: St) -> St:
  match s:
    case St{ids, _, _, _}:
      St.name.if(Nm.Trie.get(U32, k, ids), k, s)

def St.names(ks: List<&2, Bytes()>, s: St) -> St:
  match ks:
    case Nil{}:
      s
    case Con{k, more}:
      St.name(k, St.names(more, s))

def Short.term(t: Bk.Term, s: St) -> St:
  match t:
    case Bk.Term.Var{i}:
      St.kind(0, St.num(U32.from_nat(i), s))
    case Bk.Term.Ref{k}:
      St.kind(1, St.name(k, s))
    case Bk.Term.Ann{x, T}:
      St.kind(2, Short.term(x, Short.term(T, s)))
    case Bk.Term.Let{q, v, f}:
      St.quan(3, q, Short.term(v, Short.term(f, s)))
    case Bk.Term.Typ{q}:
      St.kind(4, Short.term(q, s))
    case Bk.Term.Min{a, b}:
      St.kind(5, Short.term(a, Short.term(b, s)))
    case Bk.Term.All{q, A, B}:
      St.quan(6, q, Short.term(A, Short.term(B, s)))
    case Bk.Term.Lam{q, f}:
      St.quan(7, q, Short.term(f, s))
    case Bk.Term.App{q, f, x}:
      St.quan(8, q, Short.term(f, Short.term(x, s)))
    case Bk.Term.Sig{q, A, B}:
      St.quan(9, q, Short.term(A, Short.term(B, s)))
    case Bk.Term.Tup{q, a, b}:
      St.quan(10, q, Short.term(a, Short.term(b, s)))
    case Bk.Term.Prj{h}:
      St.kind(11, Short.term(h, s))
    # how many names there are, and the names
    case Bk.Term.Enu{+ks}:
      St.kind(12, St.num(U32.from_nat(List.length(&2, Bytes(), ks)), St.names(ks, s)))
    case Bk.Term.Lab{k}:
      St.kind(13, St.name(k, s))
    case Bk.Term.Mat{k, h, m}:
      St.kind(14, St.name(k, Short.term(h, Short.term(m, s))))
    case Bk.Term.Efq{}:
      St.kind(15, s)
    case Bk.Term.Eql{a, b, T}:
      St.kind(16, Short.term(a, Short.term(b, Short.term(T, s))))
    case Bk.Term.Rfl{}:
      St.kind(17, s)
    case Bk.Term.Rwt{e, P, f}:
      St.kind(18, Short.term(e, Short.term(P, Short.term(f, s))))

def Def.kind(is_opaque: Bool) -> U32:
  match is_opaque:
    case False{}:
      19
    case True{}:
      20

def Short.defs(ds: List<&2, Bk.Def>, s: St) -> St:
  match ds:
    case Nil{}:
      s
    case Con{Bk.Def{k, T, v, o}, more}:
      Short.defs(more, St.kind(Def.kind(o), St.name(k, Short.term(T, Short.term(v, s)))))

def Names.write(ks: List<&2, Bytes()>, out: Bytes()) -> Bytes():
  match ks:
    case Nil{}:
      out
    case Con{+k, more}:
      Names.write(more, Num.write(U32.from_nat(List.length(&2, Word(8n), k)), List.append(&2, Word(8n), k, out)))

def St.bytes(s: St) -> Bytes():
  match s:
    case St{_, n, ks, out}:
      Num.write(n, Names.write(ks, out))

def Short.book(ds: List<&2, Bk.Def>) -> Bytes():
  St.bytes(Short.defs(ds, St{Nm.Trie.empty{}, 0, Nil{}, Nil{}}))
