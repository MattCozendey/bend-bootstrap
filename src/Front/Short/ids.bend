import Base
import ../../Shared/shared.bend as Sd
import ../Term/impl.bend as T
import ../Text/impl.bend as X
import ../Emit/kernel.bend as Kr
import ./impl.bend as Sh

# Short, from the numbers of names
# ================================
#
# The bytes that Short.book (./impl.bend) gives for Kr.Defs.book of the kernel's defs, written from those defs at once: a name
# goes by its number among the names of the front end, so no text is made or hashed but the one of each name in the table.

# ids: the place of each name in the table, by its number among the names; n: how many names there are; ks: their numbers, the
# last one first. out: the bytes after them
type St is Data:
  St{ids: T.Tab<U32>, n: U32, ks: List<&2, U32>, out: Sh.Bytes()}

def St.kind(b: U32, s: St) -> St:
  match s:
    case St{ids, n, ks, out}:
      St{ids, n, ks, Con{Sd.Byte.from_u32(b), out}}

def St.quan(b: U32, q: T.Quan, s: St) -> St:
  St.kind(U32.or(b, Sh.Quan.bits(Kr.Quan.book(q))), s)

def St.num(i: U32, s: St) -> St:
  match s:
    case St{ids, n, ks, out}:
      St{ids, n, ks, Sh.Num.write(i, out)}

def St.name.if(old: Maybe<&2, U32>, +k: U32, s: St) -> St:
  match old s:
    case Some{i} s:
      St.num(i, s)
    case None{} St{ids, +n, ks, out}:
      St{T.Tab.put(U32, ids, k, n), U32.add(n, 1), Con{k, ks}, Sh.Num.write(n, out)}

def St.name(+k: U32, +s: St) -> St:
  match s:
    case St{ids, _, _, _}:
      St.name.if(T.Tab.get(U32, ids, k), k, s)

def St.names(ks: List<&2, U32>, s: St) -> St:
  match ks:
    case Nil{}:
      s
    case Con{k, more}:
      St.name(k, St.names(more, s))

# the place of the variable that has at binders around it, where d are around its use (Kr.Index.book)
def Index.of(at: Maybe<&2, U32>, d: U32) -> U32:
  match at:
    case Some{at}:
      U32.sub(U32.sub(d, 1), at)
    case None{}:
      0

# Short.term of Kr.Ker.book(t, ns, e, d)
def Ids.term(t: Kr.Ker, +e: T.Tab<U32>, +d: U32, s: St) -> St:
  match t:
    case Kr.Ker.use{_, x}:
      Ids.term(x, e, d, s)
    case Kr.Ker.var{l}:
      St.kind(0, St.num(Index.of(T.Tab.get(U32, e, l), d), s))
    case Kr.Ker.ref{k}:
      St.kind(1, St.name(k, s))
    case Kr.Ker.ann{x, X}:
      St.kind(2, Ids.term(x, e, d, Ids.term(X, e, d, s)))
    case Kr.Ker.let{q, l, v, f}:
      St.quan(3, q, Ids.term(v, e, d, Ids.term(f, T.Tab.put(U32, e, l, d), U32.add(d, 1), s)))
    case Kr.Ker.typ{q}:
      St.kind(4, Ids.term(q, e, d, s))
    case Kr.Ker.min{a, b}:
      St.kind(5, Ids.term(a, e, d, Ids.term(b, e, d, s)))
    case Kr.Ker.all{q, l, A, B}:
      St.quan(6, q, Ids.term(A, e, d, Ids.term(B, T.Tab.put(U32, e, l, d), U32.add(d, 1), s)))
    case Kr.Ker.lam{q, l, f}:
      St.quan(7, q, Ids.term(f, T.Tab.put(U32, e, l, d), U32.add(d, 1), s))
    case Kr.Ker.app{q, f, x}:
      St.quan(8, q, Ids.term(f, e, d, Ids.term(x, e, d, s)))
    case Kr.Ker.sig{q, l, A, B}:
      St.quan(9, q, Ids.term(A, e, d, Ids.term(B, T.Tab.put(U32, e, l, d), U32.add(d, 1), s)))
    case Kr.Ker.tup{q, a, b}:
      St.quan(10, q, Ids.term(a, e, d, Ids.term(b, e, d, s)))
    case Kr.Ker.prj{h}:
      St.kind(11, Ids.term(h, e, d, s))
    case Kr.Ker.enu{+ks}:
      St.kind(12, St.num(U32.from_nat(List.length(&2, U32, ks)), St.names(ks, s)))
    case Kr.Ker.lab{k}:
      St.kind(13, St.name(k, s))
    case Kr.Ker.mat{k, h, m}:
      St.kind(14, St.name(k, Ids.term(h, e, d, Ids.term(m, e, d, s))))
    case Kr.Ker.efq{}:
      St.kind(15, s)
    case Kr.Ker.eql{a, b, X}:
      St.kind(16, Ids.term(a, e, d, Ids.term(b, e, d, Ids.term(X, e, d, s))))
    case Kr.Ker.rfl{}:
      St.kind(17, s)
    case Kr.Ker.rwt{a, +l, P, f}:
      St.kind(18, Ids.term(a, e, d, Ids.term(P, T.Tab.put(U32, T.Tab.put(U32, e, l, d), U32.add(l, 1), U32.add(d, 1)), U32.add(d, 2),
        Ids.term(f, e, d, s))))

# Short.defs of the defs ds, the first one first, as Kr.Defs.book gives them
def Ids.defs(ds: List<&2, Kr.Def>, s: St) -> St:
  match ds:
    case Nil{}:
      s
    case Con{Kr.Def{k, A, v, o}, more}:
      Ids.defs(more, St.kind(Sh.Def.kind(o), St.name(k, Ids.term(A, T.Tip{}, 0, Ids.term(v, T.Tip{}, 0, s)))))

def Ids.texts(ks: List<&2, U32>, +ns: X.Names) -> List<&2, Sh.Bytes()>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{k, more}:
      Con{X.Names.text(ns, k), Ids.texts(more, ns)}

def St.bytes(s: St, +ns: X.Names) -> Sh.Bytes():
  match s:
    case St{_, n, ks, out}:
      Sh.Num.write(n, Sh.Names.write(Ids.texts(ks, ns), out))

# Short.book(Kr.Defs.book(ds, ns, Nil{})), where ds has its last def first
def Ids.book(ds: List<&2, Kr.Def>, +ns: X.Names) -> Sh.Bytes():
  St.bytes(Ids.defs(List.reverse(&2, Kr.Def, ds), St{T.Tip{}, 0, Nil{}, Nil{}}), ns)
