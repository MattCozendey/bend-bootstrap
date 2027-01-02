import Base
import ../../Shared/shared.bend as Sd
import ../Term/impl.bend as T
import ../Text/impl.bend as X

# Keys
# ====
#
# The bytes of a term that is written out (H.Term.lower): two terms have the same bytes when they differ only in
# the names of their binders.

def quan(q: T.Quan, r: X.Bytes) -> X.Bytes:
  match q:
    case T.Q0{}:
      Sd.Byte.put(0, r)
    case T.Q1{}:
      Sd.Byte.put(1, r)
    case T.Q2{}:
      Sd.Byte.put(2, r)

def nums(ks: List<&2, U32>, r: X.Bytes) -> X.Bytes:
  match ks:
    case Nil{}:
      Sd.Byte.put(0, r)
    case Con{k, ks}:
      Sd.Byte.put(1, Sd.Byte.put4(k, nums(ks, r)))

# the bytes of t before r
def Term.key(t: T.Term, r: X.Bytes) -> X.Bytes:
  match t:
    case T.Var{i}:
      Sd.Byte.put(1, Sd.Byte.put4(i, r))
    case T.Ref{k}:
      Sd.Byte.put(2, Sd.Byte.put4(k, r))
    case T.Let{bs, _, f}:
      Sd.Byte.put(3, Term.key(bs, Term.key(f, r)))
    case T.Typ{g}:
      Sd.Byte.put(4, Term.key(g, r))
    case T.Qnt{}:
      Sd.Byte.put(5, r)
    case T.Qan{q}:
      Sd.Byte.put(6, quan(q, r))
    case T.Min{a, b}:
      Sd.Byte.put(7, Term.key(a, Term.key(b, r)))
    case T.All{q, i, A, _, B}:
      Sd.Byte.put(8, quan(q, Sd.Byte.put4(i, Term.key(A, Term.key(B, r)))))
    case T.Lam{q, i, _, f}:
      Sd.Byte.put(9, quan(q, Sd.Byte.put4(i, Term.key(f, r))))
    case T.Ap{f, x}:
      Sd.Byte.put(10, Term.key(f, Term.key(x, r)))
    case T.Adt{k, xs, rs}:
      Sd.Byte.put(11, Sd.Byte.put4(k, Term.key(xs, nums(rs, r))))
    case T.Ctr{k, xs}:
      Sd.Byte.put(12, Sd.Byte.put4(k, Term.key(xs, r)))
    case T.Num{v}:
      Sd.Byte.put(13, Sd.Byte.put4(v, r))
    case T.Wrd{k, v}:
      Sd.Byte.put(14, Sd.Byte.put4(k, Sd.Byte.put4(v, r)))
    case T.Str{cs}:
      Sd.Byte.put(15, nums(cs, r))
    case T.Mat{k, h, m}:
      Sd.Byte.put(16, Sd.Byte.put4(k, Term.key(h, Term.key(m, r))))
    case T.Efq{}:
      Sd.Byte.put(17, r)
    case T.Eql{a, b, X}:
      Sd.Byte.put(18, Term.key(a, Term.key(b, Term.key(X, r))))
    case T.Rfl{}:
      Sd.Byte.put(19, r)
    case T.Rwt{e, P, f}:
      Sd.Byte.put(20, Term.key(e, Term.key(P, Term.key(f, r))))
    case T.At{x, _}:
      Term.key(x, r)
    case T.Ann{x, X}:
      Sd.Byte.put(21, Term.key(x, Term.key(X, r)))
    case T.Arg{x, xs}:
      Sd.Byte.put(22, Term.key(x, Term.key(xs, r)))
    case T.End{}:
      Sd.Byte.put(23, r)
    case T.Bind{q, i, v, bs}:
      Sd.Byte.put(24, quan(q, Sd.Byte.put4(i, Term.key(v, Term.key(bs, r)))))
    # no argument at this place
    case T.Nul{}:
      Sd.Byte.put(25, r)
    case _:
      Sd.Byte.put(26, r)
