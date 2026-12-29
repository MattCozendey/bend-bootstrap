import Base
import ../../Book/impl.bend as Bk
import ../../Shared/shared.bend as Sd
import ../Term/impl.bend as T
import ../Text/impl.bend as X

# Keys
# ====
#
# The bytes of a term that is written out (H.Term.lower): two terms have the same bytes when they differ only in
# the names of their binders.

def tag(c: U32, r: X.Bytes) -> X.Bytes:
  Con{Sd.Byte.from_u32(c), r}

def num(+n: U32, r: X.Bytes) -> X.Bytes:
  tag(n, tag(U32.shrn(n, 8n), tag(U32.shrn(n, 16n), tag(U32.shrn(n, 24n), r))))

def quan(q: Bk.Quan, r: X.Bytes) -> X.Bytes:
  match q:
    case Bk.Quan.Q0{}:
      tag(0, r)
    case Bk.Quan.Q1{}:
      tag(1, r)
    case Bk.Quan.Q2{}:
      tag(2, r)

def nums(ks: List<&2, U32>, r: X.Bytes) -> X.Bytes:
  match ks:
    case Nil{}:
      tag(0, r)
    case Con{k, ks}:
      tag(1, num(k, nums(ks, r)))

# the bytes of t before r
def Term.key(t: T.Term, r: X.Bytes) -> X.Bytes:
  match t:
    case T.Var{i}:
      tag(1, num(i, r))
    case T.Ref{k}:
      tag(2, num(k, r))
    case T.Let{bs, _, f}:
      tag(3, Term.key(bs, Term.key(f, r)))
    case T.Typ{g}:
      tag(4, Term.key(g, r))
    case T.Qnt{}:
      tag(5, r)
    case T.Qan{q}:
      tag(6, quan(q, r))
    case T.Min{a, b}:
      tag(7, Term.key(a, Term.key(b, r)))
    case T.All{q, i, A, _, B}:
      tag(8, quan(q, num(i, Term.key(A, Term.key(B, r)))))
    case T.Lam{q, i, _, f}:
      tag(9, quan(q, num(i, Term.key(f, r))))
    case T.Ap{f, x}:
      tag(10, Term.key(f, Term.key(x, r)))
    case T.Adt{k, xs, rs}:
      tag(11, num(k, Term.key(xs, nums(rs, r))))
    case T.Ctr{k, xs}:
      tag(12, num(k, Term.key(xs, r)))
    case T.Num{v}:
      tag(13, num(v, r))
    case T.Wrd{k, v}:
      tag(14, num(k, num(v, r)))
    case T.Str{cs}:
      tag(15, nums(cs, r))
    case T.Mat{k, h, m}:
      tag(16, num(k, Term.key(h, Term.key(m, r))))
    case T.Efq{}:
      tag(17, r)
    case T.Eql{a, b, X}:
      tag(18, Term.key(a, Term.key(b, Term.key(X, r))))
    case T.Rfl{}:
      tag(19, r)
    case T.Rwt{e, P, f}:
      tag(20, Term.key(e, Term.key(P, Term.key(f, r))))
    case T.At{x, _}:
      Term.key(x, r)
    case T.Ann{x, X}:
      tag(21, Term.key(x, Term.key(X, r)))
    case T.Arg{x, xs}:
      tag(22, Term.key(x, Term.key(xs, r)))
    case T.End{}:
      tag(23, r)
    case T.Bind{q, i, v, bs}:
      tag(24, quan(q, num(i, Term.key(v, Term.key(bs, r)))))
    # no argument at this place
    case T.Nul{}:
      tag(25, r)
    case _:
      tag(26, r)
