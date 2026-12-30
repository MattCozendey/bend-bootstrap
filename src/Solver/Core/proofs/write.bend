import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../write.bend as W

# The reader gives back the book that was written
# ===============================================

# the bytes xs from the stack st come to the bytes ys and the stack su
def Reads(xs: List<&2, Word(8n)>, st: List<&2, Bk.Item>, ys: List<&2, Word(8n)>, su: List<&2, Bk.Item>) -> Data:
  {Bk.Book.read.go(xs, Some{st}) == Bk.Book.read.go(ys, Some{su}) : Maybe<List<&2, Bk.Def>>}

def trans(-a: List<&2, Word(8n)>, -b: List<&2, Word(8n)>, -c: List<&2, Word(8n)>, -s: List<&2, Bk.Item>, -t: List<&2, Bk.Item>, -u: List<&2, Bk.Item>, p: Reads(a, s, b, t), q: Reads(b, t, c, u)) -> Reads(a, s, c, u):
  Equal.trans(Maybe<List<&2, Bk.Def>>, Bk.Book.read.go(a, Some{s}), Bk.Book.read.go(b, Some{t}), Bk.Book.read.go(c, Some{u}), p, q)

def quan(q: Bk.Quan, -rest: List<&2, Word(8n)>, -st: List<&2, Bk.Item>) -> Reads(W.Write.quan(q, rest), st, rest, Con{Bk.Item.quan{q}, st}):
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def nat(n: Nat, -rest: List<&2, Word(8n)>, -st: List<&2, Bk.Item>) -> Reads(W.Write.nat(n, rest), st, rest, Con{Bk.Item.nat{n}, st}):
  match n:
    case 0n:
      {==}
    case 1n+p:
      nat(p, W.Write.token(4, rest), st)

def name(k: List<&2, Word(8n)>, -rest: List<&2, Word(8n)>, -st: List<&2, Bk.Item>) -> Reads(W.Write.name(k, rest), st, rest, Con{Bk.Item.name{k}, st}):
  match k:
    case Nil{}:
      {==}
    case Con{b, more}:
      name(more, Con{Sd.Byte.from_u32(6), Con{b, rest}}, st)

def names(ks: List<&2, List<&2, Word(8n)>>, -rest: List<&2, Word(8n)>, -st: List<&2, Bk.Item>) -> Reads(W.Write.names(ks, rest), st, rest, Con{Bk.Item.names{ks}, st}):
  match ks:
    case Nil{}:
      {==}
    case Con{k, more}:
      trans(W.Write.names(more, W.Write.name(k, W.Write.token(8, rest))), W.Write.name(k, W.Write.token(8, rest)), rest, st, Con{Bk.Item.names{more}, st}, Con{Bk.Item.names{Con{k, more}}, st},
        names(more, W.Write.name(k, W.Write.token(8, rest)), st), name(k, W.Write.token(8, rest), Con{Bk.Item.names{more}, st}))

def flag(o: Bool, -rest: List<&2, Word(8n)>, -st: List<&2, Bk.Item>) -> Reads(W.Write.flag(o, rest), st, rest, Con{Bk.Item.bool{o}, st}):
  match o:
    case False{}:
      {==}
    case True{}:
      {==}

def term(t: Bk.Term, -rest: List<&2, Word(8n)>, -st: List<&2, Bk.Item>) -> Reads(W.Write.term(t, rest), st, rest, Con{Bk.Item.term{t}, st}):
  match t:
    case Bk.Term.Var{+i}:
      nat(i, W.Write.token(14, rest), st)
    case Bk.Term.Ref{+k}:
      name(k, W.Write.token(15, rest), st)
    case Bk.Term.Ann{+x, +T}:
      trans(W.Write.term(x, W.Write.term(T, W.Write.token(16, rest))), W.Write.term(T, W.Write.token(16, rest)), rest, st, Con{Bk.Item.term{x}, st}, Con{Bk.Item.term{Bk.Term.Ann{x, T}}, st}, term(x, W.Write.term(T, W.Write.token(16, rest)), st), term(T, W.Write.token(16, rest), Con{Bk.Item.term{x}, st}))
    case Bk.Term.Let{+q, +v, +f}:
      trans(W.Write.quan(q, W.Write.term(v, W.Write.term(f, W.Write.token(17, rest)))), W.Write.term(v, W.Write.term(f, W.Write.token(17, rest))), rest, st, Con{Bk.Item.quan{q}, st}, Con{Bk.Item.term{Bk.Term.Let{q, v, f}}, st}, quan(q, W.Write.term(v, W.Write.term(f, W.Write.token(17, rest))), st), trans(W.Write.term(v, W.Write.term(f, W.Write.token(17, rest))), W.Write.term(f, W.Write.token(17, rest)), rest, Con{Bk.Item.quan{q}, st}, Con{Bk.Item.term{v}, Con{Bk.Item.quan{q}, st}}, Con{Bk.Item.term{Bk.Term.Let{q, v, f}}, st}, term(v, W.Write.term(f, W.Write.token(17, rest)), Con{Bk.Item.quan{q}, st}), term(f, W.Write.token(17, rest), Con{Bk.Item.term{v}, Con{Bk.Item.quan{q}, st}})))
    case Bk.Term.Typ{+q}:
      term(q, W.Write.token(18, rest), st)
    case Bk.Term.Min{+a, +b}:
      trans(W.Write.term(a, W.Write.term(b, W.Write.token(19, rest))), W.Write.term(b, W.Write.token(19, rest)), rest, st, Con{Bk.Item.term{a}, st}, Con{Bk.Item.term{Bk.Term.Min{a, b}}, st}, term(a, W.Write.term(b, W.Write.token(19, rest)), st), term(b, W.Write.token(19, rest), Con{Bk.Item.term{a}, st}))
    case Bk.Term.All{+q, +A, +B}:
      trans(W.Write.quan(q, W.Write.term(A, W.Write.term(B, W.Write.token(20, rest)))), W.Write.term(A, W.Write.term(B, W.Write.token(20, rest))), rest, st, Con{Bk.Item.quan{q}, st}, Con{Bk.Item.term{Bk.Term.All{q, A, B}}, st}, quan(q, W.Write.term(A, W.Write.term(B, W.Write.token(20, rest))), st), trans(W.Write.term(A, W.Write.term(B, W.Write.token(20, rest))), W.Write.term(B, W.Write.token(20, rest)), rest, Con{Bk.Item.quan{q}, st}, Con{Bk.Item.term{A}, Con{Bk.Item.quan{q}, st}}, Con{Bk.Item.term{Bk.Term.All{q, A, B}}, st}, term(A, W.Write.term(B, W.Write.token(20, rest)), Con{Bk.Item.quan{q}, st}), term(B, W.Write.token(20, rest), Con{Bk.Item.term{A}, Con{Bk.Item.quan{q}, st}})))
    case Bk.Term.Lam{+q, +f}:
      trans(W.Write.quan(q, W.Write.term(f, W.Write.token(21, rest))), W.Write.term(f, W.Write.token(21, rest)), rest, st, Con{Bk.Item.quan{q}, st}, Con{Bk.Item.term{Bk.Term.Lam{q, f}}, st}, quan(q, W.Write.term(f, W.Write.token(21, rest)), st), term(f, W.Write.token(21, rest), Con{Bk.Item.quan{q}, st}))
    case Bk.Term.App{+q, +f, +x}:
      trans(W.Write.quan(q, W.Write.term(f, W.Write.term(x, W.Write.token(22, rest)))), W.Write.term(f, W.Write.term(x, W.Write.token(22, rest))), rest, st, Con{Bk.Item.quan{q}, st}, Con{Bk.Item.term{Bk.Term.App{q, f, x}}, st}, quan(q, W.Write.term(f, W.Write.term(x, W.Write.token(22, rest))), st), trans(W.Write.term(f, W.Write.term(x, W.Write.token(22, rest))), W.Write.term(x, W.Write.token(22, rest)), rest, Con{Bk.Item.quan{q}, st}, Con{Bk.Item.term{f}, Con{Bk.Item.quan{q}, st}}, Con{Bk.Item.term{Bk.Term.App{q, f, x}}, st}, term(f, W.Write.term(x, W.Write.token(22, rest)), Con{Bk.Item.quan{q}, st}), term(x, W.Write.token(22, rest), Con{Bk.Item.term{f}, Con{Bk.Item.quan{q}, st}})))
    case Bk.Term.Sig{+q, +A, +B}:
      trans(W.Write.quan(q, W.Write.term(A, W.Write.term(B, W.Write.token(23, rest)))), W.Write.term(A, W.Write.term(B, W.Write.token(23, rest))), rest, st, Con{Bk.Item.quan{q}, st}, Con{Bk.Item.term{Bk.Term.Sig{q, A, B}}, st}, quan(q, W.Write.term(A, W.Write.term(B, W.Write.token(23, rest))), st), trans(W.Write.term(A, W.Write.term(B, W.Write.token(23, rest))), W.Write.term(B, W.Write.token(23, rest)), rest, Con{Bk.Item.quan{q}, st}, Con{Bk.Item.term{A}, Con{Bk.Item.quan{q}, st}}, Con{Bk.Item.term{Bk.Term.Sig{q, A, B}}, st}, term(A, W.Write.term(B, W.Write.token(23, rest)), Con{Bk.Item.quan{q}, st}), term(B, W.Write.token(23, rest), Con{Bk.Item.term{A}, Con{Bk.Item.quan{q}, st}})))
    case Bk.Term.Tup{+q, +a, +b}:
      trans(W.Write.quan(q, W.Write.term(a, W.Write.term(b, W.Write.token(24, rest)))), W.Write.term(a, W.Write.term(b, W.Write.token(24, rest))), rest, st, Con{Bk.Item.quan{q}, st}, Con{Bk.Item.term{Bk.Term.Tup{q, a, b}}, st}, quan(q, W.Write.term(a, W.Write.term(b, W.Write.token(24, rest))), st), trans(W.Write.term(a, W.Write.term(b, W.Write.token(24, rest))), W.Write.term(b, W.Write.token(24, rest)), rest, Con{Bk.Item.quan{q}, st}, Con{Bk.Item.term{a}, Con{Bk.Item.quan{q}, st}}, Con{Bk.Item.term{Bk.Term.Tup{q, a, b}}, st}, term(a, W.Write.term(b, W.Write.token(24, rest)), Con{Bk.Item.quan{q}, st}), term(b, W.Write.token(24, rest), Con{Bk.Item.term{a}, Con{Bk.Item.quan{q}, st}})))
    case Bk.Term.Prj{+h}:
      term(h, W.Write.token(25, rest), st)
    case Bk.Term.Enu{+ks}:
      names(ks, W.Write.token(26, rest), st)
    case Bk.Term.Lab{+k}:
      name(k, W.Write.token(27, rest), st)
    case Bk.Term.Mat{+k, +h, +m}:
      trans(W.Write.name(k, W.Write.term(h, W.Write.term(m, W.Write.token(28, rest)))), W.Write.term(h, W.Write.term(m, W.Write.token(28, rest))), rest, st, Con{Bk.Item.name{k}, st}, Con{Bk.Item.term{Bk.Term.Mat{k, h, m}}, st}, name(k, W.Write.term(h, W.Write.term(m, W.Write.token(28, rest))), st), trans(W.Write.term(h, W.Write.term(m, W.Write.token(28, rest))), W.Write.term(m, W.Write.token(28, rest)), rest, Con{Bk.Item.name{k}, st}, Con{Bk.Item.term{h}, Con{Bk.Item.name{k}, st}}, Con{Bk.Item.term{Bk.Term.Mat{k, h, m}}, st}, term(h, W.Write.term(m, W.Write.token(28, rest)), Con{Bk.Item.name{k}, st}), term(m, W.Write.token(28, rest), Con{Bk.Item.term{h}, Con{Bk.Item.name{k}, st}})))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      trans(W.Write.term(a, W.Write.term(b, W.Write.term(T, W.Write.token(30, rest)))), W.Write.term(b, W.Write.term(T, W.Write.token(30, rest))), rest, st, Con{Bk.Item.term{a}, st}, Con{Bk.Item.term{Bk.Term.Eql{a, b, T}}, st}, term(a, W.Write.term(b, W.Write.term(T, W.Write.token(30, rest))), st), trans(W.Write.term(b, W.Write.term(T, W.Write.token(30, rest))), W.Write.term(T, W.Write.token(30, rest)), rest, Con{Bk.Item.term{a}, st}, Con{Bk.Item.term{b}, Con{Bk.Item.term{a}, st}}, Con{Bk.Item.term{Bk.Term.Eql{a, b, T}}, st}, term(b, W.Write.term(T, W.Write.token(30, rest)), Con{Bk.Item.term{a}, st}), term(T, W.Write.token(30, rest), Con{Bk.Item.term{b}, Con{Bk.Item.term{a}, st}})))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      trans(W.Write.term(e, W.Write.term(P, W.Write.term(f, W.Write.token(32, rest)))), W.Write.term(P, W.Write.term(f, W.Write.token(32, rest))), rest, st, Con{Bk.Item.term{e}, st}, Con{Bk.Item.term{Bk.Term.Rwt{e, P, f}}, st}, term(e, W.Write.term(P, W.Write.term(f, W.Write.token(32, rest))), st), trans(W.Write.term(P, W.Write.term(f, W.Write.token(32, rest))), W.Write.term(f, W.Write.token(32, rest)), rest, Con{Bk.Item.term{e}, st}, Con{Bk.Item.term{P}, Con{Bk.Item.term{e}, st}}, Con{Bk.Item.term{Bk.Term.Rwt{e, P, f}}, st}, term(P, W.Write.term(f, W.Write.token(32, rest)), Con{Bk.Item.term{e}, st}), term(f, W.Write.token(32, rest), Con{Bk.Item.term{P}, Con{Bk.Item.term{e}, st}})))

def defn(d: Bk.Def, -rest: List<&2, Word(8n)>, -st: List<&2, Bk.Item>) -> Reads(W.Write.def(d, rest), st, rest, Con{Bk.Item.def{d}, st}):
  match d:
    case Bk.Def{+k, +T, +v, +o}:
      trans(W.Write.name(k, W.Write.term(T, W.Write.term(v, W.Write.flag(o, W.Write.token(13, rest))))), W.Write.term(T, W.Write.term(v, W.Write.flag(o, W.Write.token(13, rest)))), rest, st, Con{Bk.Item.name{k}, st}, Con{Bk.Item.def{Bk.Def{k, T, v, o}}, st}, name(k, W.Write.term(T, W.Write.term(v, W.Write.flag(o, W.Write.token(13, rest)))), st), trans(W.Write.term(T, W.Write.term(v, W.Write.flag(o, W.Write.token(13, rest)))), W.Write.term(v, W.Write.flag(o, W.Write.token(13, rest))), rest, Con{Bk.Item.name{k}, st}, Con{Bk.Item.term{T}, Con{Bk.Item.name{k}, st}}, Con{Bk.Item.def{Bk.Def{k, T, v, o}}, st}, term(T, W.Write.term(v, W.Write.flag(o, W.Write.token(13, rest))), Con{Bk.Item.name{k}, st}), trans(W.Write.term(v, W.Write.flag(o, W.Write.token(13, rest))), W.Write.flag(o, W.Write.token(13, rest)), rest, Con{Bk.Item.term{T}, Con{Bk.Item.name{k}, st}}, Con{Bk.Item.term{v}, Con{Bk.Item.term{T}, Con{Bk.Item.name{k}, st}}}, Con{Bk.Item.def{Bk.Def{k, T, v, o}}, st}, term(v, W.Write.flag(o, W.Write.token(13, rest)), Con{Bk.Item.term{T}, Con{Bk.Item.name{k}, st}}), flag(o, W.Write.token(13, rest), Con{Bk.Item.term{v}, Con{Bk.Item.term{T}, Con{Bk.Item.name{k}, st}}}))))

def defs(ds: List<&2, Bk.Def>, -rest: List<&2, Word(8n)>, -st: List<&2, Bk.Item>) -> Reads(W.Write.defs(ds, rest), st, rest, Con{Bk.Item.defs{ds}, st}):
  match ds:
    case Nil{}:
      {==}
    case Con{d, more}:
      trans(W.Write.defs(more, W.Write.def(d, W.Write.token(12, rest))), W.Write.def(d, W.Write.token(12, rest)), rest, st, Con{Bk.Item.defs{more}, st}, Con{Bk.Item.defs{Con{d, more}}, st},
        defs(more, W.Write.def(d, W.Write.token(12, rest)), st), defn(d, W.Write.token(12, rest), Con{Bk.Item.defs{more}, st}))

def read_write(ds: List<&2, Bk.Def>) -> {Bk.Book.read(W.Write.book(ds)) == Some{ds} : Maybe<List<&2, Bk.Def>>}:
  defs(ds, Nil{}, Nil{})
