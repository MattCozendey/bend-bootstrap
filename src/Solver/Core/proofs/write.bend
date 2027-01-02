import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../write.bend as W
import ../../../Shared/proofs/split.bend as By
import ./terms.bend as Te

# The reader gives back the book that was written
# ===============================================

# the bytes xs from the stack st come to the bytes ys and the stack su
def Reads(xs: List<&2, Word(8n)>, st: List<&2, Bk.Item>, ys: List<&2, Word(8n)>, su: List<&2, Bk.Item>) -> Data:
  {Bk.Book.read.go(xs, Some{st}) == Bk.Book.read.go(ys, Some{su}) : Maybe<List<&2, Bk.Def>>}

def trans(-a: List<&2, Word(8n)>, -b: List<&2, Word(8n)>, -c: List<&2, Word(8n)>, -s: List<&2, Bk.Item>, -t: List<&2, Bk.Item>, -u: List<&2, Bk.Item>, p: Reads(a, s, b, t), q: Reads(b, t, c, u)) -> Reads(a, s, c, u):
  %q : {Bk.Book.read.go(a, Some{s}) == _ : Maybe<List<&2, Bk.Def>>}
  p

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
      -t1 = W.Write.name(k, W.Write.token(8, rest))
      trans(W.Write.names(more, t1), t1, rest, st, Con{Bk.Item.names{more}, st}, Con{Bk.Item.names{ks}, st},
        names(more, t1, st), name(k, W.Write.token(8, rest), Con{Bk.Item.names{more}, st}))

def term(t: Bk.Term, -rest: List<&2, Word(8n)>, -st: List<&2, Bk.Item>) -> Reads(W.Write.term(t, rest), st, rest, Con{Bk.Item.term{t}, st}):
  match t:
    case Bk.Term.Var{+i}:
      nat(i, W.Write.token(14, rest), st)
    case Bk.Term.Ref{+k}:
      name(k, W.Write.token(15, rest), st)
    case Bk.Term.Ann{+x, +T}:
      -t1 = W.Write.term(T, W.Write.token(16, rest))
      trans(W.Write.term(x, t1), t1, rest, st, Con{Bk.Item.term{x}, st}, Con{Bk.Item.term{t}, st}, term(x, t1, st), term(T, W.Write.token(16, rest), Con{Bk.Item.term{x}, st}))
    case Bk.Term.Let{+q, +v, +f}:
      -t2 = W.Write.term(v, Te.term.token(f, rest))
      trans(W.Write.quan(q, t2), t2, rest, st, Con{Bk.Item.quan{q}, st}, Con{Bk.Item.term{t}, st}, quan(q, t2, st), trans(t2, Te.term.token(f, rest), rest, Con{Bk.Item.quan{q}, st}, Con{Bk.Item.term{v}, Con{Bk.Item.quan{q}, st}}, Con{Bk.Item.term{t}, st}, term(v, Te.term.token(f, rest), Con{Bk.Item.quan{q}, st}), term(f, W.Write.token(17, rest), Con{Bk.Item.term{v}, Con{Bk.Item.quan{q}, st}})))
    case Bk.Term.Typ{+q}:
      term(q, W.Write.token(18, rest), st)
    case Bk.Term.Min{+a, +b}:
      -t3 = W.Write.term(b, W.Write.token(19, rest))
      trans(W.Write.term(a, t3), t3, rest, st, Con{Bk.Item.term{a}, st}, Con{Bk.Item.term{t}, st}, term(a, t3, st), term(b, W.Write.token(19, rest), Con{Bk.Item.term{a}, st}))
    case Bk.Term.All{+q, +A, +B}:
      -t5 = Te.term.token2(B, rest)
      -t4 = W.Write.term(A, t5)
      trans(W.Write.quan(q, t4), t4, rest, st, Con{Bk.Item.quan{q}, st}, Con{Bk.Item.term{t}, st}, quan(q, t4, st), trans(t4, t5, rest, Con{Bk.Item.quan{q}, st}, Con{Bk.Item.term{A}, Con{Bk.Item.quan{q}, st}}, Con{Bk.Item.term{t}, st}, term(A, t5, Con{Bk.Item.quan{q}, st}), term(B, W.Write.token(20, rest), Con{Bk.Item.term{A}, Con{Bk.Item.quan{q}, st}})))
    case Bk.Term.Lam{+q, +f}:
      -t6 = W.Write.term(f, W.Write.token(21, rest))
      trans(W.Write.quan(q, t6), t6, rest, st, Con{Bk.Item.quan{q}, st}, Con{Bk.Item.term{t}, st}, quan(q, t6, st), term(f, W.Write.token(21, rest), Con{Bk.Item.quan{q}, st}))
    case Bk.Term.App{+q, +f, +x}:
      -t8 = Te.term.token3(x, rest)
      -t7 = W.Write.term(f, t8)
      trans(W.Write.quan(q, t7), t7, rest, st, Con{Bk.Item.quan{q}, st}, Con{Bk.Item.term{t}, st}, quan(q, t7, st), trans(t7, t8, rest, Con{Bk.Item.quan{q}, st}, Con{Bk.Item.term{f}, Con{Bk.Item.quan{q}, st}}, Con{Bk.Item.term{t}, st}, term(f, t8, Con{Bk.Item.quan{q}, st}), term(x, W.Write.token(22, rest), Con{Bk.Item.term{f}, Con{Bk.Item.quan{q}, st}})))
    case Bk.Term.Sig{+q, +A, +B}:
      -t10 = Te.term.token4(B, rest)
      -t9 = W.Write.term(A, t10)
      trans(W.Write.quan(q, t9), t9, rest, st, Con{Bk.Item.quan{q}, st}, Con{Bk.Item.term{t}, st}, quan(q, t9, st), trans(t9, t10, rest, Con{Bk.Item.quan{q}, st}, Con{Bk.Item.term{A}, Con{Bk.Item.quan{q}, st}}, Con{Bk.Item.term{t}, st}, term(A, t10, Con{Bk.Item.quan{q}, st}), term(B, W.Write.token(23, rest), Con{Bk.Item.term{A}, Con{Bk.Item.quan{q}, st}})))
    case Bk.Term.Tup{+q, +a, +b}:
      -t12 = Te.term.token5(b, rest)
      -t11 = W.Write.term(a, t12)
      trans(W.Write.quan(q, t11), t11, rest, st, Con{Bk.Item.quan{q}, st}, Con{Bk.Item.term{t}, st}, quan(q, t11, st), trans(t11, t12, rest, Con{Bk.Item.quan{q}, st}, Con{Bk.Item.term{a}, Con{Bk.Item.quan{q}, st}}, Con{Bk.Item.term{t}, st}, term(a, t12, Con{Bk.Item.quan{q}, st}), term(b, W.Write.token(24, rest), Con{Bk.Item.term{a}, Con{Bk.Item.quan{q}, st}})))
    case Bk.Term.Prj{+h}:
      term(h, W.Write.token(25, rest), st)
    case Bk.Term.Enu{+ks}:
      names(ks, W.Write.token(26, rest), st)
    case Bk.Term.Lab{+k}:
      name(k, W.Write.token(27, rest), st)
    case Bk.Term.Mat{+k, +h, +m}:
      -t14 = Te.term.token6(m, rest)
      -t13 = W.Write.term(h, t14)
      trans(W.Write.name(k, t13), t13, rest, st, Con{Bk.Item.name{k}, st}, Con{Bk.Item.term{t}, st}, name(k, t13, st), trans(t13, t14, rest, Con{Bk.Item.name{k}, st}, Con{Bk.Item.term{h}, Con{Bk.Item.name{k}, st}}, Con{Bk.Item.term{t}, st}, term(h, t14, Con{Bk.Item.name{k}, st}), term(m, W.Write.token(28, rest), Con{Bk.Item.term{h}, Con{Bk.Item.name{k}, st}})))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      -t16 = Te.term.token7(T, rest)
      -t15 = W.Write.term(b, t16)
      trans(W.Write.term(a, t15), t15, rest, st, Con{Bk.Item.term{a}, st}, Con{Bk.Item.term{t}, st}, term(a, t15, st), trans(t15, t16, rest, Con{Bk.Item.term{a}, st}, Con{Bk.Item.term{b}, Con{Bk.Item.term{a}, st}}, Con{Bk.Item.term{t}, st}, term(b, t16, Con{Bk.Item.term{a}, st}), term(T, W.Write.token(30, rest), Con{Bk.Item.term{b}, Con{Bk.Item.term{a}, st}})))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      -t18 = Te.term.token8(f, rest)
      -t17 = W.Write.term(P, t18)
      trans(W.Write.term(e, t17), t17, rest, st, Con{Bk.Item.term{e}, st}, Con{Bk.Item.term{t}, st}, term(e, t17, st), trans(t17, t18, rest, Con{Bk.Item.term{e}, st}, Con{Bk.Item.term{P}, Con{Bk.Item.term{e}, st}}, Con{Bk.Item.term{t}, st}, term(P, t18, Con{Bk.Item.term{e}, st}), term(f, W.Write.token(32, rest), Con{Bk.Item.term{P}, Con{Bk.Item.term{e}, st}})))

def defn(d: Bk.Def, -rest: List<&2, Word(8n)>, -st: List<&2, Bk.Item>) -> Reads(W.Write.def(d, rest), st, rest, Con{Bk.Item.def{d}, st}):
  match d:
    case Bk.Def{+k, +T, +v, +o}:
      -t4: Bk.Item = Bk.Item.term{T}
      -t2: Bk.Item = Bk.Item.name{k}
      -t1 = W.Write.term(v, Te.flag.token(o, rest))
      -t3 = W.Write.term(T, t1)
      trans(W.Write.name(k, t3), t3, rest, st, Con{t2, st}, Con{Bk.Item.def{d}, st}, name(k, t3, st), trans(t3, t1, rest, Con{t2, st}, Con{t4, Con{t2, st}}, Con{Bk.Item.def{d}, st}, term(T, t1, Con{t2, st}), trans(t1, Te.flag.token(o, rest), rest, Con{t4, Con{t2, st}}, Con{Bk.Item.term{v}, Con{t4, Con{t2, st}}}, Con{Bk.Item.def{d}, st}, term(v, Te.flag.token(o, rest), Con{t4, Con{t2, st}}), By.bool(o, o2 => Reads(Te.flag.token(o2, rest), Con{Bk.Item.term{v}, Con{t4, Con{t2, st}}}, W.Write.token(13, rest), Con{Bk.Item.bool{o2}, Con{Bk.Item.term{v}, Con{t4, Con{t2, st}}}}), {==}, {==}))))

def defs(ds: List<&2, Bk.Def>, -rest: List<&2, Word(8n)>, -st: List<&2, Bk.Item>) -> Reads(W.Write.defs(ds, rest), st, rest, Con{Bk.Item.defs{ds}, st}):
  match ds:
    case Nil{}:
      {==}
    case Con{d, more}:
      -t1 = W.Write.def(d, W.Write.token(12, rest))
      trans(W.Write.defs(more, t1), t1, rest, st, Con{Bk.Item.defs{more}, st}, Con{Bk.Item.defs{ds}, st},
        defs(more, t1, st), defn(d, W.Write.token(12, rest), Con{Bk.Item.defs{more}, st}))

def read_write(ds: List<&2, Bk.Def>) -> {Bk.Book.read(W.Write.book(ds)) == Some{ds} : Maybe<List<&2, Bk.Def>>}:
  defs(ds, Nil{}, Nil{})
