# Facts: the parts of a book
# ==========================
#
# The solver gets a book in parts (Defs.feed of ../impl.bend). Together they are the bytes of the
# book, and the solver is as after the commands of these parts.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Solver/Core/impl.bend as C
import ../../../Solver/Core/laws.bend as La
import ../../../Solver/Core/write.bend as W
import ../impl.bend as F
import ../../../Shared/proofs/split.bend as By
import ../../../Solver/Core/proofs/terms.bend as Te

def Bs() -> Data:
  List<&2, Word(8n)>

def Both(a: Bs(), b: Bs()) -> Bs():
  List.append(&2, Word(8n), a, b)

# What stands before r may be written alone
# -----------------------------------------

def quan(q: Bk.Quan, -a: Bs(), -r: Bs()) -> {Both(W.Write.quan(q, a), r) == W.Write.quan(q, Both(a, r)) : Bs()}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def nat(n: Nat, -a: Bs(), -r: Bs()) -> {Both(W.Write.nat(n, a), r) == W.Write.nat(n, Both(a, r)) : Bs()}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      nat(p, W.Write.token(4, a), r)

def name(k: Bs(), -a: Bs(), -r: Bs()) -> {Both(W.Write.name(k, a), r) == W.Write.name(k, Both(a, r)) : Bs()}:
  match k:
    case Nil{}:
      {==}
    case Con{b, more}:
      name(more, Con{Sd.Byte.from_u32(6), Con{b, a}}, r)

def names(ks: List<&2, Bs()>, -a: Bs(), -r: Bs()) -> {Both(W.Write.names(ks, a), r) == W.Write.names(ks, Both(a, r)) : Bs()}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, more}:
      %name(k, W.Write.token(8, a), r) : {Both(W.Write.names(more, W.Write.name(k, W.Write.token(8, a))), r) == W.Write.names(more, _) : Bs()}
      names(more, W.Write.name(k, W.Write.token(8, a)), r)

def term(t: Bk.Term, -s: Bs(), -r: Bs()) -> {Both(W.Write.term(t, s), r) == W.Write.term(t, Both(s, r)) : Bs()}:
  match t:
    case Bk.Term.Var{i}:
      nat(i, W.Write.token(14, s), r)
    case Bk.Term.Ref{k}:
      name(k, W.Write.token(15, s), r)
    case Bk.Term.Ann{+x, +T}:
      %term(T, W.Write.token(16, s), r) : {Both(W.Write.term(x, W.Write.term(T, W.Write.token(16, s))), r) == W.Write.term(x, _) : Bs()}
      term(x, W.Write.term(T, W.Write.token(16, s)), r)
    case Bk.Term.Let{+q, +v, +f}:
      -t1 = W.Write.term(v, Te.term.token(f, s))
      %term(f, W.Write.token(17, s), r) : {Both(W.Write.quan(q, t1), r) == W.Write.quan(q, W.Write.term(v, _)) : Bs()}
      %term(v, Te.term.token(f, s), r) : {Both(W.Write.quan(q, t1), r) == W.Write.quan(q, _) : Bs()}
      quan(q, t1, r)
    case Bk.Term.Typ{q}:
      term(q, W.Write.token(18, s), r)
    case Bk.Term.Min{+a, +b}:
      %term(b, W.Write.token(19, s), r) : {Both(W.Write.term(a, W.Write.term(b, W.Write.token(19, s))), r) == W.Write.term(a, _) : Bs()}
      term(a, W.Write.term(b, W.Write.token(19, s)), r)
    case Bk.Term.All{+q, +A, +B}:
      -t2 = W.Write.term(A, Te.term.token2(B, s))
      %term(B, W.Write.token(20, s), r) : {Both(W.Write.quan(q, t2), r) == W.Write.quan(q, W.Write.term(A, _)) : Bs()}
      %term(A, Te.term.token2(B, s), r) : {Both(W.Write.quan(q, t2), r) == W.Write.quan(q, _) : Bs()}
      quan(q, t2, r)
    case Bk.Term.Lam{+q, +f}:
      %term(f, W.Write.token(21, s), r) : {Both(W.Write.quan(q, W.Write.term(f, W.Write.token(21, s))), r) == W.Write.quan(q, _) : Bs()}
      quan(q, W.Write.term(f, W.Write.token(21, s)), r)
    case Bk.Term.App{+q, +f, +x}:
      -t3 = W.Write.term(f, Te.term.token3(x, s))
      %term(x, W.Write.token(22, s), r) : {Both(W.Write.quan(q, t3), r) == W.Write.quan(q, W.Write.term(f, _)) : Bs()}
      %term(f, Te.term.token3(x, s), r) : {Both(W.Write.quan(q, t3), r) == W.Write.quan(q, _) : Bs()}
      quan(q, t3, r)
    case Bk.Term.Sig{+q, +A, +B}:
      -t4 = W.Write.term(A, Te.term.token4(B, s))
      %term(B, W.Write.token(23, s), r) : {Both(W.Write.quan(q, t4), r) == W.Write.quan(q, W.Write.term(A, _)) : Bs()}
      %term(A, Te.term.token4(B, s), r) : {Both(W.Write.quan(q, t4), r) == W.Write.quan(q, _) : Bs()}
      quan(q, t4, r)
    case Bk.Term.Tup{+q, +a, +b}:
      -t5 = W.Write.term(a, Te.term.token5(b, s))
      %term(b, W.Write.token(24, s), r) : {Both(W.Write.quan(q, t5), r) == W.Write.quan(q, W.Write.term(a, _)) : Bs()}
      %term(a, Te.term.token5(b, s), r) : {Both(W.Write.quan(q, t5), r) == W.Write.quan(q, _) : Bs()}
      quan(q, t5, r)
    case Bk.Term.Prj{h}:
      term(h, W.Write.token(25, s), r)
    case Bk.Term.Enu{ks}:
      names(ks, W.Write.token(26, s), r)
    case Bk.Term.Lab{k}:
      name(k, W.Write.token(27, s), r)
    case Bk.Term.Mat{+k, +h, +m}:
      -t6 = W.Write.term(h, Te.term.token6(m, s))
      %term(m, W.Write.token(28, s), r) : {Both(W.Write.name(k, t6), r) == W.Write.name(k, W.Write.term(h, _)) : Bs()}
      %term(h, Te.term.token6(m, s), r) : {Both(W.Write.name(k, t6), r) == W.Write.name(k, _) : Bs()}
      name(k, t6, r)
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      -t7 = W.Write.term(b, Te.term.token7(T, s))
      %term(T, W.Write.token(30, s), r) : {Both(W.Write.term(a, t7), r) == W.Write.term(a, W.Write.term(b, _)) : Bs()}
      %term(b, Te.term.token7(T, s), r) : {Both(W.Write.term(a, t7), r) == W.Write.term(a, _) : Bs()}
      term(a, t7, r)
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      -t8 = W.Write.term(P, Te.term.token8(f, s))
      %term(f, W.Write.token(32, s), r) : {Both(W.Write.term(e, t8), r) == W.Write.term(e, W.Write.term(P, _)) : Bs()}
      %term(P, Te.term.token8(f, s), r) : {Both(W.Write.term(e, t8), r) == W.Write.term(e, _) : Bs()}
      term(e, t8, r)

# a def, with the token that puts it into the list
def one(d: Bk.Def, -a: Bs(), -r: Bs()) -> {Both(W.Write.def(d, W.Write.token(12, a)), r) == W.Write.def(d, W.Write.token(12, Both(a, r))) : Bs()}:
  match d:
    case Bk.Def{+k, +T, +v, +o}:
      -t2 = W.Write.token(13, W.Write.token(12, a))
      -t1 = W.Write.term(v, W.Write.flag(o, t2))
      -t3 = Both(W.Write.name(k, W.Write.term(T, t1)), r)
      %By.bool(o, b => {Both(W.Write.flag(b, t2), r) == W.Write.flag(b, Both(t2, r)) : Bs()}, {==}, {==}) : {t3 == W.Write.name(k, W.Write.term(T, W.Write.term(v, _))) : Bs()}
      %term(v, W.Write.flag(o, t2), r) : {t3 == W.Write.name(k, W.Write.term(T, _)) : Bs()}
      %term(T, t1, r) : {t3 == W.Write.name(k, _) : Bs()}
      name(k, W.Write.term(T, t1), r)

def defs(ds: List<&2, Bk.Def>, -a: Bs(), -r: Bs()) -> {Both(W.Write.defs(ds, a), r) == W.Write.defs(ds, Both(a, r)) : Bs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +more}:
      %one(d, a, r) : {Both(W.Write.defs(more, W.Write.def(d, W.Write.token(12, a))), r) == W.Write.defs(more, _) : Bs()}
      defs(more, W.Write.def(d, W.Write.token(12, a)), r)

# The commands
# ------------

def Parts(rs: List<&2, Bk.Def>) -> List<&2, Bs()>:
  match rs:
    case Nil{}:
      rs
    case Con{d, rest}:
      Con{F.Command.def(d), Parts(rest)}

# the commands that give the solver the book ds
def Commands(rows: U32, e: U32, ds: List<&2, Bk.Def>) -> List<&2, Bs()>:
  Con{F.Command.sizes(rows, e), Con{F.Command.more(W.Write.token(11, Nil{})), Parts(F.Defs.back(ds, Nil{}))}}

def feed(rs: List<&2, Bk.Def>, -c: C.Core) -> {F.Defs.feed(rs, c) == La.Core.after(Parts(rs), c) : C.Core}:
  match rs:
    case Nil{}:
      {==}
    case Con{d, rest}:
      feed(rest, La.Reply.core(C.Core.run(F.Command.def(d), c)))

# FACT: the solver with the book is the one after the commands
def core(-rows: U32, -e: U32, +ds: List<&2, Bk.Def>, -c: C.Core) -> {F.Book.core(rows, e, ds, c) == La.Core.after(Commands(rows, e, ds), c) : C.Core}:
  feed(F.Defs.back(ds, Nil{}), La.Reply.core(C.Core.run(F.Command.more(W.Write.token(11, Nil{})), La.Reply.core(C.Core.run(F.Command.sizes(rows, e), c)))))

def parts(ds: List<&2, Bk.Def>, +out: List<&2, Bk.Def>) -> {La.Commands.book(Parts(F.Defs.back(ds, out)), W.Write.token(11, Nil{})) == La.Commands.book(Parts(out), W.Write.defs(ds, Nil{})) : Bs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +more}:
      %defs(more, Nil{}, W.Write.def(d, W.Write.token(12, Nil{}))) : {La.Commands.book(Parts(F.Defs.back(more, Con{d, out})), W.Write.token(11, Nil{})) == La.Commands.book(Parts(out), _) : Bs()}
      parts(more, Con{d, out})

# FACT: the bytes that the commands give are those of the book
def book(-rows: U32, -e: U32, +ds: List<&2, Bk.Def>) -> {La.Commands.book(Commands(rows, e, ds), Nil{}) == W.Write.book(ds) : Bs()}:
  parts(ds, Nil{})
