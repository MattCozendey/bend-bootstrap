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
      Equal.trans(Bs(), Both(W.Write.names(more, W.Write.name(k, W.Write.token(8, a))), r), W.Write.names(more, Both(W.Write.name(k, W.Write.token(8, a)), r)), W.Write.names(more, W.Write.name(k, W.Write.token(8, Both(a, r)))),
        names(more, W.Write.name(k, W.Write.token(8, a)), r), Equal.cong(Bs(), Bs(), z => W.Write.names(more, z), Both(W.Write.name(k, W.Write.token(8, a)), r), W.Write.name(k, W.Write.token(8, Both(a, r))), name(k, W.Write.token(8, a), r)))

def flag(b: Bool, -a: Bs(), -r: Bs()) -> {Both(W.Write.flag(b, a), r) == W.Write.flag(b, Both(a, r)) : Bs()}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def term(t: Bk.Term, -s: Bs(), -r: Bs()) -> {Both(W.Write.term(t, s), r) == W.Write.term(t, Both(s, r)) : Bs()}:
  match t:
    case Bk.Term.Var{i}:
      nat(i, W.Write.token(14, s), r)
    case Bk.Term.Ref{k}:
      name(k, W.Write.token(15, s), r)
    case Bk.Term.Ann{+x, +T}:
      Equal.trans(Bs(), Both(W.Write.term(x, W.Write.term(T, W.Write.token(16, s))), r), W.Write.term(x, Both(W.Write.term(T, W.Write.token(16, s)), r)), W.Write.term(x, W.Write.term(T, W.Write.token(16, Both(s, r)))), term(x, W.Write.term(T, W.Write.token(16, s)), r), Equal.cong(Bs(), Bs(), z => W.Write.term(x, z), Both(W.Write.term(T, W.Write.token(16, s)), r), W.Write.term(T, W.Write.token(16, Both(s, r))), term(T, W.Write.token(16, s), r)))
    case Bk.Term.Let{+q, +v, +f}:
      Equal.trans(Bs(), Both(W.Write.quan(q, W.Write.term(v, W.Write.term(f, W.Write.token(17, s)))), r), W.Write.quan(q, Both(W.Write.term(v, W.Write.term(f, W.Write.token(17, s))), r)), W.Write.quan(q, W.Write.term(v, W.Write.term(f, W.Write.token(17, Both(s, r))))), quan(q, W.Write.term(v, W.Write.term(f, W.Write.token(17, s))), r), Equal.cong(Bs(), Bs(), z => W.Write.quan(q, z), Both(W.Write.term(v, W.Write.term(f, W.Write.token(17, s))), r), W.Write.term(v, W.Write.term(f, W.Write.token(17, Both(s, r)))), Equal.trans(Bs(), Both(W.Write.term(v, W.Write.term(f, W.Write.token(17, s))), r), W.Write.term(v, Both(W.Write.term(f, W.Write.token(17, s)), r)), W.Write.term(v, W.Write.term(f, W.Write.token(17, Both(s, r)))), term(v, W.Write.term(f, W.Write.token(17, s)), r), Equal.cong(Bs(), Bs(), z => W.Write.term(v, z), Both(W.Write.term(f, W.Write.token(17, s)), r), W.Write.term(f, W.Write.token(17, Both(s, r))), term(f, W.Write.token(17, s), r)))))
    case Bk.Term.Typ{q}:
      term(q, W.Write.token(18, s), r)
    case Bk.Term.Min{+a, +b}:
      Equal.trans(Bs(), Both(W.Write.term(a, W.Write.term(b, W.Write.token(19, s))), r), W.Write.term(a, Both(W.Write.term(b, W.Write.token(19, s)), r)), W.Write.term(a, W.Write.term(b, W.Write.token(19, Both(s, r)))), term(a, W.Write.term(b, W.Write.token(19, s)), r), Equal.cong(Bs(), Bs(), z => W.Write.term(a, z), Both(W.Write.term(b, W.Write.token(19, s)), r), W.Write.term(b, W.Write.token(19, Both(s, r))), term(b, W.Write.token(19, s), r)))
    case Bk.Term.All{+q, +A, +B}:
      Equal.trans(Bs(), Both(W.Write.quan(q, W.Write.term(A, W.Write.term(B, W.Write.token(20, s)))), r), W.Write.quan(q, Both(W.Write.term(A, W.Write.term(B, W.Write.token(20, s))), r)), W.Write.quan(q, W.Write.term(A, W.Write.term(B, W.Write.token(20, Both(s, r))))), quan(q, W.Write.term(A, W.Write.term(B, W.Write.token(20, s))), r), Equal.cong(Bs(), Bs(), z => W.Write.quan(q, z), Both(W.Write.term(A, W.Write.term(B, W.Write.token(20, s))), r), W.Write.term(A, W.Write.term(B, W.Write.token(20, Both(s, r)))), Equal.trans(Bs(), Both(W.Write.term(A, W.Write.term(B, W.Write.token(20, s))), r), W.Write.term(A, Both(W.Write.term(B, W.Write.token(20, s)), r)), W.Write.term(A, W.Write.term(B, W.Write.token(20, Both(s, r)))), term(A, W.Write.term(B, W.Write.token(20, s)), r), Equal.cong(Bs(), Bs(), z => W.Write.term(A, z), Both(W.Write.term(B, W.Write.token(20, s)), r), W.Write.term(B, W.Write.token(20, Both(s, r))), term(B, W.Write.token(20, s), r)))))
    case Bk.Term.Lam{+q, +f}:
      Equal.trans(Bs(), Both(W.Write.quan(q, W.Write.term(f, W.Write.token(21, s))), r), W.Write.quan(q, Both(W.Write.term(f, W.Write.token(21, s)), r)), W.Write.quan(q, W.Write.term(f, W.Write.token(21, Both(s, r)))), quan(q, W.Write.term(f, W.Write.token(21, s)), r), Equal.cong(Bs(), Bs(), z => W.Write.quan(q, z), Both(W.Write.term(f, W.Write.token(21, s)), r), W.Write.term(f, W.Write.token(21, Both(s, r))), term(f, W.Write.token(21, s), r)))
    case Bk.Term.App{+q, +f, +x}:
      Equal.trans(Bs(), Both(W.Write.quan(q, W.Write.term(f, W.Write.term(x, W.Write.token(22, s)))), r), W.Write.quan(q, Both(W.Write.term(f, W.Write.term(x, W.Write.token(22, s))), r)), W.Write.quan(q, W.Write.term(f, W.Write.term(x, W.Write.token(22, Both(s, r))))), quan(q, W.Write.term(f, W.Write.term(x, W.Write.token(22, s))), r), Equal.cong(Bs(), Bs(), z => W.Write.quan(q, z), Both(W.Write.term(f, W.Write.term(x, W.Write.token(22, s))), r), W.Write.term(f, W.Write.term(x, W.Write.token(22, Both(s, r)))), Equal.trans(Bs(), Both(W.Write.term(f, W.Write.term(x, W.Write.token(22, s))), r), W.Write.term(f, Both(W.Write.term(x, W.Write.token(22, s)), r)), W.Write.term(f, W.Write.term(x, W.Write.token(22, Both(s, r)))), term(f, W.Write.term(x, W.Write.token(22, s)), r), Equal.cong(Bs(), Bs(), z => W.Write.term(f, z), Both(W.Write.term(x, W.Write.token(22, s)), r), W.Write.term(x, W.Write.token(22, Both(s, r))), term(x, W.Write.token(22, s), r)))))
    case Bk.Term.Sig{+q, +A, +B}:
      Equal.trans(Bs(), Both(W.Write.quan(q, W.Write.term(A, W.Write.term(B, W.Write.token(23, s)))), r), W.Write.quan(q, Both(W.Write.term(A, W.Write.term(B, W.Write.token(23, s))), r)), W.Write.quan(q, W.Write.term(A, W.Write.term(B, W.Write.token(23, Both(s, r))))), quan(q, W.Write.term(A, W.Write.term(B, W.Write.token(23, s))), r), Equal.cong(Bs(), Bs(), z => W.Write.quan(q, z), Both(W.Write.term(A, W.Write.term(B, W.Write.token(23, s))), r), W.Write.term(A, W.Write.term(B, W.Write.token(23, Both(s, r)))), Equal.trans(Bs(), Both(W.Write.term(A, W.Write.term(B, W.Write.token(23, s))), r), W.Write.term(A, Both(W.Write.term(B, W.Write.token(23, s)), r)), W.Write.term(A, W.Write.term(B, W.Write.token(23, Both(s, r)))), term(A, W.Write.term(B, W.Write.token(23, s)), r), Equal.cong(Bs(), Bs(), z => W.Write.term(A, z), Both(W.Write.term(B, W.Write.token(23, s)), r), W.Write.term(B, W.Write.token(23, Both(s, r))), term(B, W.Write.token(23, s), r)))))
    case Bk.Term.Tup{+q, +a, +b}:
      Equal.trans(Bs(), Both(W.Write.quan(q, W.Write.term(a, W.Write.term(b, W.Write.token(24, s)))), r), W.Write.quan(q, Both(W.Write.term(a, W.Write.term(b, W.Write.token(24, s))), r)), W.Write.quan(q, W.Write.term(a, W.Write.term(b, W.Write.token(24, Both(s, r))))), quan(q, W.Write.term(a, W.Write.term(b, W.Write.token(24, s))), r), Equal.cong(Bs(), Bs(), z => W.Write.quan(q, z), Both(W.Write.term(a, W.Write.term(b, W.Write.token(24, s))), r), W.Write.term(a, W.Write.term(b, W.Write.token(24, Both(s, r)))), Equal.trans(Bs(), Both(W.Write.term(a, W.Write.term(b, W.Write.token(24, s))), r), W.Write.term(a, Both(W.Write.term(b, W.Write.token(24, s)), r)), W.Write.term(a, W.Write.term(b, W.Write.token(24, Both(s, r)))), term(a, W.Write.term(b, W.Write.token(24, s)), r), Equal.cong(Bs(), Bs(), z => W.Write.term(a, z), Both(W.Write.term(b, W.Write.token(24, s)), r), W.Write.term(b, W.Write.token(24, Both(s, r))), term(b, W.Write.token(24, s), r)))))
    case Bk.Term.Prj{h}:
      term(h, W.Write.token(25, s), r)
    case Bk.Term.Enu{ks}:
      names(ks, W.Write.token(26, s), r)
    case Bk.Term.Lab{k}:
      name(k, W.Write.token(27, s), r)
    case Bk.Term.Mat{+k, +h, +m}:
      Equal.trans(Bs(), Both(W.Write.name(k, W.Write.term(h, W.Write.term(m, W.Write.token(28, s)))), r), W.Write.name(k, Both(W.Write.term(h, W.Write.term(m, W.Write.token(28, s))), r)), W.Write.name(k, W.Write.term(h, W.Write.term(m, W.Write.token(28, Both(s, r))))), name(k, W.Write.term(h, W.Write.term(m, W.Write.token(28, s))), r), Equal.cong(Bs(), Bs(), z => W.Write.name(k, z), Both(W.Write.term(h, W.Write.term(m, W.Write.token(28, s))), r), W.Write.term(h, W.Write.term(m, W.Write.token(28, Both(s, r)))), Equal.trans(Bs(), Both(W.Write.term(h, W.Write.term(m, W.Write.token(28, s))), r), W.Write.term(h, Both(W.Write.term(m, W.Write.token(28, s)), r)), W.Write.term(h, W.Write.term(m, W.Write.token(28, Both(s, r)))), term(h, W.Write.term(m, W.Write.token(28, s)), r), Equal.cong(Bs(), Bs(), z => W.Write.term(h, z), Both(W.Write.term(m, W.Write.token(28, s)), r), W.Write.term(m, W.Write.token(28, Both(s, r))), term(m, W.Write.token(28, s), r)))))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      Equal.trans(Bs(), Both(W.Write.term(a, W.Write.term(b, W.Write.term(T, W.Write.token(30, s)))), r), W.Write.term(a, Both(W.Write.term(b, W.Write.term(T, W.Write.token(30, s))), r)), W.Write.term(a, W.Write.term(b, W.Write.term(T, W.Write.token(30, Both(s, r))))), term(a, W.Write.term(b, W.Write.term(T, W.Write.token(30, s))), r), Equal.cong(Bs(), Bs(), z => W.Write.term(a, z), Both(W.Write.term(b, W.Write.term(T, W.Write.token(30, s))), r), W.Write.term(b, W.Write.term(T, W.Write.token(30, Both(s, r)))), Equal.trans(Bs(), Both(W.Write.term(b, W.Write.term(T, W.Write.token(30, s))), r), W.Write.term(b, Both(W.Write.term(T, W.Write.token(30, s)), r)), W.Write.term(b, W.Write.term(T, W.Write.token(30, Both(s, r)))), term(b, W.Write.term(T, W.Write.token(30, s)), r), Equal.cong(Bs(), Bs(), z => W.Write.term(b, z), Both(W.Write.term(T, W.Write.token(30, s)), r), W.Write.term(T, W.Write.token(30, Both(s, r))), term(T, W.Write.token(30, s), r)))))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      Equal.trans(Bs(), Both(W.Write.term(e, W.Write.term(P, W.Write.term(f, W.Write.token(32, s)))), r), W.Write.term(e, Both(W.Write.term(P, W.Write.term(f, W.Write.token(32, s))), r)), W.Write.term(e, W.Write.term(P, W.Write.term(f, W.Write.token(32, Both(s, r))))), term(e, W.Write.term(P, W.Write.term(f, W.Write.token(32, s))), r), Equal.cong(Bs(), Bs(), z => W.Write.term(e, z), Both(W.Write.term(P, W.Write.term(f, W.Write.token(32, s))), r), W.Write.term(P, W.Write.term(f, W.Write.token(32, Both(s, r)))), Equal.trans(Bs(), Both(W.Write.term(P, W.Write.term(f, W.Write.token(32, s))), r), W.Write.term(P, Both(W.Write.term(f, W.Write.token(32, s)), r)), W.Write.term(P, W.Write.term(f, W.Write.token(32, Both(s, r)))), term(P, W.Write.term(f, W.Write.token(32, s)), r), Equal.cong(Bs(), Bs(), z => W.Write.term(P, z), Both(W.Write.term(f, W.Write.token(32, s)), r), W.Write.term(f, W.Write.token(32, Both(s, r))), term(f, W.Write.token(32, s), r)))))

# a def, with the token that puts it into the list
def one(d: Bk.Def, -a: Bs(), -r: Bs()) -> {Both(W.Write.def(d, W.Write.token(12, a)), r) == W.Write.def(d, W.Write.token(12, Both(a, r))) : Bs()}:
  match d:
    case Bk.Def{+k, +T, +v, +o}:
      Equal.trans(Bs(), Both(W.Write.name(k, W.Write.term(T, W.Write.term(v, W.Write.flag(o, W.Write.token(13, W.Write.token(12, a)))))), r), W.Write.name(k, Both(W.Write.term(T, W.Write.term(v, W.Write.flag(o, W.Write.token(13, W.Write.token(12, a))))), r)), W.Write.name(k, W.Write.term(T, W.Write.term(v, W.Write.flag(o, W.Write.token(13, W.Write.token(12, Both(a, r))))))), name(k, W.Write.term(T, W.Write.term(v, W.Write.flag(o, W.Write.token(13, W.Write.token(12, a))))), r), Equal.cong(Bs(), Bs(), z => W.Write.name(k, z), Both(W.Write.term(T, W.Write.term(v, W.Write.flag(o, W.Write.token(13, W.Write.token(12, a))))), r), W.Write.term(T, W.Write.term(v, W.Write.flag(o, W.Write.token(13, W.Write.token(12, Both(a, r)))))), Equal.trans(Bs(), Both(W.Write.term(T, W.Write.term(v, W.Write.flag(o, W.Write.token(13, W.Write.token(12, a))))), r), W.Write.term(T, Both(W.Write.term(v, W.Write.flag(o, W.Write.token(13, W.Write.token(12, a)))), r)), W.Write.term(T, W.Write.term(v, W.Write.flag(o, W.Write.token(13, W.Write.token(12, Both(a, r)))))), term(T, W.Write.term(v, W.Write.flag(o, W.Write.token(13, W.Write.token(12, a)))), r), Equal.cong(Bs(), Bs(), z => W.Write.term(T, z), Both(W.Write.term(v, W.Write.flag(o, W.Write.token(13, W.Write.token(12, a)))), r), W.Write.term(v, W.Write.flag(o, W.Write.token(13, W.Write.token(12, Both(a, r))))), Equal.trans(Bs(), Both(W.Write.term(v, W.Write.flag(o, W.Write.token(13, W.Write.token(12, a)))), r), W.Write.term(v, Both(W.Write.flag(o, W.Write.token(13, W.Write.token(12, a))), r)), W.Write.term(v, W.Write.flag(o, W.Write.token(13, W.Write.token(12, Both(a, r))))), term(v, W.Write.flag(o, W.Write.token(13, W.Write.token(12, a))), r), Equal.cong(Bs(), Bs(), z => W.Write.term(v, z), Both(W.Write.flag(o, W.Write.token(13, W.Write.token(12, a))), r), W.Write.flag(o, W.Write.token(13, W.Write.token(12, Both(a, r)))), flag(o, W.Write.token(13, W.Write.token(12, a)), r)))))))

def defs(ds: List<&2, Bk.Def>, -a: Bs(), -r: Bs()) -> {Both(W.Write.defs(ds, a), r) == W.Write.defs(ds, Both(a, r)) : Bs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +more}:
      Equal.trans(Bs(), Both(W.Write.defs(more, W.Write.def(d, W.Write.token(12, a))), r), W.Write.defs(more, Both(W.Write.def(d, W.Write.token(12, a)), r)), W.Write.defs(more, W.Write.def(d, W.Write.token(12, Both(a, r)))),
        defs(more, W.Write.def(d, W.Write.token(12, a)), r),
        Equal.cong(Bs(), Bs(), z => W.Write.defs(more, z), Both(W.Write.def(d, W.Write.token(12, a)), r), W.Write.def(d, W.Write.token(12, Both(a, r))), one(d, a, r)))

# The commands
# ------------

def Parts(rs: List<&2, Bk.Def>) -> List<&2, Bs()>:
  match rs:
    case Nil{}:
      Nil{}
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

def start(rs: List<&2, Bk.Def>, -i: Bs(), -j: Bs(), -c: C.Core) -> {F.Defs.feed(rs, La.Reply.core(C.Core.run(j, La.Reply.core(C.Core.run(i, c))))) == La.Core.after(Con{i, Con{j, Parts(rs)}}, c) : C.Core}:
  feed(rs, La.Reply.core(C.Core.run(j, La.Reply.core(C.Core.run(i, c)))))

# FACT: the solver with the book is the one after the commands
def core(-rows: U32, -e: U32, +ds: List<&2, Bk.Def>, -c: C.Core) -> {F.Book.core(rows, e, ds, c) == La.Core.after(Commands(rows, e, ds), c) : C.Core}:
  start(F.Defs.back(ds, Nil{}), F.Command.sizes(rows, e), F.Command.more(W.Write.token(11, Nil{})), c)

def parts(ds: List<&2, Bk.Def>, +out: List<&2, Bk.Def>) -> {La.Commands.book(Parts(F.Defs.back(ds, out)), W.Write.token(11, Nil{})) == La.Commands.book(Parts(out), W.Write.defs(ds, Nil{})) : Bs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +more}:
      Equal.trans(Bs(), La.Commands.book(Parts(F.Defs.back(more, Con{d, out})), W.Write.token(11, Nil{})), La.Commands.book(Parts(out), Both(W.Write.defs(more, Nil{}), W.Write.def(d, W.Write.token(12, Nil{})))), La.Commands.book(Parts(out), W.Write.defs(more, W.Write.def(d, W.Write.token(12, Nil{})))),
        parts(more, Con{d, out}),
        Equal.cong(Bs(), Bs(), z => La.Commands.book(Parts(out), z), Both(W.Write.defs(more, Nil{}), W.Write.def(d, W.Write.token(12, Nil{}))), W.Write.defs(more, W.Write.def(d, W.Write.token(12, Nil{}))), defs(more, Nil{}, W.Write.def(d, W.Write.token(12, Nil{})))))

# FACT: the bytes that the commands give are those of the book
def book(-rows: U32, -e: U32, +ds: List<&2, Bk.Def>) -> {La.Commands.book(Commands(rows, e, ds), Nil{}) == W.Write.book(ds) : Bs()}:
  parts(ds, Nil{})
