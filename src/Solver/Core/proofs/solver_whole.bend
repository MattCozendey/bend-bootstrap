import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../impl.bend as C
import ../laws.bend as L
import ../solver_laws.bend as Sl
import ../write.bend as W
import ./write.bend as Wp
import ../../../Shared/proofs/split.bend as By
import ./terms.bend as Te

# A whole book in commands
# ========================
#
# The commands of Commands.whole give the bytes that W.Write.book gives at once.

# More bytes after those of a part
# --------------------------------

def quan_app(x: Bk.Quan, +r: List<&2, Word(8n)>, +s: List<&2, Word(8n)>) -> {List.append(&2, Word(8n), W.Write.quan(x, r), s) == W.Write.quan(x, List.append(&2, Word(8n), r, s)) : List<&2, Word(8n)>}:
  match x:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def nat_app(x: Nat, +r: List<&2, Word(8n)>, +s: List<&2, Word(8n)>) -> {List.append(&2, Word(8n), W.Write.nat(x, r), s) == W.Write.nat(x, List.append(&2, Word(8n), r, s)) : List<&2, Word(8n)>}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      nat_app(p, W.Write.token(4, r), s)

def name_app(x: List<&2, Word(8n)>, +r: List<&2, Word(8n)>, +s: List<&2, Word(8n)>) -> {List.append(&2, Word(8n), W.Write.name(x, r), s) == W.Write.name(x, List.append(&2, Word(8n), r, s)) : List<&2, Word(8n)>}:
  match x:
    case Nil{}:
      {==}
    case Con{+b, more}:
      name_app(more, Con{Sd.Byte.from_u32(6), Con{b, r}}, s)

def names_app(x: List<&2, List<&2, Word(8n)>>, +r: List<&2, Word(8n)>, +s: List<&2, Word(8n)>) -> {List.append(&2, Word(8n), W.Write.names(x, r), s) == W.Write.names(x, List.append(&2, Word(8n), r, s)) : List<&2, Word(8n)>}:
  match x:
    case Nil{}:
      {==}
    case Con{+k, +more}:
      %name_app(k, W.Write.token(8, r), s) : {List.append(&2, Word(8n), W.Write.names(more, W.Write.name(k, W.Write.token(8, r))), s) == W.Write.names(more, _) : List<&2, Word(8n)>}
      names_app(more, W.Write.name(k, W.Write.token(8, r)), s)

def term_app(x: Bk.Term, +r: List<&2, Word(8n)>, +s: List<&2, Word(8n)>) -> {List.append(&2, Word(8n), W.Write.term(x, r), s) == W.Write.term(x, List.append(&2, Word(8n), r, s)) : List<&2, Word(8n)>}:
  match x:
    case Bk.Term.Var{+i}:
      nat_app(i, W.Write.token(14, r), s)
    case Bk.Term.Ref{+k}:
      name_app(k, W.Write.token(15, r), s)
    case Bk.Term.Ann{+x0, +T}:
      %term_app(T, W.Write.token(16, r), s) : {List.append(&2, Word(8n), W.Write.term(x0, W.Write.term(T, W.Write.token(16, r))), s) == W.Write.term(x0, _) : List<&2, Word(8n)>}
      term_app(x0, W.Write.term(T, W.Write.token(16, r)), s)
    case Bk.Term.Let{+q, +v, +f}:
      -t1 = List.append(&2, Word(8n), W.Write.quan(q, W.Write.term(v, Te.term.token(f, r))), s)
      %term_app(f, W.Write.token(17, r), s) : {t1 == W.Write.quan(q, W.Write.term(v, _)) : List<&2, Word(8n)>}
      %term_app(v, Te.term.token(f, r), s) : {t1 == W.Write.quan(q, _) : List<&2, Word(8n)>}
      quan_app(q, W.Write.term(v, Te.term.token(f, r)), s)
    case Bk.Term.Typ{+q}:
      term_app(q, W.Write.token(18, r), s)
    case Bk.Term.Min{+a, +b}:
      %term_app(b, W.Write.token(19, r), s) : {List.append(&2, Word(8n), W.Write.term(a, W.Write.term(b, W.Write.token(19, r))), s) == W.Write.term(a, _) : List<&2, Word(8n)>}
      term_app(a, W.Write.term(b, W.Write.token(19, r)), s)
    case Bk.Term.All{+q, +A, +B}:
      -t2 = List.append(&2, Word(8n), W.Write.quan(q, W.Write.term(A, Te.term.token2(B, r))), s)
      %term_app(B, W.Write.token(20, r), s) : {t2 == W.Write.quan(q, W.Write.term(A, _)) : List<&2, Word(8n)>}
      %term_app(A, Te.term.token2(B, r), s) : {t2 == W.Write.quan(q, _) : List<&2, Word(8n)>}
      quan_app(q, W.Write.term(A, Te.term.token2(B, r)), s)
    case Bk.Term.Lam{+q, +f}:
      %term_app(f, W.Write.token(21, r), s) : {List.append(&2, Word(8n), W.Write.quan(q, W.Write.term(f, W.Write.token(21, r))), s) == W.Write.quan(q, _) : List<&2, Word(8n)>}
      quan_app(q, W.Write.term(f, W.Write.token(21, r)), s)
    case Bk.Term.App{+q, +f, +x0}:
      -t3 = List.append(&2, Word(8n), W.Write.quan(q, W.Write.term(f, Te.term.token3(x0, r))), s)
      %term_app(x0, W.Write.token(22, r), s) : {t3 == W.Write.quan(q, W.Write.term(f, _)) : List<&2, Word(8n)>}
      %term_app(f, Te.term.token3(x0, r), s) : {t3 == W.Write.quan(q, _) : List<&2, Word(8n)>}
      quan_app(q, W.Write.term(f, Te.term.token3(x0, r)), s)
    case Bk.Term.Sig{+q, +A, +B}:
      -t4 = List.append(&2, Word(8n), W.Write.quan(q, W.Write.term(A, Te.term.token4(B, r))), s)
      %term_app(B, W.Write.token(23, r), s) : {t4 == W.Write.quan(q, W.Write.term(A, _)) : List<&2, Word(8n)>}
      %term_app(A, Te.term.token4(B, r), s) : {t4 == W.Write.quan(q, _) : List<&2, Word(8n)>}
      quan_app(q, W.Write.term(A, Te.term.token4(B, r)), s)
    case Bk.Term.Tup{+q, +a, +b}:
      -t5 = List.append(&2, Word(8n), W.Write.quan(q, W.Write.term(a, Te.term.token5(b, r))), s)
      %term_app(b, W.Write.token(24, r), s) : {t5 == W.Write.quan(q, W.Write.term(a, _)) : List<&2, Word(8n)>}
      %term_app(a, Te.term.token5(b, r), s) : {t5 == W.Write.quan(q, _) : List<&2, Word(8n)>}
      quan_app(q, W.Write.term(a, Te.term.token5(b, r)), s)
    case Bk.Term.Prj{+h}:
      term_app(h, W.Write.token(25, r), s)
    case Bk.Term.Enu{+ks}:
      names_app(ks, W.Write.token(26, r), s)
    case Bk.Term.Lab{+k}:
      name_app(k, W.Write.token(27, r), s)
    case Bk.Term.Mat{+k, +h, +m}:
      -t6 = List.append(&2, Word(8n), W.Write.name(k, W.Write.term(h, Te.term.token6(m, r))), s)
      %term_app(m, W.Write.token(28, r), s) : {t6 == W.Write.name(k, W.Write.term(h, _)) : List<&2, Word(8n)>}
      %term_app(h, Te.term.token6(m, r), s) : {t6 == W.Write.name(k, _) : List<&2, Word(8n)>}
      name_app(k, W.Write.term(h, Te.term.token6(m, r)), s)
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      -t7 = List.append(&2, Word(8n), W.Write.term(a, W.Write.term(b, Te.term.token7(T, r))), s)
      %term_app(T, W.Write.token(30, r), s) : {t7 == W.Write.term(a, W.Write.term(b, _)) : List<&2, Word(8n)>}
      %term_app(b, Te.term.token7(T, r), s) : {t7 == W.Write.term(a, _) : List<&2, Word(8n)>}
      term_app(a, W.Write.term(b, Te.term.token7(T, r)), s)
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      -t8 = List.append(&2, Word(8n), W.Write.term(e, W.Write.term(P, Te.term.token8(f, r))), s)
      %term_app(f, W.Write.token(32, r), s) : {t8 == W.Write.term(e, W.Write.term(P, _)) : List<&2, Word(8n)>}
      %term_app(P, Te.term.token8(f, r), s) : {t8 == W.Write.term(e, _) : List<&2, Word(8n)>}
      term_app(e, W.Write.term(P, Te.term.token8(f, r)), s)

def def_app(x: Bk.Def, +r: List<&2, Word(8n)>, +s: List<&2, Word(8n)>) -> {List.append(&2, Word(8n), W.Write.def(x, r), s) == W.Write.def(x, List.append(&2, Word(8n), r, s)) : List<&2, Word(8n)>}:
  match x:
    case Bk.Def{+k, +T, +v, +o}:
      +t2 = W.Write.term(v, Te.flag.token(o, r))
      -t1 = List.append(&2, Word(8n), W.Write.name(k, W.Write.term(T, t2)), s)
      %By.bool(o, x2 => {List.append(&2, Word(8n), Te.flag.token(x2, r), s) == W.Write.flag(x2, List.append(&2, Word(8n), W.Write.token(13, r), s)) : List<&2, Word(8n)>}, {==}, {==}) : {t1 == W.Write.name(k, W.Write.term(T, W.Write.term(v, _))) : List<&2, Word(8n)>}
      %term_app(v, Te.flag.token(o, r), s) : {t1 == W.Write.name(k, W.Write.term(T, _)) : List<&2, Word(8n)>}
      %term_app(T, t2, s) : {t1 == W.Write.name(k, _) : List<&2, Word(8n)>}
      name_app(k, W.Write.term(T, t2), s)

def defs_app(x: List<&2, Bk.Def>, +r: List<&2, Word(8n)>, +s: List<&2, Word(8n)>) -> {List.append(&2, Word(8n), W.Write.defs(x, r), s) == W.Write.defs(x, List.append(&2, Word(8n), r, s)) : List<&2, Word(8n)>}:
  match x:
    case Nil{}:
      {==}
    case Con{+d, +more}:
      %def_app(d, W.Write.token(12, r), s) : {List.append(&2, Word(8n), W.Write.defs(more, W.Write.def(d, W.Write.token(12, r))), s) == W.Write.defs(more, _) : List<&2, Word(8n)>}
      defs_app(more, W.Write.def(d, W.Write.token(12, r)), s)

# The commands
# ------------

def defs_book(ds: List<&2, Bk.Def>, +cs: List<&2, List<&2, Word(8n)>>) -> {L.Commands.book(Sl.Commands.defs(ds, cs), W.Write.token(11, Nil{})) == L.Commands.book(cs, W.Write.defs(ds, Nil{})) : List<&2, Word(8n)>}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +more}:
      +b = W.Write.def(d, W.Write.token(12, Nil{}))
      %defs_app(more, Nil{}, b) : {L.Commands.book(Sl.Commands.defs(more, Con{Con{Sd.Byte.from_u32(66), b}, cs}), W.Write.token(11, Nil{})) == L.Commands.book(cs, _) : List<&2, Word(8n)>}
      defs_book(more, Con{Con{Sd.Byte.from_u32(66), b}, cs})

def whole_read(+n: Sl.Sizes, +ds: List<&2, Bk.Def>) -> {Bk.Book.read(L.Commands.book(Sl.Commands.whole(n, ds), Nil{})) == Some{ds} : Maybe<List<&2, Bk.Def>>}:
  %Equal.sym(List<&2, Word(8n)>, L.Commands.book(Sl.Commands.whole(n, ds), Nil{}), W.Write.book(ds), {\{Sl.Sizes: _ => _ => _ => _ => defs_book(ds, Nil{}); \{}} : @n2: Sl.Sizes -> {L.Commands.book(Sl.Commands.whole(n2, ds), Nil{}) == W.Write.book(ds) : List<&2, Word(8n)>}}(n)) : {Bk.Book.read(_) == Some{ds} : Maybe<List<&2, Bk.Def>>}
  Wp.read_write(ds)
