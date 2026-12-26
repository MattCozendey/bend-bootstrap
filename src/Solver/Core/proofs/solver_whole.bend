import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../impl.bend as C
import ../laws.bend as L
import ../solver_laws.bend as Sl
import ../write.bend as W
import ./write.bend as Wp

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
      Equal.trans(List<&2, Word(8n)>, List.append(&2, Word(8n), W.Write.names(more, W.Write.name(k, W.Write.token(8, r))), s), W.Write.names(more, List.append(&2, Word(8n), W.Write.name(k, W.Write.token(8, r)), s)), W.Write.names(more, W.Write.name(k, W.Write.token(8, List.append(&2, Word(8n), r, s)))),
        names_app(more, W.Write.name(k, W.Write.token(8, r)), s),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => W.Write.names(more, z), List.append(&2, Word(8n), W.Write.name(k, W.Write.token(8, r)), s), W.Write.name(k, W.Write.token(8, List.append(&2, Word(8n), r, s))), name_app(k, W.Write.token(8, r), s)))

def flag_app(x: Bool, +r: List<&2, Word(8n)>, +s: List<&2, Word(8n)>) -> {List.append(&2, Word(8n), W.Write.flag(x, r), s) == W.Write.flag(x, List.append(&2, Word(8n), r, s)) : List<&2, Word(8n)>}:
  match x:
    case False{}:
      {==}
    case True{}:
      {==}

def term_app(x: Bk.Term, +r: List<&2, Word(8n)>, +s: List<&2, Word(8n)>) -> {List.append(&2, Word(8n), W.Write.term(x, r), s) == W.Write.term(x, List.append(&2, Word(8n), r, s)) : List<&2, Word(8n)>}:
  match x:
    case Bk.Term.Var{+i}:
      nat_app(i, W.Write.token(14, r), s)
    case Bk.Term.Ref{+k}:
      name_app(k, W.Write.token(15, r), s)
    case Bk.Term.Ann{+x0, +T}:
      Equal.trans(List<&2, Word(8n)>, List.append(&2, Word(8n), W.Write.term(x0, W.Write.term(T, W.Write.token(16, r))), s), W.Write.term(x0, List.append(&2, Word(8n), W.Write.term(T, W.Write.token(16, r)), s)), W.Write.term(x0, W.Write.term(T, W.Write.token(16, List.append(&2, Word(8n), r, s)))), term_app(x0, W.Write.term(T, W.Write.token(16, r)), s),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => W.Write.term(x0, z), List.append(&2, Word(8n), W.Write.term(T, W.Write.token(16, r)), s), W.Write.term(T, W.Write.token(16, List.append(&2, Word(8n), r, s))), term_app(T, W.Write.token(16, r), s)))
    case Bk.Term.Let{+q, +v, +f}:
      Equal.trans(List<&2, Word(8n)>, List.append(&2, Word(8n), W.Write.quan(q, W.Write.term(v, W.Write.term(f, W.Write.token(17, r)))), s), W.Write.quan(q, List.append(&2, Word(8n), W.Write.term(v, W.Write.term(f, W.Write.token(17, r))), s)), W.Write.quan(q, W.Write.term(v, W.Write.term(f, W.Write.token(17, List.append(&2, Word(8n), r, s))))), quan_app(q, W.Write.term(v, W.Write.term(f, W.Write.token(17, r))), s),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => W.Write.quan(q, z), List.append(&2, Word(8n), W.Write.term(v, W.Write.term(f, W.Write.token(17, r))), s), W.Write.term(v, W.Write.term(f, W.Write.token(17, List.append(&2, Word(8n), r, s)))), Equal.trans(List<&2, Word(8n)>, List.append(&2, Word(8n), W.Write.term(v, W.Write.term(f, W.Write.token(17, r))), s), W.Write.term(v, List.append(&2, Word(8n), W.Write.term(f, W.Write.token(17, r)), s)), W.Write.term(v, W.Write.term(f, W.Write.token(17, List.append(&2, Word(8n), r, s)))), term_app(v, W.Write.term(f, W.Write.token(17, r)), s),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => W.Write.term(v, z), List.append(&2, Word(8n), W.Write.term(f, W.Write.token(17, r)), s), W.Write.term(f, W.Write.token(17, List.append(&2, Word(8n), r, s))), term_app(f, W.Write.token(17, r), s)))))
    case Bk.Term.Typ{+q}:
      term_app(q, W.Write.token(18, r), s)
    case Bk.Term.Min{+a, +b}:
      Equal.trans(List<&2, Word(8n)>, List.append(&2, Word(8n), W.Write.term(a, W.Write.term(b, W.Write.token(19, r))), s), W.Write.term(a, List.append(&2, Word(8n), W.Write.term(b, W.Write.token(19, r)), s)), W.Write.term(a, W.Write.term(b, W.Write.token(19, List.append(&2, Word(8n), r, s)))), term_app(a, W.Write.term(b, W.Write.token(19, r)), s),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => W.Write.term(a, z), List.append(&2, Word(8n), W.Write.term(b, W.Write.token(19, r)), s), W.Write.term(b, W.Write.token(19, List.append(&2, Word(8n), r, s))), term_app(b, W.Write.token(19, r), s)))
    case Bk.Term.All{+q, +A, +B}:
      Equal.trans(List<&2, Word(8n)>, List.append(&2, Word(8n), W.Write.quan(q, W.Write.term(A, W.Write.term(B, W.Write.token(20, r)))), s), W.Write.quan(q, List.append(&2, Word(8n), W.Write.term(A, W.Write.term(B, W.Write.token(20, r))), s)), W.Write.quan(q, W.Write.term(A, W.Write.term(B, W.Write.token(20, List.append(&2, Word(8n), r, s))))), quan_app(q, W.Write.term(A, W.Write.term(B, W.Write.token(20, r))), s),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => W.Write.quan(q, z), List.append(&2, Word(8n), W.Write.term(A, W.Write.term(B, W.Write.token(20, r))), s), W.Write.term(A, W.Write.term(B, W.Write.token(20, List.append(&2, Word(8n), r, s)))), Equal.trans(List<&2, Word(8n)>, List.append(&2, Word(8n), W.Write.term(A, W.Write.term(B, W.Write.token(20, r))), s), W.Write.term(A, List.append(&2, Word(8n), W.Write.term(B, W.Write.token(20, r)), s)), W.Write.term(A, W.Write.term(B, W.Write.token(20, List.append(&2, Word(8n), r, s)))), term_app(A, W.Write.term(B, W.Write.token(20, r)), s),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => W.Write.term(A, z), List.append(&2, Word(8n), W.Write.term(B, W.Write.token(20, r)), s), W.Write.term(B, W.Write.token(20, List.append(&2, Word(8n), r, s))), term_app(B, W.Write.token(20, r), s)))))
    case Bk.Term.Lam{+q, +f}:
      Equal.trans(List<&2, Word(8n)>, List.append(&2, Word(8n), W.Write.quan(q, W.Write.term(f, W.Write.token(21, r))), s), W.Write.quan(q, List.append(&2, Word(8n), W.Write.term(f, W.Write.token(21, r)), s)), W.Write.quan(q, W.Write.term(f, W.Write.token(21, List.append(&2, Word(8n), r, s)))), quan_app(q, W.Write.term(f, W.Write.token(21, r)), s),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => W.Write.quan(q, z), List.append(&2, Word(8n), W.Write.term(f, W.Write.token(21, r)), s), W.Write.term(f, W.Write.token(21, List.append(&2, Word(8n), r, s))), term_app(f, W.Write.token(21, r), s)))
    case Bk.Term.App{+q, +f, +x0}:
      Equal.trans(List<&2, Word(8n)>, List.append(&2, Word(8n), W.Write.quan(q, W.Write.term(f, W.Write.term(x0, W.Write.token(22, r)))), s), W.Write.quan(q, List.append(&2, Word(8n), W.Write.term(f, W.Write.term(x0, W.Write.token(22, r))), s)), W.Write.quan(q, W.Write.term(f, W.Write.term(x0, W.Write.token(22, List.append(&2, Word(8n), r, s))))), quan_app(q, W.Write.term(f, W.Write.term(x0, W.Write.token(22, r))), s),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => W.Write.quan(q, z), List.append(&2, Word(8n), W.Write.term(f, W.Write.term(x0, W.Write.token(22, r))), s), W.Write.term(f, W.Write.term(x0, W.Write.token(22, List.append(&2, Word(8n), r, s)))), Equal.trans(List<&2, Word(8n)>, List.append(&2, Word(8n), W.Write.term(f, W.Write.term(x0, W.Write.token(22, r))), s), W.Write.term(f, List.append(&2, Word(8n), W.Write.term(x0, W.Write.token(22, r)), s)), W.Write.term(f, W.Write.term(x0, W.Write.token(22, List.append(&2, Word(8n), r, s)))), term_app(f, W.Write.term(x0, W.Write.token(22, r)), s),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => W.Write.term(f, z), List.append(&2, Word(8n), W.Write.term(x0, W.Write.token(22, r)), s), W.Write.term(x0, W.Write.token(22, List.append(&2, Word(8n), r, s))), term_app(x0, W.Write.token(22, r), s)))))
    case Bk.Term.Sig{+q, +A, +B}:
      Equal.trans(List<&2, Word(8n)>, List.append(&2, Word(8n), W.Write.quan(q, W.Write.term(A, W.Write.term(B, W.Write.token(23, r)))), s), W.Write.quan(q, List.append(&2, Word(8n), W.Write.term(A, W.Write.term(B, W.Write.token(23, r))), s)), W.Write.quan(q, W.Write.term(A, W.Write.term(B, W.Write.token(23, List.append(&2, Word(8n), r, s))))), quan_app(q, W.Write.term(A, W.Write.term(B, W.Write.token(23, r))), s),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => W.Write.quan(q, z), List.append(&2, Word(8n), W.Write.term(A, W.Write.term(B, W.Write.token(23, r))), s), W.Write.term(A, W.Write.term(B, W.Write.token(23, List.append(&2, Word(8n), r, s)))), Equal.trans(List<&2, Word(8n)>, List.append(&2, Word(8n), W.Write.term(A, W.Write.term(B, W.Write.token(23, r))), s), W.Write.term(A, List.append(&2, Word(8n), W.Write.term(B, W.Write.token(23, r)), s)), W.Write.term(A, W.Write.term(B, W.Write.token(23, List.append(&2, Word(8n), r, s)))), term_app(A, W.Write.term(B, W.Write.token(23, r)), s),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => W.Write.term(A, z), List.append(&2, Word(8n), W.Write.term(B, W.Write.token(23, r)), s), W.Write.term(B, W.Write.token(23, List.append(&2, Word(8n), r, s))), term_app(B, W.Write.token(23, r), s)))))
    case Bk.Term.Tup{+q, +a, +b}:
      Equal.trans(List<&2, Word(8n)>, List.append(&2, Word(8n), W.Write.quan(q, W.Write.term(a, W.Write.term(b, W.Write.token(24, r)))), s), W.Write.quan(q, List.append(&2, Word(8n), W.Write.term(a, W.Write.term(b, W.Write.token(24, r))), s)), W.Write.quan(q, W.Write.term(a, W.Write.term(b, W.Write.token(24, List.append(&2, Word(8n), r, s))))), quan_app(q, W.Write.term(a, W.Write.term(b, W.Write.token(24, r))), s),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => W.Write.quan(q, z), List.append(&2, Word(8n), W.Write.term(a, W.Write.term(b, W.Write.token(24, r))), s), W.Write.term(a, W.Write.term(b, W.Write.token(24, List.append(&2, Word(8n), r, s)))), Equal.trans(List<&2, Word(8n)>, List.append(&2, Word(8n), W.Write.term(a, W.Write.term(b, W.Write.token(24, r))), s), W.Write.term(a, List.append(&2, Word(8n), W.Write.term(b, W.Write.token(24, r)), s)), W.Write.term(a, W.Write.term(b, W.Write.token(24, List.append(&2, Word(8n), r, s)))), term_app(a, W.Write.term(b, W.Write.token(24, r)), s),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => W.Write.term(a, z), List.append(&2, Word(8n), W.Write.term(b, W.Write.token(24, r)), s), W.Write.term(b, W.Write.token(24, List.append(&2, Word(8n), r, s))), term_app(b, W.Write.token(24, r), s)))))
    case Bk.Term.Prj{+h}:
      term_app(h, W.Write.token(25, r), s)
    case Bk.Term.Enu{+ks}:
      names_app(ks, W.Write.token(26, r), s)
    case Bk.Term.Lab{+k}:
      name_app(k, W.Write.token(27, r), s)
    case Bk.Term.Mat{+k, +h, +m}:
      Equal.trans(List<&2, Word(8n)>, List.append(&2, Word(8n), W.Write.name(k, W.Write.term(h, W.Write.term(m, W.Write.token(28, r)))), s), W.Write.name(k, List.append(&2, Word(8n), W.Write.term(h, W.Write.term(m, W.Write.token(28, r))), s)), W.Write.name(k, W.Write.term(h, W.Write.term(m, W.Write.token(28, List.append(&2, Word(8n), r, s))))), name_app(k, W.Write.term(h, W.Write.term(m, W.Write.token(28, r))), s),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => W.Write.name(k, z), List.append(&2, Word(8n), W.Write.term(h, W.Write.term(m, W.Write.token(28, r))), s), W.Write.term(h, W.Write.term(m, W.Write.token(28, List.append(&2, Word(8n), r, s)))), Equal.trans(List<&2, Word(8n)>, List.append(&2, Word(8n), W.Write.term(h, W.Write.term(m, W.Write.token(28, r))), s), W.Write.term(h, List.append(&2, Word(8n), W.Write.term(m, W.Write.token(28, r)), s)), W.Write.term(h, W.Write.term(m, W.Write.token(28, List.append(&2, Word(8n), r, s)))), term_app(h, W.Write.term(m, W.Write.token(28, r)), s),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => W.Write.term(h, z), List.append(&2, Word(8n), W.Write.term(m, W.Write.token(28, r)), s), W.Write.term(m, W.Write.token(28, List.append(&2, Word(8n), r, s))), term_app(m, W.Write.token(28, r), s)))))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      Equal.trans(List<&2, Word(8n)>, List.append(&2, Word(8n), W.Write.term(a, W.Write.term(b, W.Write.term(T, W.Write.token(30, r)))), s), W.Write.term(a, List.append(&2, Word(8n), W.Write.term(b, W.Write.term(T, W.Write.token(30, r))), s)), W.Write.term(a, W.Write.term(b, W.Write.term(T, W.Write.token(30, List.append(&2, Word(8n), r, s))))), term_app(a, W.Write.term(b, W.Write.term(T, W.Write.token(30, r))), s),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => W.Write.term(a, z), List.append(&2, Word(8n), W.Write.term(b, W.Write.term(T, W.Write.token(30, r))), s), W.Write.term(b, W.Write.term(T, W.Write.token(30, List.append(&2, Word(8n), r, s)))), Equal.trans(List<&2, Word(8n)>, List.append(&2, Word(8n), W.Write.term(b, W.Write.term(T, W.Write.token(30, r))), s), W.Write.term(b, List.append(&2, Word(8n), W.Write.term(T, W.Write.token(30, r)), s)), W.Write.term(b, W.Write.term(T, W.Write.token(30, List.append(&2, Word(8n), r, s)))), term_app(b, W.Write.term(T, W.Write.token(30, r)), s),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => W.Write.term(b, z), List.append(&2, Word(8n), W.Write.term(T, W.Write.token(30, r)), s), W.Write.term(T, W.Write.token(30, List.append(&2, Word(8n), r, s))), term_app(T, W.Write.token(30, r), s)))))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      Equal.trans(List<&2, Word(8n)>, List.append(&2, Word(8n), W.Write.term(e, W.Write.term(P, W.Write.term(f, W.Write.token(32, r)))), s), W.Write.term(e, List.append(&2, Word(8n), W.Write.term(P, W.Write.term(f, W.Write.token(32, r))), s)), W.Write.term(e, W.Write.term(P, W.Write.term(f, W.Write.token(32, List.append(&2, Word(8n), r, s))))), term_app(e, W.Write.term(P, W.Write.term(f, W.Write.token(32, r))), s),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => W.Write.term(e, z), List.append(&2, Word(8n), W.Write.term(P, W.Write.term(f, W.Write.token(32, r))), s), W.Write.term(P, W.Write.term(f, W.Write.token(32, List.append(&2, Word(8n), r, s)))), Equal.trans(List<&2, Word(8n)>, List.append(&2, Word(8n), W.Write.term(P, W.Write.term(f, W.Write.token(32, r))), s), W.Write.term(P, List.append(&2, Word(8n), W.Write.term(f, W.Write.token(32, r)), s)), W.Write.term(P, W.Write.term(f, W.Write.token(32, List.append(&2, Word(8n), r, s)))), term_app(P, W.Write.term(f, W.Write.token(32, r)), s),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => W.Write.term(P, z), List.append(&2, Word(8n), W.Write.term(f, W.Write.token(32, r)), s), W.Write.term(f, W.Write.token(32, List.append(&2, Word(8n), r, s))), term_app(f, W.Write.token(32, r), s)))))

def def_app(x: Bk.Def, +r: List<&2, Word(8n)>, +s: List<&2, Word(8n)>) -> {List.append(&2, Word(8n), W.Write.def(x, r), s) == W.Write.def(x, List.append(&2, Word(8n), r, s)) : List<&2, Word(8n)>}:
  match x:
    case Bk.Def{+k, +T, +v, +o}:
      Equal.trans(List<&2, Word(8n)>, List.append(&2, Word(8n), W.Write.name(k, W.Write.term(T, W.Write.term(v, W.Write.flag(o, W.Write.token(13, r))))), s), W.Write.name(k, List.append(&2, Word(8n), W.Write.term(T, W.Write.term(v, W.Write.flag(o, W.Write.token(13, r)))), s)), W.Write.name(k, W.Write.term(T, W.Write.term(v, W.Write.flag(o, W.Write.token(13, List.append(&2, Word(8n), r, s)))))), name_app(k, W.Write.term(T, W.Write.term(v, W.Write.flag(o, W.Write.token(13, r)))), s),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => W.Write.name(k, z), List.append(&2, Word(8n), W.Write.term(T, W.Write.term(v, W.Write.flag(o, W.Write.token(13, r)))), s), W.Write.term(T, W.Write.term(v, W.Write.flag(o, W.Write.token(13, List.append(&2, Word(8n), r, s))))), Equal.trans(List<&2, Word(8n)>, List.append(&2, Word(8n), W.Write.term(T, W.Write.term(v, W.Write.flag(o, W.Write.token(13, r)))), s), W.Write.term(T, List.append(&2, Word(8n), W.Write.term(v, W.Write.flag(o, W.Write.token(13, r))), s)), W.Write.term(T, W.Write.term(v, W.Write.flag(o, W.Write.token(13, List.append(&2, Word(8n), r, s))))), term_app(T, W.Write.term(v, W.Write.flag(o, W.Write.token(13, r))), s),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => W.Write.term(T, z), List.append(&2, Word(8n), W.Write.term(v, W.Write.flag(o, W.Write.token(13, r))), s), W.Write.term(v, W.Write.flag(o, W.Write.token(13, List.append(&2, Word(8n), r, s)))), Equal.trans(List<&2, Word(8n)>, List.append(&2, Word(8n), W.Write.term(v, W.Write.flag(o, W.Write.token(13, r))), s), W.Write.term(v, List.append(&2, Word(8n), W.Write.flag(o, W.Write.token(13, r)), s)), W.Write.term(v, W.Write.flag(o, W.Write.token(13, List.append(&2, Word(8n), r, s)))), term_app(v, W.Write.flag(o, W.Write.token(13, r)), s),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => W.Write.term(v, z), List.append(&2, Word(8n), W.Write.flag(o, W.Write.token(13, r)), s), W.Write.flag(o, W.Write.token(13, List.append(&2, Word(8n), r, s))), flag_app(o, W.Write.token(13, r), s)))))))

def defs_app(x: List<&2, Bk.Def>, +r: List<&2, Word(8n)>, +s: List<&2, Word(8n)>) -> {List.append(&2, Word(8n), W.Write.defs(x, r), s) == W.Write.defs(x, List.append(&2, Word(8n), r, s)) : List<&2, Word(8n)>}:
  match x:
    case Nil{}:
      {==}
    case Con{+d, +more}:
      Equal.trans(List<&2, Word(8n)>, List.append(&2, Word(8n), W.Write.defs(more, W.Write.def(d, W.Write.token(12, r))), s), W.Write.defs(more, List.append(&2, Word(8n), W.Write.def(d, W.Write.token(12, r)), s)), W.Write.defs(more, W.Write.def(d, W.Write.token(12, List.append(&2, Word(8n), r, s)))),
        defs_app(more, W.Write.def(d, W.Write.token(12, r)), s),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => W.Write.defs(more, z), List.append(&2, Word(8n), W.Write.def(d, W.Write.token(12, r)), s), W.Write.def(d, W.Write.token(12, List.append(&2, Word(8n), r, s))), def_app(d, W.Write.token(12, r), s)))

# The commands
# ------------

def defs_book(ds: List<&2, Bk.Def>, +cs: List<&2, List<&2, Word(8n)>>) -> {L.Commands.book(Sl.Commands.defs(ds, cs), W.Write.token(11, Nil{})) == L.Commands.book(cs, W.Write.defs(ds, Nil{})) : List<&2, Word(8n)>}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +more}:
      +b = W.Write.def(d, W.Write.token(12, Nil{}))
      Equal.trans(List<&2, Word(8n)>, L.Commands.book(Sl.Commands.defs(more, Con{Con{Sd.Byte.from_u32(66), b}, cs}), W.Write.token(11, Nil{})), L.Commands.book(cs, List.append(&2, Word(8n), W.Write.defs(more, Nil{}), b)), L.Commands.book(cs, W.Write.defs(more, b)),
        defs_book(more, Con{Con{Sd.Byte.from_u32(66), b}, cs}),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => L.Commands.book(cs, z), List.append(&2, Word(8n), W.Write.defs(more, Nil{}), b), W.Write.defs(more, b), defs_app(more, Nil{}, b)))

def whole_book(n: Sl.Sizes, +ds: List<&2, Bk.Def>) -> {L.Commands.book(Sl.Commands.whole(n, ds), Nil{}) == W.Write.book(ds) : List<&2, Word(8n)>}:
  match n:
    case Sl.Sizes{a, b, c, d}:
      defs_book(ds, Nil{})

def whole_read(+n: Sl.Sizes, +ds: List<&2, Bk.Def>) -> {Bk.Book.read(L.Commands.book(Sl.Commands.whole(n, ds), Nil{})) == Some{ds} : Maybe<List<&2, Bk.Def>>}:
  %Equal.sym(List<&2, Word(8n)>, L.Commands.book(Sl.Commands.whole(n, ds), Nil{}), W.Write.book(ds), whole_book(n, ds)) : {Bk.Book.read(_) == Some{ds} : Maybe<List<&2, Bk.Def>>}
  Wp.read_write(ds)
