# Facts: the book that the writer writes is the one that the reader reads
# =====================================================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../impl.bend as F

def St() -> Data:
  List<&2, Bk.Item>

def nil(-T: Data, xs: List<&2, T>) -> {List.append(&2, T, xs, Nil{}) == xs : List<&2, T>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %nil(T, rest) : {Con{x, List.append(&2, T, rest, Nil{})} == Con{x, _} : List<&2, T>}
      {==}

def zero(n: Nat) -> {Nat.add(n, 0n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      %zero(p) : {1n+Nat.add(p, 0n) == 1n+_ : Nat}
      {==}

# After the bytes of a part the reader has the part on its stack
# --------------------------------------------------------------

def quan(q: Bk.Quan, -r: List<&2, Word(8n)>, -st: St()) -> {Bk.Book.read.go(F.Quan.put(q, r), Some{st}) == Bk.Book.read.go(r, Some{Con{Bk.Item.quan{q}, st}}) : Maybe<List<&2, Bk.Def>>}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def succs(n: Nat, +r: List<&2, Word(8n)>, +st: St(), +m: Nat) -> {Bk.Book.read.go(F.Nat.succs(n, r), Some{Con{Bk.Item.nat{m}, st}}) == Bk.Book.read.go(r, Some{Con{Bk.Item.nat{Nat.add(n, m)}, st}}) : Maybe<List<&2, Bk.Def>>}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      succs(p, F.Tag.put(4, r), st, m)

def nat(+n: Nat, +r: List<&2, Word(8n)>, +st: St()) -> {Bk.Book.read.go(F.Nat.put(n, r), Some{st}) == Bk.Book.read.go(r, Some{Con{Bk.Item.nat{n}, st}}) : Maybe<List<&2, Bk.Def>>}:
  %zero(n) : {Bk.Book.read.go(F.Nat.put(n, r), Some{st}) == Bk.Book.read.go(r, Some{Con{Bk.Item.nat{_}, st}}) : Maybe<List<&2, Bk.Def>>}
  succs(n, r, st, 0n)

def bytes(k: List<&2, Word(8n)>, +r: List<&2, Word(8n)>, +st: St(), +j: List<&2, Word(8n)>) -> {Bk.Book.read.go(F.Name.bytes(k, r), Some{Con{Bk.Item.name{j}, st}}) == Bk.Book.read.go(r, Some{Con{Bk.Item.name{List.append(&2, Word(8n), k, j)}, st}}) : Maybe<List<&2, Bk.Def>>}:
  match k:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      bytes(rest, Con{Sd.Byte.from_u32(6), Con{b, r}}, st, j)

def name(+k: List<&2, Word(8n)>, +r: List<&2, Word(8n)>, +st: St()) -> {Bk.Book.read.go(F.Name.put(k, r), Some{st}) == Bk.Book.read.go(r, Some{Con{Bk.Item.name{k}, st}}) : Maybe<List<&2, Bk.Def>>}:
  %nil(Word(8n), k) : {Bk.Book.read.go(F.Name.put(k, r), Some{st}) == Bk.Book.read.go(r, Some{Con{Bk.Item.name{_}, st}}) : Maybe<List<&2, Bk.Def>>}
  bytes(k, r, st, Nil{})

def cons(ks: List<&2, List<&2, Word(8n)>>, +r: List<&2, Word(8n)>, +st: St(), +js: List<&2, List<&2, Word(8n)>>) -> {Bk.Book.read.go(F.Names.cons(ks, r), Some{Con{Bk.Item.names{js}, st}}) == Bk.Book.read.go(r, Some{Con{Bk.Item.names{List.append(&2, List<&2, Word(8n)>, ks, js)}, st}}) : Maybe<List<&2, Bk.Def>>}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      Equal.trans(Maybe<List<&2, Bk.Def>>, Bk.Book.read.go(F.Names.cons(rest, F.Name.put(k, F.Tag.put(8, r))), Some{Con{Bk.Item.names{js}, st}}), Bk.Book.read.go(F.Name.put(k, F.Tag.put(8, r)), Some{Con{Bk.Item.names{List.append(&2, List<&2, Word(8n)>, rest, js)}, st}}), Bk.Book.read.go(r, Some{Con{Bk.Item.names{Con{k, List.append(&2, List<&2, Word(8n)>, rest, js)}}, st}}),
        cons(rest, F.Name.put(k, F.Tag.put(8, r)), st, js),
        name(k, F.Tag.put(8, r), Con{Bk.Item.names{List.append(&2, List<&2, Word(8n)>, rest, js)}, st}))

def names(+ks: List<&2, List<&2, Word(8n)>>, +r: List<&2, Word(8n)>, +st: St()) -> {Bk.Book.read.go(F.Names.put(ks, r), Some{st}) == Bk.Book.read.go(r, Some{Con{Bk.Item.names{ks}, st}}) : Maybe<List<&2, Bk.Def>>}:
  %nil(List<&2, Word(8n)>, ks) : {Bk.Book.read.go(F.Names.put(ks, r), Some{st}) == Bk.Book.read.go(r, Some{Con{Bk.Item.names{_}, st}}) : Maybe<List<&2, Bk.Def>>}
  cons(ks, r, st, Nil{})

def term(t: Bk.Term, +r: List<&2, Word(8n)>, +st: St()) -> {Bk.Book.read.go(F.Term.put(t, r), Some{st}) == Bk.Book.read.go(r, Some{Con{Bk.Item.term{t}, st}}) : Maybe<List<&2, Bk.Def>>}:
  match t:
    case Bk.Term.Var{+i}:
      nat(i, F.Tag.put(14, r), st)
    case Bk.Term.Ref{+k}:
      name(k, F.Tag.put(15, r), st)
    case Bk.Term.Ann{+x, +T}:
      Equal.trans(Maybe<List<&2, Bk.Def>>, Bk.Book.read.go(F.Term.put(x, F.Term.put(T, F.Tag.put(16, r))), Some{st}), Bk.Book.read.go(F.Term.put(T, F.Tag.put(16, r)), Some{Con{Bk.Item.term{x}, st}}), Bk.Book.read.go(r, Some{Con{Bk.Item.term{Bk.Term.Ann{x, T}}, st}}),
        term(x, F.Term.put(T, F.Tag.put(16, r)), st),
        term(T, F.Tag.put(16, r), Con{Bk.Item.term{x}, st}))
    case Bk.Term.Let{+q, +v, +f}:
      Equal.trans(Maybe<List<&2, Bk.Def>>, Bk.Book.read.go(F.Quan.put(q, F.Term.put(v, F.Term.put(f, F.Tag.put(17, r)))), Some{st}), Bk.Book.read.go(F.Term.put(v, F.Term.put(f, F.Tag.put(17, r))), Some{Con{Bk.Item.quan{q}, st}}), Bk.Book.read.go(r, Some{Con{Bk.Item.term{Bk.Term.Let{q, v, f}}, st}}),
        quan(q, F.Term.put(v, F.Term.put(f, F.Tag.put(17, r))), st),
        Equal.trans(Maybe<List<&2, Bk.Def>>, Bk.Book.read.go(F.Term.put(v, F.Term.put(f, F.Tag.put(17, r))), Some{Con{Bk.Item.quan{q}, st}}), Bk.Book.read.go(F.Term.put(f, F.Tag.put(17, r)), Some{Con{Bk.Item.term{v}, Con{Bk.Item.quan{q}, st}}}), Bk.Book.read.go(r, Some{Con{Bk.Item.term{Bk.Term.Let{q, v, f}}, st}}),
          term(v, F.Term.put(f, F.Tag.put(17, r)), Con{Bk.Item.quan{q}, st}),
          term(f, F.Tag.put(17, r), Con{Bk.Item.term{v}, Con{Bk.Item.quan{q}, st}})))
    case Bk.Term.Typ{+q}:
      term(q, F.Tag.put(18, r), st)
    case Bk.Term.Min{+a, +b}:
      Equal.trans(Maybe<List<&2, Bk.Def>>, Bk.Book.read.go(F.Term.put(a, F.Term.put(b, F.Tag.put(19, r))), Some{st}), Bk.Book.read.go(F.Term.put(b, F.Tag.put(19, r)), Some{Con{Bk.Item.term{a}, st}}), Bk.Book.read.go(r, Some{Con{Bk.Item.term{Bk.Term.Min{a, b}}, st}}),
        term(a, F.Term.put(b, F.Tag.put(19, r)), st),
        term(b, F.Tag.put(19, r), Con{Bk.Item.term{a}, st}))
    case Bk.Term.All{+q, +A, +B}:
      Equal.trans(Maybe<List<&2, Bk.Def>>, Bk.Book.read.go(F.Quan.put(q, F.Term.put(A, F.Term.put(B, F.Tag.put(20, r)))), Some{st}), Bk.Book.read.go(F.Term.put(A, F.Term.put(B, F.Tag.put(20, r))), Some{Con{Bk.Item.quan{q}, st}}), Bk.Book.read.go(r, Some{Con{Bk.Item.term{Bk.Term.All{q, A, B}}, st}}),
        quan(q, F.Term.put(A, F.Term.put(B, F.Tag.put(20, r))), st),
        Equal.trans(Maybe<List<&2, Bk.Def>>, Bk.Book.read.go(F.Term.put(A, F.Term.put(B, F.Tag.put(20, r))), Some{Con{Bk.Item.quan{q}, st}}), Bk.Book.read.go(F.Term.put(B, F.Tag.put(20, r)), Some{Con{Bk.Item.term{A}, Con{Bk.Item.quan{q}, st}}}), Bk.Book.read.go(r, Some{Con{Bk.Item.term{Bk.Term.All{q, A, B}}, st}}),
          term(A, F.Term.put(B, F.Tag.put(20, r)), Con{Bk.Item.quan{q}, st}),
          term(B, F.Tag.put(20, r), Con{Bk.Item.term{A}, Con{Bk.Item.quan{q}, st}})))
    case Bk.Term.Lam{+q, +f}:
      Equal.trans(Maybe<List<&2, Bk.Def>>, Bk.Book.read.go(F.Quan.put(q, F.Term.put(f, F.Tag.put(21, r))), Some{st}), Bk.Book.read.go(F.Term.put(f, F.Tag.put(21, r)), Some{Con{Bk.Item.quan{q}, st}}), Bk.Book.read.go(r, Some{Con{Bk.Item.term{Bk.Term.Lam{q, f}}, st}}),
        quan(q, F.Term.put(f, F.Tag.put(21, r)), st),
        term(f, F.Tag.put(21, r), Con{Bk.Item.quan{q}, st}))
    case Bk.Term.App{+q, +f, +x}:
      Equal.trans(Maybe<List<&2, Bk.Def>>, Bk.Book.read.go(F.Quan.put(q, F.Term.put(f, F.Term.put(x, F.Tag.put(22, r)))), Some{st}), Bk.Book.read.go(F.Term.put(f, F.Term.put(x, F.Tag.put(22, r))), Some{Con{Bk.Item.quan{q}, st}}), Bk.Book.read.go(r, Some{Con{Bk.Item.term{Bk.Term.App{q, f, x}}, st}}),
        quan(q, F.Term.put(f, F.Term.put(x, F.Tag.put(22, r))), st),
        Equal.trans(Maybe<List<&2, Bk.Def>>, Bk.Book.read.go(F.Term.put(f, F.Term.put(x, F.Tag.put(22, r))), Some{Con{Bk.Item.quan{q}, st}}), Bk.Book.read.go(F.Term.put(x, F.Tag.put(22, r)), Some{Con{Bk.Item.term{f}, Con{Bk.Item.quan{q}, st}}}), Bk.Book.read.go(r, Some{Con{Bk.Item.term{Bk.Term.App{q, f, x}}, st}}),
          term(f, F.Term.put(x, F.Tag.put(22, r)), Con{Bk.Item.quan{q}, st}),
          term(x, F.Tag.put(22, r), Con{Bk.Item.term{f}, Con{Bk.Item.quan{q}, st}})))
    case Bk.Term.Sig{+q, +A, +B}:
      Equal.trans(Maybe<List<&2, Bk.Def>>, Bk.Book.read.go(F.Quan.put(q, F.Term.put(A, F.Term.put(B, F.Tag.put(23, r)))), Some{st}), Bk.Book.read.go(F.Term.put(A, F.Term.put(B, F.Tag.put(23, r))), Some{Con{Bk.Item.quan{q}, st}}), Bk.Book.read.go(r, Some{Con{Bk.Item.term{Bk.Term.Sig{q, A, B}}, st}}),
        quan(q, F.Term.put(A, F.Term.put(B, F.Tag.put(23, r))), st),
        Equal.trans(Maybe<List<&2, Bk.Def>>, Bk.Book.read.go(F.Term.put(A, F.Term.put(B, F.Tag.put(23, r))), Some{Con{Bk.Item.quan{q}, st}}), Bk.Book.read.go(F.Term.put(B, F.Tag.put(23, r)), Some{Con{Bk.Item.term{A}, Con{Bk.Item.quan{q}, st}}}), Bk.Book.read.go(r, Some{Con{Bk.Item.term{Bk.Term.Sig{q, A, B}}, st}}),
          term(A, F.Term.put(B, F.Tag.put(23, r)), Con{Bk.Item.quan{q}, st}),
          term(B, F.Tag.put(23, r), Con{Bk.Item.term{A}, Con{Bk.Item.quan{q}, st}})))
    case Bk.Term.Tup{+q, +a, +b}:
      Equal.trans(Maybe<List<&2, Bk.Def>>, Bk.Book.read.go(F.Quan.put(q, F.Term.put(a, F.Term.put(b, F.Tag.put(24, r)))), Some{st}), Bk.Book.read.go(F.Term.put(a, F.Term.put(b, F.Tag.put(24, r))), Some{Con{Bk.Item.quan{q}, st}}), Bk.Book.read.go(r, Some{Con{Bk.Item.term{Bk.Term.Tup{q, a, b}}, st}}),
        quan(q, F.Term.put(a, F.Term.put(b, F.Tag.put(24, r))), st),
        Equal.trans(Maybe<List<&2, Bk.Def>>, Bk.Book.read.go(F.Term.put(a, F.Term.put(b, F.Tag.put(24, r))), Some{Con{Bk.Item.quan{q}, st}}), Bk.Book.read.go(F.Term.put(b, F.Tag.put(24, r)), Some{Con{Bk.Item.term{a}, Con{Bk.Item.quan{q}, st}}}), Bk.Book.read.go(r, Some{Con{Bk.Item.term{Bk.Term.Tup{q, a, b}}, st}}),
          term(a, F.Term.put(b, F.Tag.put(24, r)), Con{Bk.Item.quan{q}, st}),
          term(b, F.Tag.put(24, r), Con{Bk.Item.term{a}, Con{Bk.Item.quan{q}, st}})))
    case Bk.Term.Prj{+h}:
      term(h, F.Tag.put(25, r), st)
    case Bk.Term.Enu{+ks}:
      names(ks, F.Tag.put(26, r), st)
    case Bk.Term.Lab{+k}:
      name(k, F.Tag.put(27, r), st)
    case Bk.Term.Mat{+k, +h, +m}:
      Equal.trans(Maybe<List<&2, Bk.Def>>, Bk.Book.read.go(F.Name.put(k, F.Term.put(h, F.Term.put(m, F.Tag.put(28, r)))), Some{st}), Bk.Book.read.go(F.Term.put(h, F.Term.put(m, F.Tag.put(28, r))), Some{Con{Bk.Item.name{k}, st}}), Bk.Book.read.go(r, Some{Con{Bk.Item.term{Bk.Term.Mat{k, h, m}}, st}}),
        name(k, F.Term.put(h, F.Term.put(m, F.Tag.put(28, r))), st),
        Equal.trans(Maybe<List<&2, Bk.Def>>, Bk.Book.read.go(F.Term.put(h, F.Term.put(m, F.Tag.put(28, r))), Some{Con{Bk.Item.name{k}, st}}), Bk.Book.read.go(F.Term.put(m, F.Tag.put(28, r)), Some{Con{Bk.Item.term{h}, Con{Bk.Item.name{k}, st}}}), Bk.Book.read.go(r, Some{Con{Bk.Item.term{Bk.Term.Mat{k, h, m}}, st}}),
          term(h, F.Term.put(m, F.Tag.put(28, r)), Con{Bk.Item.name{k}, st}),
          term(m, F.Tag.put(28, r), Con{Bk.Item.term{h}, Con{Bk.Item.name{k}, st}})))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      Equal.trans(Maybe<List<&2, Bk.Def>>, Bk.Book.read.go(F.Term.put(a, F.Term.put(b, F.Term.put(T, F.Tag.put(30, r)))), Some{st}), Bk.Book.read.go(F.Term.put(b, F.Term.put(T, F.Tag.put(30, r))), Some{Con{Bk.Item.term{a}, st}}), Bk.Book.read.go(r, Some{Con{Bk.Item.term{Bk.Term.Eql{a, b, T}}, st}}),
        term(a, F.Term.put(b, F.Term.put(T, F.Tag.put(30, r))), st),
        Equal.trans(Maybe<List<&2, Bk.Def>>, Bk.Book.read.go(F.Term.put(b, F.Term.put(T, F.Tag.put(30, r))), Some{Con{Bk.Item.term{a}, st}}), Bk.Book.read.go(F.Term.put(T, F.Tag.put(30, r)), Some{Con{Bk.Item.term{b}, Con{Bk.Item.term{a}, st}}}), Bk.Book.read.go(r, Some{Con{Bk.Item.term{Bk.Term.Eql{a, b, T}}, st}}),
          term(b, F.Term.put(T, F.Tag.put(30, r)), Con{Bk.Item.term{a}, st}),
          term(T, F.Tag.put(30, r), Con{Bk.Item.term{b}, Con{Bk.Item.term{a}, st}})))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      Equal.trans(Maybe<List<&2, Bk.Def>>, Bk.Book.read.go(F.Term.put(e, F.Term.put(P, F.Term.put(f, F.Tag.put(32, r)))), Some{st}), Bk.Book.read.go(F.Term.put(P, F.Term.put(f, F.Tag.put(32, r))), Some{Con{Bk.Item.term{e}, st}}), Bk.Book.read.go(r, Some{Con{Bk.Item.term{Bk.Term.Rwt{e, P, f}}, st}}),
        term(e, F.Term.put(P, F.Term.put(f, F.Tag.put(32, r))), st),
        Equal.trans(Maybe<List<&2, Bk.Def>>, Bk.Book.read.go(F.Term.put(P, F.Term.put(f, F.Tag.put(32, r))), Some{Con{Bk.Item.term{e}, st}}), Bk.Book.read.go(F.Term.put(f, F.Tag.put(32, r)), Some{Con{Bk.Item.term{P}, Con{Bk.Item.term{e}, st}}}), Bk.Book.read.go(r, Some{Con{Bk.Item.term{Bk.Term.Rwt{e, P, f}}, st}}),
          term(P, F.Term.put(f, F.Tag.put(32, r)), Con{Bk.Item.term{e}, st}),
          term(f, F.Tag.put(32, r), Con{Bk.Item.term{P}, Con{Bk.Item.term{e}, st}})))

def bool(b: Bool, -r: List<&2, Word(8n)>, -st: St()) -> {Bk.Book.read.go(F.Bool.put(b, r), Some{st}) == Bk.Book.read.go(r, Some{Con{Bk.Item.bool{b}, st}}) : Maybe<List<&2, Bk.Def>>}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

# a def, and the token that puts it before the defs of the stack
def one(d: Bk.Def, +r: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>) -> {Bk.Book.read.go(F.Def.put(d, F.Tag.put(12, r)), Some{Con{Bk.Item.defs{ds}, Nil{}}}) == Bk.Book.read.go(r, Some{Con{Bk.Item.defs{Con{d, ds}}, Nil{}}}) : Maybe<List<&2, Bk.Def>>}:
  match d:
    case Bk.Def{+k, +T, +v, +o}:
      Equal.trans(Maybe<List<&2, Bk.Def>>, Bk.Book.read.go(F.Name.put(k, F.Term.put(T, F.Term.put(v, F.Bool.put(o, F.Tag.put(13, F.Tag.put(12, r)))))), Some{Con{Bk.Item.defs{ds}, Nil{}}}), Bk.Book.read.go(F.Term.put(T, F.Term.put(v, F.Bool.put(o, F.Tag.put(13, F.Tag.put(12, r))))), Some{Con{Bk.Item.name{k}, Con{Bk.Item.defs{ds}, Nil{}}}}), Bk.Book.read.go(r, Some{Con{Bk.Item.defs{Con{Bk.Def{k, T, v, o}, ds}}, Nil{}}}),
        name(k, F.Term.put(T, F.Term.put(v, F.Bool.put(o, F.Tag.put(13, F.Tag.put(12, r))))), Con{Bk.Item.defs{ds}, Nil{}}),
        Equal.trans(Maybe<List<&2, Bk.Def>>, Bk.Book.read.go(F.Term.put(T, F.Term.put(v, F.Bool.put(o, F.Tag.put(13, F.Tag.put(12, r))))), Some{Con{Bk.Item.name{k}, Con{Bk.Item.defs{ds}, Nil{}}}}), Bk.Book.read.go(F.Term.put(v, F.Bool.put(o, F.Tag.put(13, F.Tag.put(12, r)))), Some{Con{Bk.Item.term{T}, Con{Bk.Item.name{k}, Con{Bk.Item.defs{ds}, Nil{}}}}}), Bk.Book.read.go(r, Some{Con{Bk.Item.defs{Con{Bk.Def{k, T, v, o}, ds}}, Nil{}}}),
          term(T, F.Term.put(v, F.Bool.put(o, F.Tag.put(13, F.Tag.put(12, r)))), Con{Bk.Item.name{k}, Con{Bk.Item.defs{ds}, Nil{}}}),
          Equal.trans(Maybe<List<&2, Bk.Def>>, Bk.Book.read.go(F.Term.put(v, F.Bool.put(o, F.Tag.put(13, F.Tag.put(12, r)))), Some{Con{Bk.Item.term{T}, Con{Bk.Item.name{k}, Con{Bk.Item.defs{ds}, Nil{}}}}}), Bk.Book.read.go(F.Bool.put(o, F.Tag.put(13, F.Tag.put(12, r))), Some{Con{Bk.Item.term{v}, Con{Bk.Item.term{T}, Con{Bk.Item.name{k}, Con{Bk.Item.defs{ds}, Nil{}}}}}}), Bk.Book.read.go(r, Some{Con{Bk.Item.defs{Con{Bk.Def{k, T, v, o}, ds}}, Nil{}}}),
            term(v, F.Bool.put(o, F.Tag.put(13, F.Tag.put(12, r))), Con{Bk.Item.term{T}, Con{Bk.Item.name{k}, Con{Bk.Item.defs{ds}, Nil{}}}}),
            bool(o, F.Tag.put(13, F.Tag.put(12, r)), Con{Bk.Item.term{v}, Con{Bk.Item.term{T}, Con{Bk.Item.name{k}, Con{Bk.Item.defs{ds}, Nil{}}}}}))))

def defs(ds: List<&2, Bk.Def>, +r: List<&2, Word(8n)>, +es: List<&2, Bk.Def>) -> {Bk.Book.read.go(F.Defs.cons(ds, r), Some{Con{Bk.Item.defs{es}, Nil{}}}) == Bk.Book.read.go(r, Some{Con{Bk.Item.defs{List.append(&2, Bk.Def, ds, es)}, Nil{}}}) : Maybe<List<&2, Bk.Def>>}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      Equal.trans(Maybe<List<&2, Bk.Def>>, Bk.Book.read.go(F.Defs.cons(rest, F.Def.put(d, F.Tag.put(12, r))), Some{Con{Bk.Item.defs{es}, Nil{}}}), Bk.Book.read.go(F.Def.put(d, F.Tag.put(12, r)), Some{Con{Bk.Item.defs{List.append(&2, Bk.Def, rest, es)}, Nil{}}}), Bk.Book.read.go(r, Some{Con{Bk.Item.defs{Con{d, List.append(&2, Bk.Def, rest, es)}}, Nil{}}}),
        defs(rest, F.Def.put(d, F.Tag.put(12, r)), es),
        one(d, r, List.append(&2, Bk.Def, rest, es)))

# FACT
def read_write(+ds: List<&2, Bk.Def>) -> {Bk.Book.read(F.Book.write(ds)) == Some{ds} : Maybe<List<&2, Bk.Def>>}:
  %nil(Bk.Def, ds) : {Bk.Book.read(F.Book.write(ds)) == Some{_} : Maybe<List<&2, Bk.Def>>}
  defs(ds, Nil{}, Nil{})
