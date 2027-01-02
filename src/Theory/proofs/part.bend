import Base
import ../../Book/impl.bend as Bk
import ../../Shared/proofs/kit.bend as K
import ../../Solver/spec.bend as D
import ../impl.bend as Th
import ./part_book.bend as Pb

# A part in which each def is good
# ================================
#
# The defs of the part are typed in the part (Typeds, which a solver's proof makes at the book
# D.Defs.keep(ds, ks)), and live in the book (LivesIn).

# The defs from an index on
# -------------------------

def drop(ds: List<&2, Bk.Def>, i: Nat) -> List<&2, Bk.Def>:
  match ds i:
    case ds 0n:
      ds
    case Nil{} 1n+_:
      ds
    case Con{_, rest} 1n+j:
      drop(rest, j)

def drop_zero(ds: List<&2, Bk.Def>) -> {drop(ds, 0n) == ds : List<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def rank_zero(ds: List<&2, Bk.Def>, -ks: List<&2, Pb.Name()>) -> {Pb.rank(ds, 0n, ks) == 0n : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{_, _, _, _}, _}:
      {==}

def head_name(ds: List<&2, Bk.Def>, k: Pb.Name()) -> Pb.Name():
  match ds:
    case Nil{}:
      k
    case Con{Bk.Def{n, _, _, _}, _}:
      n

def tail(ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      ds
    case Con{_, rest}:
      rest

def is_con(ds: List<&2, Bk.Def>) -> Bool:
  match ds:
    case Nil{}:
      False{}
    case Con{_, _}:
      True{}

def no_con(-P: Type, -d: Bk.Def, -r: List<&2, Bk.Def>, e: {Nil{} == Con{d, r} : List<&2, Bk.Def>}) -> P:
  K.ff(P, Equal.cong(List<&2, Bk.Def>, Bool, x => is_con(x), Nil{}, Con{d, r}, e))

def drop_next(ds: List<&2, Bk.Def>, i: Nat, -d: Bk.Def, -r: List<&2, Bk.Def>, e: {drop(ds, i) == Con{d, r} : List<&2, Bk.Def>}) -> {drop(ds, 1n+i) == r : List<&2, Bk.Def>}:
  match ds i:
    case Nil{} 0n:
      no_con({ds == r : List<&2, Bk.Def>}, d, r, e)
    case Nil{} 1n+_:
      no_con({ds == r : List<&2, Bk.Def>}, d, r, e)
    case Con{+d1, +rest} 0n:
      Equal.trans(List<&2, Bk.Def>, drop(rest, 0n), rest, r, drop_zero(rest), Equal.cong(List<&2, Bk.Def>, List<&2, Bk.Def>, x => tail(x), ds, Con{d, r}, e))
    case Con{_, rest} 1n+j:
      drop_next(rest, j, d, r, e)

def kept_drop(ds: List<&2, Bk.Def>, i: Nat, +ks: List<&2, Pb.Name()>, +n: Pb.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, -r: List<&2, Bk.Def>, e: {drop(ds, i) == Con{Bk.Def{n, T, v, o}, r} : List<&2, Bk.Def>}) -> {Pb.kept(ds, i, ks) == Th.Names.has(ks, n) : Bool}:
  match ds i:
    case Nil{} 0n:
      no_con({False{} == Th.Names.has(ks, n) : Bool}, Bk.Def{n, T, v, o}, r, e)
    case Nil{} 1n+_:
      no_con({False{} == Th.Names.has(ks, n) : Bool}, Bk.Def{n, T, v, o}, r, e)
    case Con{Bk.Def{+n1, +T1, +v1, +o1}, +rest} 0n:
      Equal.cong(List<&2, Bk.Def>, Bool, x => Th.Names.has(ks, head_name(x, n)), ds, Con{Bk.Def{n, T, v, o}, r}, e)
    case Con{Bk.Def{_, _, _, _}, rest} 1n+j:
      kept_drop(rest, j, ks, n, T, v, o, r, e)

def rank_if(b: Bool, -m: Nat, -n: Nat, c: Bool, e: {m == Pb.rank.if(c, n) : Nat}) -> {Pb.rank.if(b, m) == Pb.rank.if(c, Pb.rank.if(b, n)) : Nat}:
  match b c:
    case True{} True{}:
      Equal.cong(Nat, Nat, x => 1n+x, m, 1n+n, e)
    case True{} False{}:
      Equal.cong(Nat, Nat, x => 1n+x, m, n, e)
    case False{} True{}:
      e
    case False{} False{}:
      e

def rank_drop(ds: List<&2, Bk.Def>, i: Nat, +ks: List<&2, Pb.Name()>, +n: Pb.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, -r: List<&2, Bk.Def>, e: {drop(ds, i) == Con{Bk.Def{n, T, v, o}, r} : List<&2, Bk.Def>})
  -> {Pb.rank(ds, 1n+i, ks) == Pb.rank.if(Th.Names.has(ks, n), Pb.rank(ds, i, ks)) : Nat}:
  match ds i:
    case Nil{} 0n:
      no_con({0n == Pb.rank.if(Th.Names.has(ks, n), 0n) : Nat}, Bk.Def{n, T, v, o}, r, e)
    case Nil{} 1n+_:
      no_con({0n == Pb.rank.if(Th.Names.has(ks, n), 0n) : Nat}, Bk.Def{n, T, v, o}, r, e)
    case Con{Bk.Def{+n1, +T1, +v1, +o1}, +rest} 0n:
      %Equal.sym(Nat, Pb.rank(rest, 0n, ks), 0n, rank_zero(rest, ks)) : {Pb.rank.if(Th.Names.has(ks, n1), _) == Pb.rank.if(Th.Names.has(ks, n), 0n) : Nat}
      Equal.cong(List<&2, Bk.Def>, Nat, x => Pb.rank.if(Th.Names.has(ks, head_name(x, n)), 0n), ds, Con{Bk.Def{n, T, v, o}, r}, e)
    case Con{Bk.Def{+n1, _, _, _}, +rest} 1n++j:
      rank_if(Th.Names.has(ks, n1), Pb.rank(rest, 1n+j, ks), Pb.rank(rest, j, ks), Th.Names.has(ks, n), rank_drop(rest, j, ks, n, T, v, o, r, e))

# The part
# --------
