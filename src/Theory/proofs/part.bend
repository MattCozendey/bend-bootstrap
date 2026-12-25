import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Compiler/shared/wasm/kit.bend as K
import ../../Solver/spec.bend as D
import ../../Solver/Core/solver_laws.bend as Sl
import ../impl.bend as Th
import ../live.bend as Lv
import ./part_book.bend as Pb
import ./part_live.bend as Pl

# A part in which each def is good
# ================================
#
# For a proof of D.Proven<ds, k> with few names: the defs of the part are typed in the part (Typeds, which
# a solver's proof makes at the book D.Defs.keep(ds, ks)), and live in the book (LivesIn).

# each of the defs rest, from the index i on, passes the live check in the book ds
def Lives(ds: List<&2, Bk.Def>, i: Nat, rest: List<&2, Bk.Def>) -> Data:
  match rest:
    case Nil{}:
      Unit
    case Con{Bk.Def{_, _, v, _}, tail}:
      Sigma<&2, &2, {Lv.Def.is_live(ds, i, v) == True{} : Bool}, _ => Lives(ds, 1n+i, tail)>

def Live.if(b: Bool, ds: List<&2, Bk.Def>, i: Nat, v: Bk.Term) -> Data:
  match b:
    case True{}:
      {Lv.Def.is_live(ds, i, v) == True{} : Bool}
    case False{}:
      Unit

# Lives, for the defs of the names ks only: nothing is asked of the others
def LivesIn(ds: List<&2, Bk.Def>, i: Nat, rest: List<&2, Bk.Def>, ks: List<&2, Pb.Name()>) -> Data:
  match rest:
    case Nil{}:
      Unit
    case Con{Bk.Def{k, _, v, _}, tail}:
      Sigma<&2, &2, Live.if(Th.Names.has(ks, k), ds, i, v), _ => LivesIn(ds, 1n+i, tail, ks)>

def live_some(b: Bool, -ds: List<&2, Bk.Def>, -i: Nat, -v: Bk.Term, l: {Lv.Def.is_live(ds, i, v) == True{} : Bool}) -> Live.if(b, ds, i, v):
  match b:
    case True{}:
      l
    case False{}:
      Unit{}

def lives_some(-ds: List<&2, Bk.Def>, rest: List<&2, Bk.Def>, -i: Nat, +ks: List<&2, Pb.Name()>, lv: Lives(ds, i, rest)) -> LivesIn(ds, i, rest, ks):
  match rest lv:
    case Nil{} _:
      Unit{}
    case Con{Bk.Def{+k, T, +v, o}, tail} Tuple{l, lv}:
      (live_some(Th.Names.has(ks, k), ds, i, v, l), lives_some(ds, tail, 1n+i, ks, lv))

# each of the defs rest is typed in the book ds
def Typeds(ds: List<&2, Bk.Def>, rest: List<&2, Bk.Def>) -> Type:
  match rest:
    case Nil{}:
      Unit
    case Con{d, tail}:
      Sigma<Th.Def.Typed<ds, d>, _ => Typeds(ds, tail)>

def good_lives(-ds: List<&2, Bk.Def>, rest: List<&2, Bk.Def>, -i: Nat, g: D.Defs.Good(ds, i, rest)) -> Lives(ds, i, rest):
  match rest g:
    case Nil{} _:
      Unit{}
    case Con{Bk.Def{k, T, v, o}, tail} Tuple{Tuple{_, lv}, g}:
      (lv, good_lives(ds, tail, 1n+i, g))

def good_typeds(-ds: List<&2, Bk.Def>, rest: List<&2, Bk.Def>, -i: Nat, g: D.Defs.Good(ds, i, rest)) -> Typeds(ds, rest):
  match rest g:
    case Nil{} _:
      Unit{}
    case Con{Bk.Def{k, T, v, o}, tail} Tuple{Tuple{ty, _}, g}:
      (ty, good_typeds(ds, tail, 1n+i, g))

def good_of(-ds: List<&2, Bk.Def>, rest: List<&2, Bk.Def>, -i: Nat, ts: Typeds(ds, rest), lv: Lives(ds, i, rest)) -> D.Defs.Good(ds, i, rest):
  match rest ts lv:
    case Nil{} _ _:
      Unit{}
    case Con{Bk.Def{k, T, v, o}, tail} Tuple{ty, ts} Tuple{l, lv}:
      ((ty, l), good_of(ds, tail, 1n+i, ts, lv))

# The defs from an index on
# -------------------------

def drop(ds: List<&2, Bk.Def>, i: Nat) -> List<&2, Bk.Def>:
  match ds i:
    case ds 0n:
      ds
    case Nil{} 1n+_:
      Nil{}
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
      Nil{}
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
      no_con({Nil{} == r : List<&2, Bk.Def>}, d, r, e)
    case Nil{} 1n+_:
      no_con({Nil{} == r : List<&2, Bk.Def>}, d, r, e)
    case Con{+d1, +rest} 0n:
      Equal.trans(List<&2, Bk.Def>, drop(rest, 0n), rest, r, drop_zero(rest), Equal.cong(List<&2, Bk.Def>, List<&2, Bk.Def>, x => tail(x), Con{d1, rest}, Con{d, r}, e))
    case Con{_, rest} 1n+j:
      drop_next(rest, j, d, r, e)

def kept_drop(ds: List<&2, Bk.Def>, i: Nat, +ks: List<&2, Pb.Name()>, +n: Pb.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, -r: List<&2, Bk.Def>, e: {drop(ds, i) == Con{Bk.Def{n, T, v, o}, r} : List<&2, Bk.Def>}) -> {Pb.kept(ds, i, ks) == Th.Names.has(ks, n) : Bool}:
  match ds i:
    case Nil{} 0n:
      no_con({False{} == Th.Names.has(ks, n) : Bool}, Bk.Def{n, T, v, o}, r, e)
    case Nil{} 1n+_:
      no_con({False{} == Th.Names.has(ks, n) : Bool}, Bk.Def{n, T, v, o}, r, e)
    case Con{Bk.Def{+n1, +T1, +v1, +o1}, +rest} 0n:
      Equal.cong(List<&2, Bk.Def>, Bool, x => Th.Names.has(ks, head_name(x, n)), Con{Bk.Def{n1, T1, v1, o1}, rest}, Con{Bk.Def{n, T, v, o}, r}, e)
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
      Equal.cong(List<&2, Bk.Def>, Nat, x => Pb.rank.if(Th.Names.has(ks, head_name(x, n)), 0n), Con{Bk.Def{n1, T1, v1, o1}, rest}, Con{Bk.Def{n, T, v, o}, r}, e)
    case Con{Bk.Def{+n1, _, _, _}, +rest} 1n++j:
      rank_if(Th.Names.has(ks, n1), Pb.rank(rest, 1n+j, ks), Pb.rank(rest, j, ks), Th.Names.has(ks, n), rank_drop(rest, j, ks, n, T, v, o, r, e))

# The part
# --------

def lives_step(h: Bool, +ds: List<&2, Bk.Def>, +i: Nat, +ks: List<&2, Pb.Name()>, +n: Pb.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +r: List<&2, Bk.Def>, eh: {Pb.kept(ds, i, ks) == h : Bool},
  +hw: {Sl.Defs.within(D.Defs.keep.if(h, Bk.Def{n, T, v, o}, r), ks) == True{} : Bool}, l: Live.if(h, ds, i, v),
  later: @w: {Sl.Defs.within(r, ks) == True{} : Bool} -> Lives(D.Defs.keep(ds, ks), Pb.rank.if(h, Pb.rank(ds, i, ks)), r)) -> Lives(D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), D.Defs.keep.if(h, Bk.Def{n, T, v, o}, r)):
  match h:
    case True{}:
      +wab = K.and.l(Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)), Sl.Defs.within(r, ks), hw)
      ((%Pl.is_live(ds, i, ks, eh, v, K.and.r(Sl.Term.within(T, ks), Sl.Term.within(v, ks), wab)) : {_ == True{} : Bool}; l),
        later(K.and.r(Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)), Sl.Defs.within(r, ks), hw)))
    case False{}:
      later(hw)

def lives_go(+ds: List<&2, Bk.Def>, rest: List<&2, Bk.Def>, +i: Nat, +ks: List<&2, Pb.Name()>, +e: {drop(ds, i) == rest : List<&2, Bk.Def>}, +hw: {Sl.Defs.within(D.Defs.keep(rest, ks), ks) == True{} : Bool}, lv: LivesIn(ds, i, rest, ks))
  -> Lives(D.Defs.keep(ds, ks), Pb.rank(ds, i, ks), D.Defs.keep(rest, ks)):
  match rest lv:
    case Nil{} _:
      Unit{}
    case Con{Bk.Def{+n, +T, +v, +o}, +r} Tuple{l, +lv}:
      lives_step(Th.Names.has(ks, n), ds, i, ks, n, T, v, o, D.Defs.keep(r, ks), kept_drop(ds, i, ks, n, T, v, o, r, e), hw, l,
        w => (%rank_drop(ds, i, ks, n, T, v, o, r, e) : Lives(D.Defs.keep(ds, ks), _, D.Defs.keep(r, ks));
          lives_go(ds, r, 1n+i, ks, drop_next(ds, i, Bk.Def{n, T, v, o}, r, e), w, lv)))

# when the defs of the names ks are live in the book, and name only defs of ks, they are live in the part
def lives_part(+ds: List<&2, Bk.Def>, +ks: List<&2, Pb.Name()>, +hw: {Sl.Defs.within(D.Defs.keep(ds, ks), ks) == True{} : Bool}, lv: LivesIn(ds, 0n, ds, ks)) -> Lives(D.Defs.keep(ds, ks), 0n, D.Defs.keep(ds, ks)):
  %rank_zero(ds, ks) : Lives(D.Defs.keep(ds, ks), _, D.Defs.keep(ds, ks))
  lives_go(ds, ds, 0n, ks, drop_zero(ds), hw, lv)

# a part whose defs are typed in the part, and live in the book, is a book in which each def is good
def part_good(+ds: List<&2, Bk.Def>, +ks: List<&2, Pb.Name()>, +hw: {Sl.Defs.within(D.Defs.keep(ds, ks), ks) == True{} : Bool}, ts: Typeds(D.Defs.keep(ds, ks), D.Defs.keep(ds, ks)), lv: LivesIn(ds, 0n, ds, ks))
  -> D.Defs.Good(D.Defs.keep(ds, ks), 0n, D.Defs.keep(ds, ks)):
  good_of(D.Defs.keep(ds, ks), D.Defs.keep(ds, ks), 0n, ts, lives_part(ds, ks, hw, lv))

# such a part proves each of its names
def part_proven(+ds: List<&2, Bk.Def>, +ks: List<&2, Pb.Name()>, +k: Pb.Name(), d: Bk.Def, +hk: {Th.Names.has(ks, k) == True{} : Bool}, eg: {Ev.Book.get(ds, k) == Some{d} : Maybe<Bk.Def>},
  +hw: {Sl.Defs.within(D.Defs.keep(ds, ks), ks) == True{} : Bool}, ts: Typeds(D.Defs.keep(ds, ks), D.Defs.keep(ds, ks)), lv: LivesIn(ds, 0n, ds, ks)) -> D.Proven<ds, k>:
  D.Proven{ks, d, (%Pb.get_keep(ds, ks, k, hk) : {_ == Some{d} : Maybe<Bk.Def>}; eg), part_good(ds, ks, hw, ts, lv)}

# Other books
# -----------

# a good book proves each of its names
def book_proven(+ds: List<&2, Bk.Def>, +k: Pb.Name(), d: Bk.Def, eg: {Ev.Book.get(ds, k) == Some{d} : Maybe<Bk.Def>}, g: D.Defs.Good(ds, 0n, ds)) -> D.Proven<ds, k>:
  D.Proven{Pb.Book.names(ds), d,
    (%Pb.keep_all(ds, Pb.Book.names(ds), Pb.names_in(ds)) : {Ev.Book.get(_, k) == Some{d} : Maybe<Bk.Def>}; eg),
    (%Pb.keep_all(ds, Pb.Book.names(ds), Pb.names_in(ds)) : D.Defs.Good(_, 0n, _); g)}
