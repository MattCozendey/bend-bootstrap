import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Theory/proofs/part_book.bend as Pb
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/Names/proof.bend as Np
import ../../spec.bend as D
import ../../Core/laws.bend as L
import ../../Core/solver_laws.bend as Sl
import ../../Core/solver_spec.bend as Sp
import ../../Core/proofs/hint_part.bend as Hp
import ../spec.bend as W

# Law.Whole: when each def of a book is found, the book is good as a whole, and no name is there twice

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Defs() -> Data:
  List<&2, Bk.Def>

# each of the names has one def
def Ones(-ds: Defs(), ks: Names()) -> Data:
  match ks:
    case Nil{}:
      Unit
    case Con{k, rest}:
      Sp.And<{Sl.Defs.count(ds, k) == 1n : Nat}, Ones(ds, rest)>

def split_next(-ds: Defs(), -k: Name(), -rest: Names(), f: W.Found.Def(ds, k), x: Sigma<Sl.Goals.Proven(ds, rest), _ => Ones(ds, rest)>) -> Sigma<Sl.Goals.Proven(ds, Con{k, rest}), _ => Ones(ds, Con{k, rest})>:
  match f x:
    case Tuple{p, c} Tuple{ps, cs}:
      Tuple{Tuple{p, ps}, Sp.And{c, cs}}

def split(ks: Names(), -ds: Defs(), f: W.Defs.Found(ds, ks)) -> Sigma<Sl.Goals.Proven(ds, ks), _ => Ones(ds, ks)>:
  match ks f:
    case Nil{} _:
      Tuple{Unit{}, Unit{}}
    case Con{k, rest} Tuple{a, more}:
      split_next(ds, k, rest, a, split(rest, ds, more))

def Get(ds: Defs(), i: Nat, d: Bk.Def) -> Data:
  {List.get(&2, Bk.Def, ds, i) == Some{d} : Maybe<&2, Bk.Def>}

def no_def(-G: Type, -d: Bk.Def, h: {None{} == Some{d} : Maybe<&2, Bk.Def>}) -> G:
  K.ff(G, Equal.cong(Maybe<&2, Bk.Def>, Bool, m => Maybe.is_some(&2, Bk.Def, m), None{}, Some{d}, h))

def Name.or(m: Maybe<&2, Bk.Def>) -> Name():
  match m:
    case Some{d}:
      L.Def.name(d)
    case None{}:
      Nil{}

def name_of(-a: Bk.Def, -b: Bk.Def, h: {Some{a} == Some{b} : Maybe<&2, Bk.Def>}) -> {L.Def.name(a) == L.Def.name(b) : Name()}:
  Equal.cong(Maybe<&2, Bk.Def>, Name(), m => Name.or(m), Some{a}, Some{b}, h)

def Num.zero(n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+_:
      False{}

def zero_if(b: Bool, -c: Nat, h: {Sl.Defs.count.if(b, c) == 0n : Nat}) -> {c == 0n : Nat}:
  match b:
    case True{}:
      K.ff({c == 0n : Nat}, Equal.cong(Nat, Bool, x => Num.zero(x), 1n+c, 0n, h))
    case False{}:
      h

# a def of the book is counted
def counted(ds: Defs(), i: Nat, +d: Bk.Def, h: Get(ds, i, d), +z: {Sl.Defs.count(ds, L.Def.name(d)) == 0n : Nat}) -> Empty:
  match ds i:
    case Nil{} 0n:
      no_def(Empty, d, h)
    case Nil{} 1n+_:
      no_def(Empty, d, h)
    case Con{Bk.Def{+n, +T, +v, +o}, +r} 0n:
      +e : {n == L.Def.name(d) : Name()} = name_of(Bk.Def{n, T, v, o}, d, h)
      +z2 : {Sl.Defs.count.if(Sd.Name.is_eq(n, n), Sl.Defs.count(r, n)) == 0n : Nat} = (%Equal.sym(Name(), n, L.Def.name(d), e) : {Sl.Defs.count.if(Sd.Name.is_eq(n, _), Sl.Defs.count(r, _)) == 0n : Nat}; z)
      K.ff(Empty, Equal.cong(Nat, Bool, x => Num.zero(x), 1n+Sl.Defs.count(r, n), 0n, (%Np.name.refl(n) : {Sl.Defs.count.if(_, Sl.Defs.count(r, n)) == 0n : Nat}; z2)))
    case Con{Bk.Def{+n, +T, +v, +o}, +r} 1n+p:
      counted(r, p, d, h, zero_if(Sd.Name.is_eq(n, L.Def.name(d)), Sl.Defs.count(r, L.Def.name(d)), z))

def Num.pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def at_step(b: Bool, +r: Defs(), +p: Nat, +d: Bk.Def, h: Get(r, p, d), c: {Sl.Defs.count.if(b, Sl.Defs.count(r, L.Def.name(d))) == 1n : Nat},
  ih: Get(r, p, d) -> {Sl.Defs.count(r, L.Def.name(d)) == 1n : Nat} -> {Lv.Book.index(r, L.Def.name(d)) == Some{p} : Maybe<&2, Nat>}) -> {Lv.Book.index.if(b, Lv.Book.index(r, L.Def.name(d))) == Some{1n+p} : Maybe<&2, Nat>}:
  match b:
    case True{}:
      Empty.absurd({Lv.Book.index.if(True{}, Lv.Book.index(r, L.Def.name(d))) == Some{1n+p} : Maybe<&2, Nat>}, counted(r, p, d, h, Equal.cong(Nat, Nat, x => Num.pred(x), 1n+Sl.Defs.count(r, L.Def.name(d)), 1n, c)))
    case False{}:
      %Equal.sym(Maybe<&2, Nat>, Lv.Book.index(r, L.Def.name(d)), Some{p}, ih(h, c)) : {Lv.Book.index.if(False{}, _) == Some{1n+p} : Maybe<&2, Nat>}
      {==}

# the only def of its name is the first one
def at(ds: Defs(), i: Nat, +d: Bk.Def, h: Get(ds, i, d), c: {Sl.Defs.count(ds, L.Def.name(d)) == 1n : Nat}) -> {Lv.Book.index(ds, L.Def.name(d)) == Some{i} : Maybe<&2, Nat>}:
  match ds i:
    case Nil{} 0n:
      no_def({None{} == Some{0n} : Maybe<&2, Nat>}, d, h)
    case Nil{} 1n+p:
      no_def({None{} == Some{1n+p} : Maybe<&2, Nat>}, d, h)
    case Con{Bk.Def{+n, +T, +v, +o}, +r} 0n:
      %name_of(Bk.Def{n, T, v, o}, d, h) : {Lv.Book.index.if(Sd.Name.is_eq(n, _), Lv.Book.index(r, _)) == Some{0n} : Maybe<&2, Nat>}
      %Equal.sym(Bool, Sd.Name.is_eq(n, n), True{}, Np.name.refl(n)) : {Lv.Book.index.if(_, Lv.Book.index(r, n)) == Some{0n} : Maybe<&2, Nat>}
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +r} 1n++p:
      at_step(Sd.Name.is_eq(n, L.Def.name(d)), r, p, d, h, c, a => b => at(r, p, d, a, b))

# the count of the def at the index i, which stands at i in the names too
def one_at(rest: Defs(), i: Nat, -ds: Defs(), +d: Bk.Def, h: Get(rest, i, d), os: Ones(ds, Sl.Defs.names(rest))) -> {Sl.Defs.count(ds, L.Def.name(d)) == 1n : Nat}:
  match rest i os:
    case Nil{} 0n _:
      no_def({Sl.Defs.count(ds, L.Def.name(d)) == 1n : Nat}, d, h)
    case Nil{} 1n+_ _:
      no_def({Sl.Defs.count(ds, L.Def.name(d)) == 1n : Nat}, d, h)
    case Con{Bk.Def{+n, +T, +v, +o}, +r} 0n Sp.And{c, _}:
      %name_of(Bk.Def{n, T, v, o}, d, h) : {Sl.Defs.count(ds, _) == 1n : Nat}
      c
    case Con{Bk.Def{+n, +T, +v, +o}, +r} 1n+p Sp.And{_, more}:
      one_at(r, p, ds, d, h, more)

def names_same(ds: Defs()) -> {Sl.Defs.names(ds) == Pb.Book.names(ds) : Names()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      %names_same(rest) : {Con{k, Sl.Defs.names(rest)} == Con{k, _} : Names()}
      {==}

def good_all(+ds: Defs(), x: Hp.Joined<ds, Sl.Defs.names(ds)>) -> D.Defs.Good(ds, 0n, ds):
  match x:
    case Hp.Joined{+js, +hj, good}:
      %Equal.sym(Defs(), ds, D.Defs.keep(ds, js), Pb.keep_all(ds, js, (%names_same(ds) : {Th.Names.within(_, js) == True{} : Bool}; hj))) : D.Defs.Good(_, 0n, _)
      good

def both(+ds: Defs(), x: Sigma<Sl.Goals.Proven(ds, Sl.Defs.names(ds)), _ => Ones(ds, Sl.Defs.names(ds))>) -> Sigma<D.Defs.Good(ds, 0n, ds), _ => L.Defs.Distinct(ds)>:
  match x:
    case Tuple{p, os}:
      Tuple{good_all(ds, Hp.join_all(ds, Sl.Defs.names(ds), p)), +i => +d => +h => at(ds, i, d, h, one_at(ds, i, ds, d, h, os))}

def whole() -> W.Law.Whole():
  +ds => f => both(ds, split(Sl.Defs.names(ds), ds, f))
