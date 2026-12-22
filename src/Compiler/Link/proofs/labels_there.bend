# Link: the homes of a program are in it
# ======================================
#
# there: when no home is twice in a program (Nb.Parts.are_new), one finds each of them there
# with the object of its functions; first: also the runtime.

import Base
import ../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../shared/wasm/kit.bend as K
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ../spec.bend as Ls
import ./num_order.bend as O

def Parts() -> Data:
  List<&2, Nb.Part>

# the home h is among qs
def Among(-qs: Parts(), +h: Nt.Home) -> Data:
  {Maybe.is_some(&2, Ob.Obj, Nb.Parts.find(qs, h)) == True{} : Bool}

# no home of ps is among qs, or twice in ps
def New(ps: List<&2, Nt.Part>, qs: Parts()) -> Data:
  {Nb.Parts.are_new(Ls.Parts.objs(ps), qs) == True{} : Bool}

# qs has for each home of ps the object of its functions
def Each(ps: List<&2, Nt.Part>, +qs: Parts()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Nt.Part{+h, fs}, rest}:
      K.P2({Nb.Parts.find(qs, h) == Some{Ob.Obj.of(fs)} : Maybe<&2, Ob.Obj>}, Each(rest, qs))

# Homes that are new
# ------------------

def is.eq(c: Cmp, h: {Cmp.is_eq(c) == True{} : Bool}) -> {c == EQ{} : Cmp}:
  match c:
    case LT{}:
      K.ff({LT{} == EQ{} : Cmp}, h)
    case EQ{}:
      {==}
    case GT{}:
      K.ff({GT{} == EQ{} : Cmp}, h)

def among.more(b: Bool, -o: Ob.Obj, -m: Maybe<&2, Ob.Obj>, h: {Maybe.is_some(&2, Ob.Obj, m) == True{} : Bool}) -> {Maybe.is_some(&2, Ob.Obj, Nb.Parts.find.if(b, o, u => m)) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      h

def among.first(+h: Nt.Home, +o: Ob.Obj, +qs: Parts()) -> Among(Con{Nb.Part{h, o}, qs}, h):
  %Equal.sym(Cmp, Lk.Home.cmp(h, h), EQ{}, O.home.refl(h)) : {Maybe.is_some(&2, Ob.Obj, Nb.Parts.find.if(Cmp.is_eq(_), o, u => Nb.Parts.find(qs, h))) == True{} : Bool}
  {==}

def new.head(+h: Nt.Home, +fs: List<&2, Nt.Fun>, +rest: List<&2, Nt.Part>, +qs: Parts(), n: New(Con{Nt.Part{h, fs}, rest}, qs)) -> {Maybe.is_some(&2, Ob.Obj, Nb.Parts.find(qs, h)) == False{} : Bool}:
  K.not.t(Maybe.is_some(&2, Ob.Obj, Nb.Parts.find(qs, h)), K.and.l(Bool.not(Maybe.is_some(&2, Ob.Obj, Nb.Parts.find(qs, h))), Nb.Parts.are_new(Ls.Parts.objs(rest), Con{Nb.Part{h, Ob.Obj.of(fs)}, qs}), n))

def new.rest(+h: Nt.Home, +fs: List<&2, Nt.Fun>, +rest: List<&2, Nt.Part>, +qs: Parts(), n: New(Con{Nt.Part{h, fs}, rest}, qs)) -> New(rest, Con{Nb.Part{h, Ob.Obj.of(fs)}, qs}):
  K.and.r(Bool.not(Maybe.is_some(&2, Ob.Obj, Nb.Parts.find(qs, h))), Nb.Parts.are_new(Ls.Parts.objs(rest), Con{Nb.Part{h, Ob.Obj.of(fs)}, qs}), n)

# the home i, which is not among qs, is not h, which is
def apart(b: Bool, +h: Nt.Home, +i: Nt.Home, +qs: Parts(), e: {Nb.Home.is_eq(i, h) == b : Bool}, a: Among(qs, h), n: {Maybe.is_some(&2, Ob.Obj, Nb.Parts.find(qs, i)) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Equal.trans(Bool, True{}, Maybe.is_some(&2, Ob.Obj, Nb.Parts.find(qs, h)), False{}, Equal.sym(Bool, Maybe.is_some(&2, Ob.Obj, Nb.Parts.find(qs, h)), True{}, a),
        (%O.home.eq(i, h, is.eq(Lk.Home.cmp(i, h), e)) : {Maybe.is_some(&2, Ob.Obj, Nb.Parts.find(qs, _)) == False{} : Bool}; n))
    case False{}:
      {==}

# Finding them
# ------------

# with one more home before them
def each.more(ps: List<&2, Nt.Part>, +all: Parts(), +h: Nt.Home, +o: Ob.Obj, +qs: Parts(), +a: Among(qs, h), +n: New(ps, qs), e: Each(ps, all)) -> Each(ps, Con{Nb.Part{h, o}, all}):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Nt.Part{+i, +fs}, +rest}:
      (e1, e2) = e
      +p = Ob.Obj.of(fs)
      +b = Nb.Home.is_eq(i, h)
      ((%Equal.sym(Bool, b, False{}, apart(b, h, i, qs, {==}, a, new.head(i, fs, rest, qs, n))) : {Nb.Parts.find.if(_, o, u => Nb.Parts.find(all, i)) == Some{p} : Maybe<&2, Ob.Obj>}; e1),
        each.more(rest, all, h, o, Con{Nb.Part{i, p}, qs}, among.more(Nb.Home.is_eq(h, i), p, Nb.Parts.find(qs, h), a), new.rest(i, fs, rest, qs, n), e2))

def here(+h: Nt.Home, +o: Ob.Obj, +qs: Parts()) -> {Nb.Parts.find(Con{Nb.Part{h, o}, qs}, h) == Some{o} : Maybe<&2, Ob.Obj>}:
  %Equal.sym(Cmp, Lk.Home.cmp(h, h), EQ{}, O.home.refl(h)) : {Nb.Parts.find.if(Cmp.is_eq(_), o, u => Nb.Parts.find(qs, h)) == Some{o} : Maybe<&2, Ob.Obj>}
  {==}

def each(ps: List<&2, Nt.Part>, +qs: Parts(), +n: New(ps, qs)) -> Each(ps, Ls.Parts.objs(ps)):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Nt.Part{+h, +fs}, +rest}:
      +o = Ob.Obj.of(fs)
      +os = Ls.Parts.objs(rest)
      +rs = {Con{Nb.Part{h, o}, qs} : Parts()}
      +m = {new.rest(h, fs, rest, qs, n) : New(rest, rs)}
      (here(h, o, os), each.more(rest, os, h, o, rs, among.first(h, o, qs), m, each(rest, rs, m)))

# FACT: the homes ps of a program with the runtime rt
def there(+ps: List<&2, Nt.Part>, +rt: Ob.Obj, +new: {Nb.Parts.are_new(Ls.Parts.objs(ps), [Nb.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}) -> Each(ps, Con{Nb.Part{Nt.Home.rt{}, rt}, Ls.Parts.objs(ps)}):
  +qs = {[Nb.Part{Nt.Home.rt{}, rt}] : Parts()}
  each.more(ps, Ls.Parts.objs(ps), Nt.Home.rt{}, rt, qs, {==}, new, each(ps, qs, new))

# FACT: the runtime
def first(-rt: Ob.Obj, -qs: Parts()) -> {Nb.Parts.find(Con{Nb.Part{Nt.Home.rt{}, rt}, qs}, Nt.Home.rt{}) == Some{rt} : Maybe<&2, Ob.Obj>}:
  {==}

# the home number j of ps
def At(p: Nt.Part, +qs: Parts()) -> Data:
  match p:
    case Nt.Part{+h, fs}:
      {Nb.Parts.find(qs, h) == Some{Ob.Obj.of(fs)} : Maybe<&2, Ob.Obj>}

def there.at(ps: List<&2, Nt.Part>, j: Nat, +qs: Parts(), +h: Nt.Home, +fs: List<&2, Nt.Fun>, e: {List.get(&2, Nt.Part, ps, j) == Some{Nt.Part{h, fs}} : Maybe<&2, Nt.Part>}, t: Each(ps, qs)) -> {Nb.Parts.find(qs, h) == Some{Ob.Obj.of(fs)} : Maybe<&2, Ob.Obj>}:
  match ps j:
    case Nil{} _:
      K.none.some(Nt.Part, {Nb.Parts.find(qs, h) == Some{Ob.Obj.of(fs)} : Maybe<&2, Ob.Obj>}, Nt.Part{h, fs}, e)
    case Con{Nt.Part{+i, +gs}, +rest} 0n:
      (t1, _) = t
      %K.some.inj(Nt.Part, Nt.Part{i, gs}, Nt.Part{h, fs}, e) : At(_, qs)
      t1
    case Con{Nt.Part{_, _}, +rest} 1n+k:
      (_, t2) = t
      there.at(rest, k, qs, h, fs, e, t2)
