# Link: one finds each home of a source
# =====================================
#
# Find gives the functions of a home in a list of homes. The linker finds the object of a
# home where Find finds the home (find, found). In a valid program no home is there twice:
# so one finds each of them (each), and they are new for the linker (new).

import Base
import ../../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../../../Shared/proofs/kit.bend as K
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ../spec.bend as Ls
import ./num_order.bend as O
import ./nums.bend as Nu
import ./slots.bend as Sl
import ./homes.bend as Hm
import ../../../Native/proofs/same.bend as Sam
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/bools.bend as Bo

# Homes
# -----

type Home is Data:
  Home{h: Nt.Home, ts: Hm.Ss()}

def Find.if(it: Bool, ts: Hm.Ss(), rest: Unit -> Maybe<&2, Hm.Ss()>) -> Maybe<&2, Hm.Ss()>:
  match it:
    case True{}:
      Some{ts}
    case False{}:
      rest(Unit{})

def Find(hs: List<&2, Home>, +h: Nt.Home) -> Maybe<&2, Hm.Ss()>:
  match hs:
    case Nil{}:
      None{}
    case Con{Home{i, ts}, rest}:
      Find.if(Nb.Home.is_eq(h, i), ts, u => Find(rest, h))

# their objects
def Objs(hs: List<&2, Home>) -> List<&2, Nb.Part>:
  match hs:
    case Nil{}:
      hs
    case Con{Home{h, ts}, rest}:
      Con{Nb.Part{h, Hm.Obj(ts)}, Objs(rest)}

def Homes(ps: List<&2, Nt.Part>) -> List<&2, Home>:
  match ps:
    case Nil{}:
      ps
    case Con{Nt.Part{h, fs}, rest}:
      Con{Home{h, Hm.Funs(fs, Nil{})}, Homes(rest)}

# all homes of the source of rs, ss and ps; first the runtime
def All(+rs: List<&2, Nt.Fun>, +ss: List<&2, Nt.Fun>, +ps: List<&2, Nt.Part>) -> List<&2, Home>:
  Con{Home{Nt.Home.rt{}, Hm.Funs(List.append(&2, Nt.Fun, rs, ss), Hm.Exports())}, Homes(ps)}

def objs.of(ps: List<&2, Nt.Part>) -> {Ls.Parts.objs(ps) == Objs(Homes(ps)) : List<&2, Nb.Part>}:
  match ps:
    case Nil{}:
      {==}
    case Con{Nt.Part{+h, +fs}, +rest}:
      -t1 = Hm.Obj(Hm.Funs(fs, Nil{}))
      %Equal.sym(Ob.Obj, Ob.Obj.of(fs), t1, Equal.sym(Ob.Obj, t1, Ob.Obj.of(fs), Hm.adds.funs(fs, Nil{}, Ob.Obj.empty()))) : {Con{Nb.Part{h, _}, Ls.Parts.objs(rest)} == Con{Nb.Part{h, t1}, Objs(Homes(rest))} : List<&2, Nb.Part>}
      Equal.cong(List<&2, Nb.Part>, List<&2, Nb.Part>, x => Con{Nb.Part{h, t1}, x}, Ls.Parts.objs(rest), Objs(Homes(rest)), objs.of(rest))

# Homes and objects
# -----------------

# the functions of the home h are ts, and o is their object
def Is(-hs: List<&2, Home>, -h: Nt.Home, -o: Ob.Obj) -> Data:
  Sigma<&2, &2, Hm.Ss(), ts => K.P2({Find(hs, h) == Some{ts} : Maybe<&2, Hm.Ss()>}, {Hm.Obj(ts) == o : Ob.Obj})>

def find(hs: List<&2, Home>, +h: Nt.Home, +o: Ob.Obj, e: {Nb.Parts.find(Objs(hs), h) == Some{o} : Maybe<&2, Ob.Obj>}) -> Is(hs, h, o):
  match hs:
    case Nil{}:
      K.none.some(Ob.Obj, Is(hs, h, o), o, e)
    case Con{Home{+i, +ts}, +rest}:
      By.bool(Nb.Home.is_eq(h, i), b => @e2: {Nb.Parts.find.if(b, Hm.Obj(ts), u => Nb.Parts.find(Objs(rest), h)) == Some{o} : Maybe<&2, Ob.Obj>} -> Sigma<&2, &2, Hm.Ss(), us => K.P2({Find.if(b, ts, u => Find(rest, h)) == Some{us} : Maybe<&2, Hm.Ss()>}, {Hm.Obj(us) == o : Ob.Obj})>, e2 => (ts, ({==}, K.some.inj(Ob.Obj, Hm.Obj(ts), o, e2))), e2 => find(rest, h, o, e2))(e)

def found(hs: List<&2, Home>, +h: Nt.Home, +us: Hm.Ss(), e: {Find(hs, h) == Some{us} : Maybe<&2, Hm.Ss()>}) -> {Nb.Parts.find(Objs(hs), h) == Some{Hm.Obj(us)} : Maybe<&2, Ob.Obj>}:
  match hs:
    case Nil{}:
      K.none.some(Hm.Ss(), {None{} == Some{Hm.Obj(us)} : Maybe<&2, Ob.Obj>}, us, e)
    case Con{Home{+i, +ts}, +rest}:
      By.bool(Nb.Home.is_eq(h, i), b => @e2: {Find.if(b, ts, u => Find(rest, h)) == Some{us} : Maybe<&2, Hm.Ss()>} -> {Nb.Parts.find.if(b, Hm.Obj(ts), u => Nb.Parts.find(Objs(rest), h)) == Some{Hm.Obj(us)} : Maybe<&2, Ob.Obj>}, e2 => (%K.some.inj(Hm.Ss(), ts, us, e2) : {Some{Hm.Obj(ts)} == Some{Hm.Obj(_)} : Maybe<&2, Ob.Obj>}; {==}), e2 => found(rest, h, us, e2))(e)

# two homes that differ for Native differ for the linker
def home.no(+g: Nt.Home, +h: Nt.Home, n: K.No(Nt.Home.is_eq(g, h))) -> K.No(Nb.Home.is_eq(g, h)):
  By.bool.of(Nb.Home.is_eq(g, h), b => K.No(b), e => (%Sam.home.refl(g) : {_ == False{} : Bool}; (%Equal.sym(Nt.Home, g, h, O.eq.cmp(g, h, e)) : K.No(Nt.Home.is_eq(g, _)); n)), e => {==})

# hs has for each home of ps its functions
def Each(ps: List<&2, Nt.Part>, +hs: List<&2, Home>) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Nt.Part{+h, fs}, rest}:
      K.P2({Find(hs, h) == Some{Hm.Funs(fs, Nil{})} : Maybe<&2, Hm.Ss()>}, Each(rest, hs))

def each.more(ps: List<&2, Nt.Part>, +hs: List<&2, Home>, +h: Nt.Home, +ts: Hm.Ss(), +n: K.No(Nt.Parts.has(ps, h)), e: Each(ps, hs)) -> Each(ps, Con{Home{h, ts}, hs}):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Nt.Part{+i, +fs}, +rest}:
      (e1, e2) = e
      ((%Equal.sym(Bool, Nb.Home.is_eq(i, h), False{}, home.no(i, h, K.or.l(Nt.Home.is_eq(i, h), Nt.Parts.has(rest, h), n))) : {Find.if(_, ts, u => Find(hs, i)) == Some{Hm.Funs(fs, Nil{})} : Maybe<&2, Hm.Ss()>}; e1),
        each.more(rest, hs, h, ts, K.or.r(Nt.Home.is_eq(i, h), Nt.Parts.has(rest, h), n), e2))

def here(+h: Nt.Home, +ts: Hm.Ss(), +hs: List<&2, Home>) -> {Find(Con{Home{h, ts}, hs}, h) == Some{ts} : Maybe<&2, Hm.Ss()>}:
  %Equal.sym(Cmp, Lk.Home.cmp(h, h), EQ{}, O.home.refl(h)) : {Find.if(Cmp.is_eq(_), ts, u => Find(hs, h)) == Some{ts} : Maybe<&2, Hm.Ss()>}
  {==}

# the three parts of Parts.are_named
def named.no(+h: Nt.Home, +fs: List<&2, Nt.Fun>, +rest: List<&2, Nt.Part>, n: K.Yes(Nt.Parts.are_named(Con{Nt.Part{h, fs}, rest}))) -> K.No(Nt.Parts.has(rest, h)):
  +t1 = Nt.Parts.has(rest, h)
  K.not.t(t1, K.and.l(Bool.not(t1), Nt.Fun.are_of(fs, h, 0n), K.and.l(Bool.not(t1) && Nt.Fun.are_of(fs, h, 0n), Nt.Parts.are_named(rest), n)))

def named.of(+h: Nt.Home, +fs: List<&2, Nt.Fun>, +rest: List<&2, Nt.Part>, n: K.Yes(Nt.Parts.are_named(Con{Nt.Part{h, fs}, rest}))) -> K.Yes(Nt.Fun.are_of(fs, h, 0n)):
  K.and.r(Bool.not(Nt.Parts.has(rest, h)), Nt.Fun.are_of(fs, h, 0n), K.and.l(Bool.not(Nt.Parts.has(rest, h)) && Nt.Fun.are_of(fs, h, 0n), Nt.Parts.are_named(rest), n))

def named.rest(+h: Nt.Home, +fs: List<&2, Nt.Fun>, +rest: List<&2, Nt.Part>, n: K.Yes(Nt.Parts.are_named(Con{Nt.Part{h, fs}, rest}))) -> K.Yes(Nt.Parts.are_named(rest)):
  K.and.r(Bool.not(Nt.Parts.has(rest, h)) && Nt.Fun.are_of(fs, h, 0n), Nt.Parts.are_named(rest), n)

def each(ps: List<&2, Nt.Part>, +n: K.Yes(Nt.Parts.are_named(ps))) -> Each(ps, Homes(ps)):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Nt.Part{+h, +fs}, +rest}:
      +ts = Hm.Funs(fs, Nil{})
      (here(h, ts, Homes(rest)), each.more(rest, Homes(rest), h, ts, named.no(h, fs, rest, n), each(rest, named.rest(h, fs, rest, n))))

# New homes
# ---------

# no home of ps is among qs
def Apart(ps: List<&2, Nt.Part>, +qs: List<&2, Nb.Part>) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Nt.Part{+h, _}, rest}:
      K.P2(K.No(Maybe.is_some(&2, Ob.Obj, Nb.Parts.find(qs, h))), Apart(rest, qs))

def apart.none(ps: List<&2, Nt.Part>) -> Apart(ps, Nil{}):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Nt.Part{_, _}, +rest}:
      ({==}, apart.none(rest))

def apart.more(ps: List<&2, Nt.Part>, +qs: List<&2, Nb.Part>, +h: Nt.Home, +o: Ob.Obj, +n: K.No(Nt.Parts.has(ps, h)), a: Apart(ps, qs)) -> Apart(ps, Con{Nb.Part{h, o}, qs}):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Nt.Part{+i, _}, +rest}:
      (a1, a2) = a
      ((%Equal.sym(Bool, Nb.Home.is_eq(i, h), False{}, home.no(i, h, K.or.l(Nt.Home.is_eq(i, h), Nt.Parts.has(rest, h), n))) : {Maybe.is_some(&2, Ob.Obj, Nb.Parts.find.if(_, o, u => Nb.Parts.find(qs, i))) == False{} : Bool}; a1),
        apart.more(rest, qs, h, o, K.or.r(Nt.Home.is_eq(i, h), Nt.Parts.has(rest, h), n), a2))

def new.of(ps: List<&2, Nt.Part>, +qs: List<&2, Nb.Part>, +n: K.Yes(Nt.Parts.are_named(ps)), a: Apart(ps, qs)) -> K.Yes(Nb.Parts.are_new(Ls.Parts.objs(ps), qs)):
  match ps:
    case Nil{}:
      {==}
    case Con{Nt.Part{+h, +fs}, +rest}:
      (a1, a2) = a
      +o = Ob.Obj.of(fs)
      +b = Maybe.is_some(&2, Ob.Obj, Nb.Parts.find(qs, h))
      K.and.i(Bool.not(b), Nb.Parts.are_new(Ls.Parts.objs(rest), Con{Nb.Part{h, o}, qs}), By.bool(b, b2 => @h2: K.No(b2) -> K.Yes(Bool.not(b2)), h2 => K.ft(K.Yes(False{}), h2), h2 => {==})(a1),
        new.of(rest, Con{Nb.Part{h, o}, qs}, named.rest(h, fs, rest, n), apart.more(rest, qs, h, o, named.no(h, fs, rest, n), a2)))

# Functions at their numbers
# --------------------------

# ts has the functions ds at the numbers from u on
def Upto(ds: List<&2, Nt.Fun>, +ts: Hm.Ss(), +u: Nat) -> Data:
  match ds:
    case Nil{}:
      Unit
    case Con{d, rest}:
      K.P2({List.get(&2, Sl.Slot, ts, u) == Some{Sl.Slot.fun{d}} : Maybe<&2, Sl.Slot>}, Upto(rest, ts, 1n+u))

def upto.con(ds: List<&2, Nt.Fun>, +t: Sl.Slot, +ts: Hm.Ss(), +u: Nat, h: Upto(ds, ts, u)) -> Upto(ds, Con{t, ts}, 1n+u):
  match ds:
    case Nil{}:
      Unit{}
    case Con{_, +rest}:
      (a, b) = h
      (a, upto.con(rest, t, ts, 1n+u, b))

def upto(ds: List<&2, Nt.Fun>, +r: Hm.Ss()) -> Upto(ds, Hm.Funs(ds, r), 0n):
  match ds:
    case Nil{}:
      Unit{}
    case Con{+d, +rest}:
      ({==}, upto.con(rest, Sl.Slot.fun{d}, Hm.Funs(rest, r), 0n, upto(rest, r)))
