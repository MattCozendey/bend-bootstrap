# Link: one finds each home of a source
# =====================================
#
# Find gives the functions of a home in a list of homes. The linker finds the object of a
# home where Find finds the home (find, found). In a valid program no home is there twice:
# so one finds each of them (each), and they are new for the linker (new).

import Base
import ../../Names/proof.bend as Np
import ../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../../Shared/shared.bend as Sd
import ../../shared/wasm/kit.bend as K
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ../spec.bend as Ls
import ./num_order.bend as O
import ./labels_there.bend as Lt
import ./nums.bend as Nu
import ./slots.bend as Sl
import ./homes.bend as Hm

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
      Nil{}
    case Con{Home{h, ts}, rest}:
      Con{Nb.Part{h, Hm.Obj(ts)}, Objs(rest)}

def Homes(ps: List<&2, Nt.Part>) -> List<&2, Home>:
  match ps:
    case Nil{}:
      Nil{}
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
      %Equal.sym(Ob.Obj, Ob.Obj.of(fs), Hm.Obj(Hm.Funs(fs, Nil{})), Hm.obj.of(fs)) : {Con{Nb.Part{h, _}, Ls.Parts.objs(rest)} == Con{Nb.Part{h, Hm.Obj(Hm.Funs(fs, Nil{}))}, Objs(Homes(rest))} : List<&2, Nb.Part>}
      Equal.cong(List<&2, Nb.Part>, List<&2, Nb.Part>, x => Con{Nb.Part{h, Hm.Obj(Hm.Funs(fs, Nil{}))}, x}, Ls.Parts.objs(rest), Objs(Homes(rest)), objs.of(rest))

# what the linker gets of a source
def objs(+rs: List<&2, Nt.Fun>, +ss: List<&2, Nt.Fun>, +ps: List<&2, Nt.Part>) -> {Nu.Homes(Lk.Runtime.with(Ob.Obj.of(rs), ss), Ls.Parts.objs(ps)) == Objs(All(rs, ss, ps)) : List<&2, Nb.Part>}:
  %Equal.sym(Ob.Obj, Lk.Runtime.with(Ob.Obj.of(rs), ss), Hm.Obj(Hm.Funs(List.append(&2, Nt.Fun, rs, ss), Hm.Exports())), Hm.obj.rt(rs, ss)) : {Nu.Homes(_, Ls.Parts.objs(ps)) == Objs(All(rs, ss, ps)) : List<&2, Nb.Part>}
  Equal.cong(List<&2, Nb.Part>, List<&2, Nb.Part>, x => Con{Nb.Part{Nt.Home.rt{}, Hm.Obj(Hm.Funs(List.append(&2, Nt.Fun, rs, ss), Hm.Exports()))}, x}, Ls.Parts.objs(ps), Objs(Homes(ps)), objs.of(ps))

# Homes and objects
# -----------------

# the functions of the home h are ts, and o is their object
def Is(-hs: List<&2, Home>, -h: Nt.Home, -o: Ob.Obj) -> Data:
  Sigma<&2, &2, Hm.Ss(), ts => K.P2({Find(hs, h) == Some{ts} : Maybe<&2, Hm.Ss()>}, {Hm.Obj(ts) == o : Ob.Obj})>

def find.if(b: Bool, +ts: Hm.Ss(), +o: Ob.Obj, -m: Maybe<&2, Ob.Obj>, -l: Maybe<&2, Hm.Ss()>, e: {Nb.Parts.find.if(b, Hm.Obj(ts), u => m) == Some{o} : Maybe<&2, Ob.Obj>},
  ih: {m == Some{o} : Maybe<&2, Ob.Obj>} -> Sigma<&2, &2, Hm.Ss(), us => K.P2({l == Some{us} : Maybe<&2, Hm.Ss()>}, {Hm.Obj(us) == o : Ob.Obj})>) ->
  Sigma<&2, &2, Hm.Ss(), us => K.P2({Find.if(b, ts, u => l) == Some{us} : Maybe<&2, Hm.Ss()>}, {Hm.Obj(us) == o : Ob.Obj})>:
  match b:
    case True{}:
      (ts, ({==}, K.some.inj(Ob.Obj, Hm.Obj(ts), o, e)))
    case False{}:
      ih(e)

def find(hs: List<&2, Home>, +h: Nt.Home, +o: Ob.Obj, e: {Nb.Parts.find(Objs(hs), h) == Some{o} : Maybe<&2, Ob.Obj>}) -> Is(hs, h, o):
  match hs:
    case Nil{}:
      K.none.some(Ob.Obj, Is(Nil{}, h, o), o, e)
    case Con{Home{+i, +ts}, +rest}:
      find.if(Nb.Home.is_eq(h, i), ts, o, Nb.Parts.find(Objs(rest), h), Find(rest, h), e, x => find(rest, h, o, x))

def found.if(b: Bool, +ts: Hm.Ss(), +us: Hm.Ss(), -m: Maybe<&2, Ob.Obj>, -l: Maybe<&2, Hm.Ss()>, e: {Find.if(b, ts, u => l) == Some{us} : Maybe<&2, Hm.Ss()>}, ih: {l == Some{us} : Maybe<&2, Hm.Ss()>} -> {m == Some{Hm.Obj(us)} : Maybe<&2, Ob.Obj>}) ->
  {Nb.Parts.find.if(b, Hm.Obj(ts), u => m) == Some{Hm.Obj(us)} : Maybe<&2, Ob.Obj>}:
  match b:
    case True{}:
      Equal.cong(Hm.Ss(), Maybe<&2, Ob.Obj>, x => Some{Hm.Obj(x)}, ts, us, K.some.inj(Hm.Ss(), ts, us, e))
    case False{}:
      ih(e)

def found(hs: List<&2, Home>, +h: Nt.Home, +us: Hm.Ss(), e: {Find(hs, h) == Some{us} : Maybe<&2, Hm.Ss()>}) -> {Nb.Parts.find(Objs(hs), h) == Some{Hm.Obj(us)} : Maybe<&2, Ob.Obj>}:
  match hs:
    case Nil{}:
      K.none.some(Hm.Ss(), {None{} == Some{Hm.Obj(us)} : Maybe<&2, Ob.Obj>}, us, e)
    case Con{Home{+i, +ts}, +rest}:
      found.if(Nb.Home.is_eq(h, i), ts, us, Nb.Parts.find(Objs(rest), h), Find(rest, h), e, x => found(rest, h, us, x))

# Homes that are there once
# -------------------------

def side.refl(s: Nt.Side) -> {Nt.Side.is_eq(s, s) == True{} : Bool}:
  match s:
    case Nt.Side.call{}:
      {==}
    case Nt.Side.value{}:
      {==}
    case Nt.Side.tree{}:
      {==}

def home.refl(h: Nt.Home) -> {Nt.Home.is_eq(h, h) == True{} : Bool}:
  match h:
    case Nt.Home.rt{}:
      {==}
    case Nt.Home.def{+s, +k}:
      K.and.i(Nt.Side.is_eq(s, s) && Sd.Name.is_eq(k, k), True{}, K.and.i(Nt.Side.is_eq(s, s), Sd.Name.is_eq(k, k), side.refl(s), Np.name.refl(k)), {==})

def home.no.if(b: Bool, +g: Nt.Home, +h: Nt.Home, n: {Nt.Home.is_eq(g, h) == False{} : Bool}, e: {Nb.Home.is_eq(g, h) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Equal.trans(Bool, True{}, Nt.Home.is_eq(g, g), False{}, Equal.sym(Bool, Nt.Home.is_eq(g, g), True{}, home.refl(g)),
        (%Equal.sym(Nt.Home, g, h, O.home.eq(g, h, Lt.is.eq(Lk.Home.cmp(g, h), e))) : {Nt.Home.is_eq(g, _) == False{} : Bool}; n))
    case False{}:
      {==}

# two homes that differ for Native differ for the linker
def home.no(+g: Nt.Home, +h: Nt.Home, n: {Nt.Home.is_eq(g, h) == False{} : Bool}) -> {Nb.Home.is_eq(g, h) == False{} : Bool}:
  home.no.if(Nb.Home.is_eq(g, h), g, h, n, {==})

def or.l(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      {==}

def or.r(a: Bool, +b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      K.ft({b == False{} : Bool}, h)
    case False{}:
      h

# hs has for each home of ps its functions
def Each(ps: List<&2, Nt.Part>, +hs: List<&2, Home>) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Nt.Part{+h, fs}, rest}:
      K.P2({Find(hs, h) == Some{Hm.Funs(fs, Nil{})} : Maybe<&2, Hm.Ss()>}, Each(rest, hs))

def each.more(ps: List<&2, Nt.Part>, +hs: List<&2, Home>, +h: Nt.Home, +ts: Hm.Ss(), +n: {Nt.Parts.has(ps, h) == False{} : Bool}, e: Each(ps, hs)) -> Each(ps, Con{Home{h, ts}, hs}):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Nt.Part{+i, +fs}, +rest}:
      (e1, e2) = e
      ((%Equal.sym(Bool, Nb.Home.is_eq(i, h), False{}, home.no(i, h, or.l(Nt.Home.is_eq(i, h), Nt.Parts.has(rest, h), n))) : {Find.if(_, ts, u => Find(hs, i)) == Some{Hm.Funs(fs, Nil{})} : Maybe<&2, Hm.Ss()>}; e1),
        each.more(rest, hs, h, ts, or.r(Nt.Home.is_eq(i, h), Nt.Parts.has(rest, h), n), e2))

def here(+h: Nt.Home, +ts: Hm.Ss(), +hs: List<&2, Home>) -> {Find(Con{Home{h, ts}, hs}, h) == Some{ts} : Maybe<&2, Hm.Ss()>}:
  %Equal.sym(Cmp, Lk.Home.cmp(h, h), EQ{}, O.home.refl(h)) : {Find.if(Cmp.is_eq(_), ts, u => Find(hs, h)) == Some{ts} : Maybe<&2, Hm.Ss()>}
  {==}

# the three parts of Parts.are_named
def named.no(+h: Nt.Home, +fs: List<&2, Nt.Fun>, +rest: List<&2, Nt.Part>, n: {Nt.Parts.are_named(Con{Nt.Part{h, fs}, rest}) == True{} : Bool}) -> {Nt.Parts.has(rest, h) == False{} : Bool}:
  K.not.t(Nt.Parts.has(rest, h), K.and.l(Bool.not(Nt.Parts.has(rest, h)), Nt.Fun.are_of(fs, h, 0n), K.and.l(Bool.not(Nt.Parts.has(rest, h)) && Nt.Fun.are_of(fs, h, 0n), Nt.Parts.are_named(rest), n)))

def named.of(+h: Nt.Home, +fs: List<&2, Nt.Fun>, +rest: List<&2, Nt.Part>, n: {Nt.Parts.are_named(Con{Nt.Part{h, fs}, rest}) == True{} : Bool}) -> {Nt.Fun.are_of(fs, h, 0n) == True{} : Bool}:
  K.and.r(Bool.not(Nt.Parts.has(rest, h)), Nt.Fun.are_of(fs, h, 0n), K.and.l(Bool.not(Nt.Parts.has(rest, h)) && Nt.Fun.are_of(fs, h, 0n), Nt.Parts.are_named(rest), n))

def named.rest(+h: Nt.Home, +fs: List<&2, Nt.Fun>, +rest: List<&2, Nt.Part>, n: {Nt.Parts.are_named(Con{Nt.Part{h, fs}, rest}) == True{} : Bool}) -> {Nt.Parts.are_named(rest) == True{} : Bool}:
  K.and.r(Bool.not(Nt.Parts.has(rest, h)) && Nt.Fun.are_of(fs, h, 0n), Nt.Parts.are_named(rest), n)

def each(ps: List<&2, Nt.Part>, +n: {Nt.Parts.are_named(ps) == True{} : Bool}) -> Each(ps, Homes(ps)):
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
      K.P2({Maybe.is_some(&2, Ob.Obj, Nb.Parts.find(qs, h)) == False{} : Bool}, Apart(rest, qs))

def apart.none(ps: List<&2, Nt.Part>) -> Apart(ps, Nil{}):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Nt.Part{_, _}, +rest}:
      ({==}, apart.none(rest))

def apart.more(ps: List<&2, Nt.Part>, +qs: List<&2, Nb.Part>, +h: Nt.Home, +o: Ob.Obj, +n: {Nt.Parts.has(ps, h) == False{} : Bool}, a: Apart(ps, qs)) -> Apart(ps, Con{Nb.Part{h, o}, qs}):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Nt.Part{+i, _}, +rest}:
      (a1, a2) = a
      ((%Equal.sym(Bool, Nb.Home.is_eq(i, h), False{}, home.no(i, h, or.l(Nt.Home.is_eq(i, h), Nt.Parts.has(rest, h), n))) : {Maybe.is_some(&2, Ob.Obj, Nb.Parts.find.if(_, o, u => Nb.Parts.find(qs, i))) == False{} : Bool}; a1),
        apart.more(rest, qs, h, o, or.r(Nt.Home.is_eq(i, h), Nt.Parts.has(rest, h), n), a2))

def not.of(b: Bool, h: {b == False{} : Bool}) -> {Bool.not(b) == True{} : Bool}:
  match b:
    case True{}:
      K.ft({False{} == True{} : Bool}, h)
    case False{}:
      {==}

def new.of(ps: List<&2, Nt.Part>, +qs: List<&2, Nb.Part>, +n: {Nt.Parts.are_named(ps) == True{} : Bool}, a: Apart(ps, qs)) -> {Nb.Parts.are_new(Ls.Parts.objs(ps), qs) == True{} : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{Nt.Part{+h, +fs}, +rest}:
      (a1, a2) = a
      +o = Ob.Obj.of(fs)
      +b = Maybe.is_some(&2, Ob.Obj, Nb.Parts.find(qs, h))
      K.and.i(Bool.not(b), Nb.Parts.are_new(Ls.Parts.objs(rest), Con{Nb.Part{h, o}, qs}), not.of(b, a1),
        new.of(rest, Con{Nb.Part{h, o}, qs}, named.rest(h, fs, rest, n), apart.more(rest, qs, h, o, named.no(h, fs, rest, n), a2)))

# the homes ps, after the runtime with the functions gs and the object o
def new(+ps: List<&2, Nt.Part>, +gs: List<&2, Nt.Fun>, +o: Ob.Obj, +n: {Nt.Parts.are_named(Con{Nt.Part{Nt.Home.rt{}, gs}, ps}) == True{} : Bool}) -> {Nb.Parts.are_new(Ls.Parts.objs(ps), [Nb.Part{Nt.Home.rt{}, o}]) == True{} : Bool}:
  new.of(ps, [Nb.Part{Nt.Home.rt{}, o}], named.rest(Nt.Home.rt{}, gs, ps, n), apart.more(ps, Nil{}, Nt.Home.rt{}, o, named.no(Nt.Home.rt{}, gs, ps, n), apart.none(ps)))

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

# Non-empty slots in homes
# ------------------------

def Non_empty(hs: List<&2, Home>) -> Bool:
  match hs:
    case Nil{}:
      True{}
    case Con{Home{_, ts}, rest}:
      Hm.Non_empty(ts) && Non_empty(rest)

def non_empty.homes(ps: List<&2, Nt.Part>) -> {Non_empty(Homes(ps)) == True{} : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{Nt.Part{_, +fs}, +rest}:
      K.and.i(Hm.Non_empty(Hm.Funs(fs, Nil{})), Non_empty(Homes(rest)), Hm.non_empty.funs(fs, Nil{}, {==}), non_empty.homes(rest))

def non_empty.all(+rs: List<&2, Nt.Fun>, +ss: List<&2, Nt.Fun>, +ps: List<&2, Nt.Part>) -> {Non_empty(All(rs, ss, ps)) == True{} : Bool}:
  K.and.i(Hm.Non_empty(Hm.Funs(List.append(&2, Nt.Fun, rs, ss), Hm.Exports())), Non_empty(Homes(ps)),
    Hm.non_empty.funs(List.append(&2, Nt.Fun, rs, ss), Hm.Exports(), {==}), non_empty.homes(ps))

def non_empty.find.if(b: Bool, +ts: Hm.Ss(), +us: Hm.Ss(), -l: Maybe<&2, Hm.Ss()>, ht: {Hm.Non_empty(ts) == True{} : Bool}, e: {Find.if(b, ts, u => l) == Some{us} : Maybe<&2, Hm.Ss()>},
  ih: {l == Some{us} : Maybe<&2, Hm.Ss()>} -> {Hm.Non_empty(us) == True{} : Bool}) -> {Hm.Non_empty(us) == True{} : Bool}:
  match b:
    case True{}:
      %K.some.inj(Hm.Ss(), ts, us, e) : {Hm.Non_empty(_) == True{} : Bool}
      ht
    case False{}:
      ih(e)

def non_empty.find(hs: List<&2, Home>, +h: Nt.Home, +us: Hm.Ss(), +hne: {Non_empty(hs) == True{} : Bool}, e: {Find(hs, h) == Some{us} : Maybe<&2, Hm.Ss()>}) -> {Hm.Non_empty(us) == True{} : Bool}:
  match hs:
    case Nil{}:
      K.none.some(Hm.Ss(), {Hm.Non_empty(us) == True{} : Bool}, us, e)
    case Con{Home{+i, +ts}, +rest}:
      non_empty.find.if(Nb.Home.is_eq(h, i), ts, us, Find(rest, h), K.and.l(Hm.Non_empty(ts), Non_empty(rest), hne), e,
        x => non_empty.find(rest, h, us, K.and.r(Hm.Non_empty(ts), Non_empty(rest), hne), x))
