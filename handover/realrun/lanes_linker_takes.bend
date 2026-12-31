# When the linker takes a program for many lanes
# ===============================================
#
# Program.code of ../group.bend gives a code when the frames fit, no two bodies have the same name, the labels have their room and the words are fewer than the host takes. Each of the four can be computed for a real program,
# where the whole code is too long to compute.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../shared/label.bend as Lb
import ../../../shared/place.bend as Pl
import ../../../shared/proofs/place_names.bend as Pn
import ../../Code/impl.bend as Cd
import ../../Machine/impl.bend as Ma
import ../../Link/impl.bend as Lin
import ../../Link/proofs/fit_sizes.bend as Z
import ../../Link/proofs/nums.bend as Nu
import ../../Link/proofs/prog_ok.bend as Pk
import ../group.bend as Bg
import ./lanes_linked.bend as Lk

def Name() -> Data:
  List<&2, Word(8n)>

def Bodies() -> Data:
  List<&2, Cd.Body>

# Names
# -----

def Keys(bs: List<&2, Cd.Body>) -> List<&2, Name()>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{b, rest}:
      Con{Lin.Body.key(b), Keys(rest)}

def Far(ks: List<&2, Name()>, +k: Name()) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{j, rest}:
      Bool.not(Sd.Name.is_eq(k, j)) && Far(rest, k)

def Apart(ks: List<&2, Name()>) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{+k, +rest}:
      Far(rest, k) && Apart(rest)

def far(bs: Bodies(), +k: Name(), +h: {Far(Keys(bs), k) == True{} : Bool}) -> Nu.KeyAbsent(bs, k):
  match bs:
    case Nil{}:
      Unit{}
    case Con{Cd.Body{+f, _, _, _}, +rest}:
      +a = Bool.not(Sd.Name.is_eq(k, Lin.Fn.key(f)))
      (K.not.t(Sd.Name.is_eq(k, Lin.Fn.key(f)), K.and.l(a, Far(Keys(rest), k), h)), far(rest, k, K.and.r(a, Far(Keys(rest), k), h)))

def distinct(bs: Bodies(), +h: {Apart(Keys(bs)) == True{} : Bool}) -> Nu.DistinctKeys(bs):
  match bs:
    case Nil{}:
      Unit{}
    case Con{Cd.Body{+f, _, _, _}, +rest}:
      +a = Far(Keys(rest), Lin.Fn.key(f))
      (far(rest, Lin.Fn.key(f), K.and.l(a, Apart(Keys(rest)), h)), distinct(rest, K.and.r(a, Apart(Keys(rest)), h)))

# The code
# --------

def Few(+bs: Bodies(), +forks: Bool, +lim: U32) -> Data:
  {Nat.is_le(Nat.add(5n, Z.Lens(Lk.All(bs, forks))), U32.to_nat(lim)) == True{} : Bool}

def Code(+all: Bodies(), +n: U32, +ps: Pl.Places) -> List<&2, U32>:
  Con{U32.or(Ma.Op.number(Ma.Op.go{}), 1280), Con{5, Con{0, Con{U32.add(6, 83), Con{U32.mul(2, n), Lin.Bodies.link(all, ps, Lin.Labels.of(all, Lb.Labels.none()))}}}}}

def bind(m: Maybe<&2, Pl.Places>, +all: Bodies(), +n: U32, +ps: Pl.Places, +lim: U32, u: {m == Some{ps} : Maybe<&2, Pl.Places>}, +f: {Lin.Labels.fit(Lin.Labels.of(all, Lb.Labels.none())) == True{} : Bool},
  +w: {Nat.is_le(Nat.add(5n, Z.Lens(all)), U32.to_nat(lim)) == True{} : Bool}) ->
  {Maybe.bind(&2, List<&2, U32>, List<&2, U32>, Lin.Bodies.code.placed(m, all, n), ws => Lin.Code.fit.in(Bg.Code.skip(Bg.Code.head(ws)), lim)) == Some{Code(all, n, ps)} : Maybe<&2, List<&2, U32>>}:
  +ls = Lin.Labels.of(all, Lb.Labels.none())
  +cc = Code(all, n, ps)
  %Equal.sym(Maybe<&2, Pl.Places>, m, Some{ps}, u) : {Maybe.bind(&2, List<&2, U32>, List<&2, U32>, Lin.Bodies.code.placed(_, all, n), ws => Lin.Code.fit.in(Bg.Code.skip(Bg.Code.head(ws)), lim)) == Some{cc} : Maybe<&2, List<&2, U32>>}
  %Equal.sym(Bool, Lin.Labels.fit(ls), True{}, f) : {Maybe.bind(&2, List<&2, U32>, List<&2, U32>, Lin.Bodies.code.if(_, all, ps, ls, n), ws => Lin.Code.fit.in(Bg.Code.skip(Bg.Code.head(ws)), lim)) == Some{cc} : Maybe<&2, List<&2, U32>>}
  %Equal.sym(Nat, List.length(&2, U32, Lin.Bodies.link(all, ps, ls)), Z.Lens(all), Z.link.lens(all, ps, ls)) :
    {Bool.pick(Maybe<&2, List<&2, U32>>, Nat.is_le(Nat.add(5n, _), U32.to_nat(lim)), Some{cc}, None{}) == Some{cc} : Maybe<&2, List<&2, U32>>}
  %Equal.sym(Bool, Nat.is_le(Nat.add(5n, Z.Lens(all)), U32.to_nat(lim)), True{}, w) : {Bool.pick(Maybe<&2, List<&2, U32>>, _, Some{cc}, None{}) == Some{cc} : Maybe<&2, List<&2, U32>>}
  {==}

def unique(+all: Bodies(), +h: {Apart(Keys(all)) == True{} : Bool}) -> {Lin.Bodies.unique(all, Pl.Places.none()) == Some{Pl.Places.adds(Lin.Bodies.parts(all), Pl.Places.none())} : Maybe<&2, Pl.Places>}:
  +ps = Pl.Places.adds(Lin.Bodies.parts(all), Pl.Places.none())
  %Pk.keys.to.places.distinct(all, distinct(all, h)) : {Lin.Bodies.unique(all, Pl.Places.none()) == Bool.pick(Maybe<&2, Pl.Places>, _, Some{ps}, None{}) : Maybe<&2, Pl.Places>}
  Pk.bodies.unique(all, Pl.Places.none(), Nm.Trie.empty{}, Pn.Domain.none{{==}, {==}})

# LEMMA: the linker takes the program. lim: the most values of a function that the compiler allows
def taken(+bs: Bodies(), +forks: Bool, +lim: U32, +top: {Nat.is_le(Lk.Top(bs), U32.to_nat(Lk.Cap(lim))) == True{} : Bool}, +names: {Apart(Keys(Lk.All(bs, forks))) == True{} : Bool},
  +labels: {Lin.Labels.fit(Lk.Labels(bs, forks)) == True{} : Bool}, +few: Few(bs, forks, Lin.Code.limit())) ->
  {Bg.Program.code(bs, forks, Lk.Top(bs), lim) == Some{Code(Lk.All(bs, forks), U32.from_nat(Lk.Top(bs)), Lk.Places(bs, forks))} : Maybe<&2, List<&2, U32>>}:
  +n = U32.from_nat(Lk.Top(bs))
  +cc = Code(Lk.All(bs, forks), n, Lk.Places(bs, forks))
  %Equal.sym(Bool, Nat.is_le(Lk.Top(bs), U32.to_nat(Lk.Cap(lim))), True{}, top) : {Bg.Program.code.go(_, forks, bs, n) == Some{cc} : Maybe<&2, List<&2, U32>>}
  bind(Lin.Bodies.unique(Lk.All(bs, forks), Pl.Places.none()), Lk.All(bs, forks), n, Lk.Places(bs, forks), Lin.Code.limit(), unique(Lk.All(bs, forks), names), labels, few)
