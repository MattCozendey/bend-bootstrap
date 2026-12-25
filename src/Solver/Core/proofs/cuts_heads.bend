import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/Prims/proofs/kit.bend as Nr
import ../../spec.bend as D
import ../../impl.bend as S
import ../solver_laws.bend as Sl
import ./cuts.bend as Cu
import ./heads.bend as He

# The cut with heads
# ==================
#
# A def that the core did not have to unfold can be a head (./heads.bend) in the book that it is asked about.
# Then the book is the same for each body of that def, so the holes among the heads are no choices: a cut
# speaks only of the holes whose bodies the letter rests on. The letter is of the book with the heads: with a
# body in place of a head the core may still accept the def.

def Name() -> Data:
  List<&2, Word(8n)>

def Names.without.if(gone: Bool, k: Name(), rest: List<&2, Name()>) -> List<&2, Name()>:
  match gone:
    case True{}:
      rest
    case False{}:
      Con{k, rest}

# the names of ks that are not in hs
def Names.without(ks: List<&2, Name()>, +hs: List<&2, Name()>) -> List<&2, Name()>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{+k, rest}:
      Names.without.if(Th.Names.has(hs, k), k, Names.without(rest, hs))

def clash(-P: Type, +j: Name(), +k: Name(), +hs: List<&2, Name()>, -a: Bool, eq: {Sd.Name.is_eq(j, k) == True{} : Bool}, ej: {Th.Names.has(hs, j) == a : Bool}, ek: {Th.Names.has(hs, k) == Bool.not(a) : Bool}, no: @e: {a == Bool.not(a) : Bool} -> P) -> P:
  no(Equal.trans(Bool, a, Th.Names.has(hs, j), Bool.not(a), Equal.sym(Bool, Th.Names.has(hs, j), a, ej),
    (%Equal.sym(Name(), j, k, Nr.name.eq(j, k, eq)) : {Th.Names.has(hs, _) == Bool.not(a) : Bool}; ek)))

def without_step(a: Bool, q: Bool, b: Bool, +j: Name(), +k: Name(), +hs: List<&2, Name()>, -W: List<&2, Name()>, +R: Bool, ea: {Th.Names.has(hs, j) == a : Bool}, +eq: {Sd.Name.is_eq(j, k) == q : Bool}, eb: {Th.Names.has(hs, k) == b : Bool},
  ih: {Th.Names.has(W, k) == Bool.and(R, Bool.not(b)) : Bool}) -> {Th.Names.has(Names.without.if(a, j, W), k) == Bool.and(Bool.or(q, R), Bool.not(b)) : Bool}:
  match a q b:
    case False{} True{} False{}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), True{}, eq) : {Bool.or(_, Th.Names.has(W, k)) == True{} : Bool}
      {==}
    case False{} True{} True{}:
      clash({Bool.or(Sd.Name.is_eq(j, k), Th.Names.has(W, k)) == False{} : Bool}, j, k, hs, False{}, eq, ea, eb, e => K.ff({Bool.or(Sd.Name.is_eq(j, k), Th.Names.has(W, k)) == False{} : Bool}, e))
    case False{} False{} False{}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, eq) : {Bool.or(_, Th.Names.has(W, k)) == Bool.and(R, True{}) : Bool}
      ih
    case False{} False{} True{}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, eq) : {Bool.or(_, Th.Names.has(W, k)) == Bool.and(R, False{}) : Bool}
      ih
    case True{} True{} True{}:
      Equal.trans(Bool, Th.Names.has(W, k), Bool.and(R, False{}), False{}, ih, K.and.f(R))
    case True{} True{} False{}:
      clash({Th.Names.has(W, k) == True{} : Bool}, j, k, hs, True{}, eq, ea, eb, e => K.ff({Th.Names.has(W, k) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, e)))
    case True{} False{} False{}:
      ih
    case True{} False{} True{}:
      ih

def without_has(ks: List<&2, Name()>, +hs: List<&2, Name()>, +k: Name()) -> {Th.Names.has(Names.without(ks, hs), k) == Bool.and(Th.Names.has(ks, k), Bool.not(Th.Names.has(hs, k))) : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      without_step(Th.Names.has(hs, j), Sd.Name.is_eq(j, k), Th.Names.has(hs, k), j, k, hs, Names.without(rest, hs), Th.Names.has(rest, k), {==}, {==}, {==}, without_has(rest, hs, k))

# The same book
# -------------

def Defs.tail(ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

def Defs.body(ds: List<&2, Bk.Def>) -> Bk.Term:
  match ds:
    case Con{Bk.Def{_, _, v, _}, _}:
      v
    case Nil{}:
      Bk.Term.Efq{}

# one def: a: it is kept, b: it is a head
def headed_def(a: Bool, b: Bool, +plain: Bool, +hs: List<&2, Name()>, +k: Name(), +T: Bk.Term, +v1: Bk.Term, +v2: Bk.Term, +o: Bool, +eb: {Th.Names.has(hs, k) == b : Bool},
  +r1: List<&2, Bk.Def>, +r2: List<&2, Bk.Def>, +s1: List<&2, Bk.Def>, +s2: List<&2, Bk.Def>,
  +e: {D.Defs.keep.if(Bool.and(a, Bool.not(b)), Bk.Def{k, T, v1, o}, r1) == D.Defs.keep.if(Bool.and(a, Bool.not(b)), Bk.Def{k, T, v2, o}, r2) : List<&2, Bk.Def>},
  ih: @e: {r1 == r2 : List<&2, Bk.Def>} -> {He.Defs.heads(s1, hs, plain) == He.Defs.heads(s2, hs, plain) : List<&2, Bk.Def>}) ->
  {He.Defs.heads(D.Defs.keep.if(a, Bk.Def{k, T, v1, o}, s1), hs, plain) == He.Defs.heads(D.Defs.keep.if(a, Bk.Def{k, T, v2, o}, s2), hs, plain) : List<&2, Bk.Def>}:
  match a b:
    case False{} False{}:
      ih(e)
    case False{} True{}:
      ih(e)
    case True{} True{}:
      %ih(e) : {Con{He.Def.head(Th.Names.has(hs, k), plain, k, T, v1, o), He.Defs.heads(s1, hs, plain)} == Con{He.Def.head(Th.Names.has(hs, k), plain, k, T, v2, o), _} : List<&2, Bk.Def>}
      %Equal.sym(Bool, Th.Names.has(hs, k), True{}, eb) : {Con{He.Def.head(_, plain, k, T, v1, o), He.Defs.heads(s1, hs, plain)} == Con{He.Def.head(_, plain, k, T, v2, o), He.Defs.heads(s1, hs, plain)} : List<&2, Bk.Def>}
      {==}
    case True{} False{}:
      %ih(Equal.cong(List<&2, Bk.Def>, List<&2, Bk.Def>, x => Defs.tail(x), Con{Bk.Def{k, T, v1, o}, r1}, Con{Bk.Def{k, T, v2, o}, r2}, e)) :
        {Con{He.Def.head(Th.Names.has(hs, k), plain, k, T, v1, o), He.Defs.heads(s1, hs, plain)} == Con{He.Def.head(Th.Names.has(hs, k), plain, k, T, v2, o), _} : List<&2, Bk.Def>}
      %(Equal.cong(List<&2, Bk.Def>, Bk.Term, x => Defs.body(x), Con{Bk.Def{k, T, v1, o}, r1}, Con{Bk.Def{k, T, v2, o}, r2}, e)) :
        {Con{He.Def.head(Th.Names.has(hs, k), plain, k, T, v1, o), He.Defs.heads(s1, hs, plain)} == Con{He.Def.head(Th.Names.has(hs, k), plain, k, T, _, o), He.Defs.heads(s1, hs, plain)} : List<&2, Bk.Def>}
      {==}

# when the kept defs that are no heads agree, so do the kept defs with the heads
def headed(ds: List<&2, Bk.Def>, +open: List<&2, Name()>, +ks: List<&2, Name()>, +hs: List<&2, Name()>, +plain: Bool, +w1: List<&2, Bk.Term>, +w2: List<&2, Bk.Term>,
  +e: {D.Defs.keep(D.Defs.fill(ds, open, w1), Names.without(ks, hs)) == D.Defs.keep(D.Defs.fill(ds, open, w2), Names.without(ks, hs)) : List<&2, Bk.Def>}) ->
  {He.Defs.heads(D.Defs.keep(D.Defs.fill(ds, open, w1), ks), hs, plain) == He.Defs.heads(D.Defs.keep(D.Defs.fill(ds, open, w2), ks), hs, plain) : List<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +ks0 = Names.without(ks, hs)
      +v1 = D.World.body(open, w1, k, v)
      +v2 = D.World.body(open, w2, k, v)
      +r1 = D.Defs.keep(D.Defs.fill(rest, open, w1), ks0)
      +r2 = D.Defs.keep(D.Defs.fill(rest, open, w2), ks0)
      headed_def(Th.Names.has(ks, k), Th.Names.has(hs, k), plain, hs, k, T, v1, v2, o, {==}, r1, r2, D.Defs.keep(D.Defs.fill(rest, open, w1), ks), D.Defs.keep(D.Defs.fill(rest, open, w2), ks),
        (%without_has(ks, hs, k) : {D.Defs.keep.if(_, Bk.Def{k, T, v1, o}, r1) == D.Defs.keep.if(_, Bk.Def{k, T, v2, o}, r2) : List<&2, Bk.Def>}; e),
        e => headed(rest, open, ks, hs, plain, w1, w2, e))

# the kept part of the book of a world, with the heads
def Cut.book(i: S.Instance, w: List<&2, Bk.Term>, ks: List<&2, Name()>, hs: List<&2, Name()>, plain: Bool) -> List<&2, Bk.Def>:
  He.Defs.heads(D.Defs.keep(D.Instance.fill(i, w), ks), hs, plain)

def Cut.choices(i: S.Instance, w: List<&2, Bk.Term>, ks: List<&2, Name()>, hs: List<&2, Name()>) -> List<&2, Sl.Choice>:
  Cu.Cut.choices(i, w, Names.without(ks, hs))

# each world with the bodies that w has for the holes of ks that are no heads gives the same book
def same(i: S.Instance, +w: List<&2, Bk.Term>, +w2: List<&2, Bk.Term>, +ks: List<&2, Name()>, +hs: List<&2, Name()>, +plain: Bool, +h: {Cu.Cut.once(i) == True{} : Bool}, c: Sl.Choices.In(i, w2, Cut.choices(i, w, ks, hs))) ->
  {Cut.book(i, w, ks, hs, plain) == Cut.book(i, w2, ks, hs, plain) : List<&2, Bk.Def>}:
  match i:
    case S.Instance{+ds, +open}:
      headed(ds, open, ks, hs, plain, w, w2, Cu.kept_same(S.Instance{ds, open}, w, w2, Names.without(ks, hs), h, c))

# so the letter that the core gave for k in one try is that of each such world
def tried(+i: S.Instance, +w: List<&2, Bk.Term>, +ks: List<&2, Name()>, +hs: List<&2, Name()>, +plain: Bool, -k: Name(), -b: Word(8n), +h: {Cu.Cut.once(i) == True{} : Bool}, told: Cu.Rest(Cut.book(i, w, ks, hs, plain), ks, k, b)) ->
  @+w2: List<&2, Bk.Term> -> Sl.Choices.In(i, w2, Cut.choices(i, w, ks, hs)) -> Cu.Rest(Cut.book(i, w2, ks, hs, plain), ks, k, b):
  +w2 => c => (%same(i, w, w2, ks, hs, plain, h, c) : Cu.Rest(_, ks, k, b); told)
