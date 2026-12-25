import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../impl.bend as S
import ../impl.bend as C
import ../laws.bend as L
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ./solver_check.bend as Ck
import ./solver_every.bend as E

# What a run of a part tells
# ==========================

def Defs() -> Data:
  List<&2, Bk.Def>

def Bytes() -> Data:
  List<&2, Word(8n)>

def after(n: Nat, ds: Defs()) -> Defs():
  match n ds:
    case 0n ds:
      ds
    case 1n+_ Nil{}:
      Nil{}
    case 1n+m Con{_, rest}:
      after(m, rest)

def after_succ(n: Nat, ds: Defs(), +d: Bk.Def, +rest: Defs(), h: {after(n, ds) == Con{d, rest} : Defs()}) -> {after(1n+n, ds) == rest : Defs()}:
  match n ds:
    case 0n Nil{}:
      K.ff({after(1n, Nil{}) == rest : Defs()}, Equal.cong(Defs(), Bool, xs => Nat.is_gt(List.length(&2, Bk.Def, xs), 0n), Nil{}, Con{d, rest}, h))
    case 0n Con{x, xs}:
      Equal.cong(Defs(), Defs(), ys => after(1n, ys), Con{x, xs}, Con{d, rest}, h)
    case 1n+m Nil{}:
      K.ff({after(2n+m, Nil{}) == rest : Defs()}, Equal.cong(Defs(), Bool, xs => Nat.is_gt(List.length(&2, Bk.Def, xs), 0n), Nil{}, Con{d, rest}, h))
    case 1n+m Con{_, xs}:
      after_succ(m, xs, d, rest, h)

def after_get(n: Nat, ds: Defs(), +d: Bk.Def, +rest: Defs(), h: {after(n, ds) == Con{d, rest} : Defs()}) -> {List.get(&2, Bk.Def, ds, n) == Some{d} : Maybe<&2, Bk.Def>}:
  match n ds:
    case 0n Nil{}:
      K.ff({List.get(&2, Bk.Def, Nil{}, 0n) == Some{d} : Maybe<&2, Bk.Def>}, Equal.cong(Defs(), Bool, xs => Nat.is_gt(List.length(&2, Bk.Def, xs), 0n), Nil{}, Con{d, rest}, h))
    case 0n Con{x, xs}:
      Equal.cong(Defs(), Maybe<&2, Bk.Def>, ys => List.get(&2, Bk.Def, ys, 0n), Con{x, xs}, Con{d, rest}, h)
    case 1n+m Nil{}:
      K.ff({List.get(&2, Bk.Def, Nil{}, 1n+m) == Some{d} : Maybe<&2, Bk.Def>}, Equal.cong(Defs(), Bool, xs => Nat.is_gt(List.length(&2, Bk.Def, xs), 0n), Nil{}, Con{d, rest}, h))
    case 1n+m Con{_, xs}:
      after_get(m, xs, d, rest, h)

def length_succ(-ds: Defs(), +rest: Defs(), +from: Nat, h: {1n+Nat.add(List.length(&2, Bk.Def, rest), from) == List.length(&2, Bk.Def, ds) : Nat}) ->
  {Nat.add(List.length(&2, Bk.Def, rest), 1n+from) == List.length(&2, Bk.Def, ds) : Nat}:
  %Equal.sym(Nat, Nat.add(List.length(&2, Bk.Def, rest), 1n+from), 1n+Nat.add(List.length(&2, Bk.Def, rest), from), K.add.succ(List.length(&2, Bk.Def, rest), from)) :
    {_ == List.length(&2, Bk.Def, ds) : Nat}
  h

# What is known of a book
# -----------------------

# each def that is not accepted has a letter that says so
def Whys(-ds: Defs(), why: List<&2, V.Why>) -> Data:
  Sp.Every(V.Why, why, w => Sp.Why.Ok(ds, w))

# one of the refused defs has the name k
def Whys.has(why: List<&2, V.Why>, +k: List<&2, Word(8n)>) -> Bool:
  match why:
    case Nil{}:
      False{}
    case Con{V.Why{_, n, _}, rest}:
      Bool.or(Sd.Name.is_eq(n, k), Whys.has(rest, k))

# the core said 1 of the def at the index j, or it is among the refused ones
type Judged<-ds: Defs(), -why: List<&2, V.Why>, -j: Nat> is Data:
  Judged.one{f: L.Found<ds, j>}
  Judged.no{d: Bk.Def, get: {List.get(&2, Bk.Def, ds, j) == Some{d} : Maybe<&2, Bk.Def>}, h: {Whys.has(why, L.Def.name(d)) == True{} : Bool}}

def AllJudged(-ds: Defs(), -why: List<&2, V.Why>, n: Nat) -> Data:
  match n:
    case 0n:
      Unit
    case 1n++p:
      Sp.And<Judged<ds, why, p>, AllJudged(ds, why, p)>

# when the run is sure, each of the first defs is judged
def Clean(sure: Bool, -ds: Defs(), -why: List<&2, V.Why>, from: Nat) -> Data:
  match sure:
    case True{}:
      AllJudged(ds, why, from)
    case False{}:
      Unit

# the def at the index from on, what is known of the ones before them
type Of<-ds: Defs(), -rest: Defs(), -from: Nat, -why: List<&2, V.Why>, -clean: Bool> is Data:
  Of{
    er: {after(from, ds) == rest : Defs()}, en: {Nat.add(List.length(&2, Bk.Def, rest), from) == List.length(&2, Bk.Def, ds) : Nat},
    ew: Whys(ds, why), ec: Clean(clean, ds, why, from)}

type Heard.Of<-ds: Defs(), -why: List<&2, V.Why>, -clean: Bool> is Data:
  Heard.Of{ew: Whys(ds, why), ec: Clean(clean, ds, why, List.length(&2, Bk.Def, ds))}

def Heard.Ok(-ds: Defs(), x: V.Heard) -> Data:
  match x:
    case V.Heard{why, clean}:
      Heard.Of<ds, why, clean>

def judged_more(-ds: Defs(), +w: V.Why, +why: List<&2, V.Why>, -j: Nat, x: Judged<ds, why, j>) -> Judged<ds, Con{w, why}, j>:
  match w x:
    case _ Judged.one{f}:
      Judged.one{f}
    case V.Why{_, +n, _} Judged.no{+d, get, h}:
      Judged.no{d, get, (%Equal.sym(Bool, Whys.has(why, L.Def.name(d)), True{}, h) : {Bool.or(Sd.Name.is_eq(n, L.Def.name(d)), _) == True{} : Bool}; K.or.t(Sd.Name.is_eq(n, L.Def.name(d))))}

def all_more(-ds: Defs(), +w: V.Why, +why: List<&2, V.Why>, n: Nat, x: AllJudged(ds, why, n)) -> AllJudged(ds, Con{w, why}, n):
  match n x:
    case 0n _:
      Unit{}
    case 1n++p Sp.And{a, b}:
      Sp.And{judged_more(ds, w, why, p, a), all_more(ds, w, why, p, b)}

def clean_next(clean: Bool, fits: Bool, one: Bool, +n: Sl.Sizes, +ds: Defs(), +d: Bk.Def, +rest: Defs(), +from: Nat, +why: List<&2, V.Why>, +bs: Bytes(), +b: Word(8n), read: Ck.Reads(ds, Sl.Commands.whole(n, ds)), eb: Ck.Is.reply(bs, n, ds),
  ef: {V.Index.fits(from) == fits : Bool}, eo: {V.Byte.is_one(b) == one : Bool}, said: Ck.Letter(bs, from, b), er: {after(from, ds) == Con{d, rest} : Defs()}, h: Clean(clean, ds, why, from)) ->
  Clean(Bool.and(clean, fits), ds, V.Why.put(Bool.and(fits, Bool.not(one)), L.Def.name(d), from, b, why), 1n+from):
  match clean fits one:
    case True{} True{} True{}:
      Sp.And{Judged.one{Ck.found_of(n, ds, from, bs, b, read, eb, ef, eo, said)}, h}
    case True{} True{} False{}:
      Sp.And{
        Judged.no{d, after_get(from, ds, d, rest, er), (%Equal.sym(Bool, Sd.Name.is_eq(L.Def.name(d), L.Def.name(d)), True{}, Np.name.refl(L.Def.name(d))) : {Bool.or(_, Whys.has(why, L.Def.name(d))) == True{} : Bool}; {==})},
        all_more(ds, V.Why{from, L.Def.name(d), b}, why, from, h)}
    case True{} False{} _:
      Unit{}
    case False{} _ _:
      Unit{}

def why_next(fits: Bool, one: Bool, +n: Sl.Sizes, +ds: Defs(), +d: Bk.Def, +rest: Defs(), +from: Nat, -why: List<&2, V.Why>, +bs: Bytes(), +b: Word(8n), read: Ck.Reads(ds, Sl.Commands.whole(n, ds)), eb: Ck.Is.reply(bs, n, ds),
  ef: {V.Index.fits(from) == fits : Bool}, eo: {V.Byte.is_one(b) == one : Bool}, said: Ck.Letter(bs, from, b), er: {after(from, ds) == Con{d, rest} : Defs()}, ew: Whys(ds, why)) ->
  Whys(ds, V.Why.put(Bool.and(fits, Bool.not(one)), L.Def.name(d), from, b, why)):
  match fits one:
    case True{} False{}:
      Sp.And{Sp.And{Sp.Def.At{d, after_get(from, ds, d, rest, er), {==}}, Sp.And{eo, Ck.told_of(n, ds, from, bs, b, read, eb, ef, said)}}, ew}
    case True{} True{}:
      ew
    case False{} _:
      ew

# The walk over the letters
# -------------------------

def no_con(-A: Type, -x: Word(8n), -xs: Bytes(), h: {Nil{} == Con{x, xs} : Bytes()}) -> A:
  K.ff(A, Equal.cong(Bytes(), Bool, ys => Nat.is_gt(List.length(&2, Word(8n), ys), 0n), Nil{}, Con{x, xs}, h))

def drop_get(n: Nat, bs: Bytes(), +b: Word(8n), +more: Bytes(), h: {V.Bytes.drop(n, bs) == Con{b, more} : Bytes()}) -> {L.Bytes.at(bs, n) == Some{b} : Maybe<&2, Word(8n)>}:
  match n bs:
    case 0n Nil{}:
      no_con({L.Bytes.at(Nil{}, 0n) == Some{b} : Maybe<&2, Word(8n)>}, b, more, h)
    case 0n Con{x, xs}:
      Equal.cong(Bytes(), Maybe<&2, Word(8n)>, ys => L.Bytes.at(ys, 0n), Con{x, xs}, Con{b, more}, h)
    case 1n+m Nil{}:
      no_con({L.Bytes.at(Nil{}, 1n+m) == Some{b} : Maybe<&2, Word(8n)>}, b, more, h)
    case 1n+m Con{_, xs}:
      drop_get(m, xs, b, more, h)

def drop_succ(n: Nat, bs: Bytes(), +b: Word(8n), +more: Bytes(), h: {V.Bytes.drop(n, bs) == Con{b, more} : Bytes()}) -> {V.Bytes.drop(1n+n, bs) == more : Bytes()}:
  match n bs:
    case 0n Nil{}:
      no_con({V.Bytes.drop(1n, Nil{}) == more : Bytes()}, b, more, h)
    case 0n Con{x, xs}:
      Equal.cong(Bytes(), Bytes(), ys => V.Bytes.drop(1n, ys), Con{x, xs}, Con{b, more}, h)
    case 1n+m Nil{}:
      no_con({V.Bytes.drop(2n+m, Nil{}) == more : Bytes()}, b, more, h)
    case 1n+m Con{_, xs}:
      drop_succ(m, xs, b, more, h)

def next(+n: Sl.Sizes, +ds: Defs(), +d: Bk.Def, +rest: Defs(), +from: Nat, +why: List<&2, V.Why>, +clean: Bool, +bs: Bytes(), +b: Word(8n), +read: Ck.Reads(ds, Sl.Commands.whole(n, ds)), +eb: Ck.Is.reply(bs, n, ds),
  +said: Ck.Letter(bs, from, b), o: Of<ds, Con{d, rest}, from, why, clean>) ->
  Of<ds, rest, 1n+from, V.Why.put(Bool.and(V.Index.fits(from), Bool.not(V.Byte.is_one(b))), L.Def.name(d), from, b, why), Bool.and(clean, V.Index.fits(from))>:
  match o:
    case Of{+er, en, ew, ec}:
      Of{
        after_succ(from, ds, d, rest, er), length_succ(ds, rest, from, en),
        why_next(V.Index.fits(from), V.Byte.is_one(b), n, ds, d, rest, from, why, bs, b, read, eb, {==}, {==}, said, er, ew),
        clean_next(clean, V.Index.fits(from), V.Byte.is_one(b), n, ds, d, rest, from, why, bs, b, read, eb, {==}, {==}, said, er, ec)}

def heard_end(-ds: Defs(), -from: Nat, -why: List<&2, V.Why>, -clean: Bool, o: Of<ds, Nil{}, from, why, clean>) -> Heard.Of<ds, why, clean>:
  match o:
    case Of{_, en, ew, ec}:
      Heard.Of{ew, (%en : Clean(clean, ds, why, _)
        ec)}

def heard_short(-ds: Defs(), -rest: Defs(), -from: Nat, -why: List<&2, V.Why>, -clean: Bool, o: Of<ds, rest, from, why, clean>) -> Heard.Of<ds, why, False{}>:
  match o:
    case Of{_, _, ew, _}:
      Heard.Of{ew, Unit{}}

# more: the letters that are left
def heard(rest: Defs(), more: Bytes(), +n: Sl.Sizes, +ds: Defs(), +from: Nat, +why: List<&2, V.Why>, +clean: Bool, +bs: Bytes(), +read: Ck.Reads(ds, Sl.Commands.whole(n, ds)), +eb: Ck.Is.reply(bs, n, ds),
  +el: {V.Bytes.drop(from, V.Bytes.drop(12n, bs)) == more : Bytes()}, o: Of<ds, rest, from, why, clean>) -> Heard.Ok(ds, V.Heard.of(rest, more, from, why, clean)):
  match rest more:
    case Nil{} _:
      heard_end(ds, from, why, clean, o)
    case Con{d, rest} Nil{}:
      heard_short(ds, Con{d, rest}, from, why, clean, o)
    case Con{+d, +rest} Con{+b, +more}:
      heard(rest, more, n, ds, 1n+from, V.Why.put(Bool.and(V.Index.fits(from), Bool.not(V.Byte.is_one(b))), L.Def.name(d), from, b, why), Bool.and(clean, V.Index.fits(from)),
        bs, read, eb, drop_succ(from, V.Bytes.drop(12n, bs), b, more, el),
        next(n, ds, d, rest, from, why, clean, bs, b, read, eb, drop_get(from, V.Bytes.drop(12n, bs), b, more, el), o))

# what the core of the sizes n says of the book ds
def core_heard(+n: Sl.Sizes, +ds: Defs(), +read: Ck.Reads(ds, Sl.Commands.whole(n, ds))) -> Heard.Ok(ds, V.Core.heard(n, ds)):
  heard(ds, V.Core.letters(n, ds), n, ds, 0n, Nil{}, True{}, Ck.Reply(n, ds), read, {==}, {==}, Of{{==}, K.add.zero(List.length(&2, Bk.Def, ds)), Unit{}, Unit{}})
