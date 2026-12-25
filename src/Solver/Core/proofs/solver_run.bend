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
import ../../../Theory/impl.bend as Th
import ./solver_check.bend as Ck
import ./solver_every.bend as E
import ./run_judge.bend as J
import ./conv_open.bend as Co
import ../rest.bend as Y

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

def Told.if(fits: Bool, -ds: Defs(), -j: Nat, -b: Word(8n)) -> Data:
  match fits:
    case True{}:
      Sl.Told<ds, j, b>
    case False{}:
      Unit

# what the letter b tells of the def d at the index j. old: the names that the core is not asked for, which get a 1
type Say<-ds: Defs(), -old: Nm.Trie<Bool>, -j: Nat, -d: Bk.Def, -b: Word(8n)> is Data:
  Say.told{t: Told.if(V.Index.fits(j), ds, j, b)}
  Say.held{h: {Y.Marks.has(L.Def.name(d), old) == True{} : Bool}, e: {V.Byte.is_one(b) == True{} : Bool}}

# the core said 1 of the def at the index j, or was not asked for it, or it is among the refused ones
type Judged<-ds: Defs(), -old: Nm.Trie<Bool>, -why: List<&2, V.Why>, -j: Nat> is Data:
  Judged.one{f: L.Found<ds, j>}
  Judged.held{d: Bk.Def, get: {List.get(&2, Bk.Def, ds, j) == Some{d} : Maybe<&2, Bk.Def>}, h: {Y.Marks.has(L.Def.name(d), old) == True{} : Bool}}
  Judged.no{d: Bk.Def, get: {List.get(&2, Bk.Def, ds, j) == Some{d} : Maybe<&2, Bk.Def>}, h: {Whys.has(why, L.Def.name(d)) == True{} : Bool}}

def AllJudged(-ds: Defs(), -old: Nm.Trie<Bool>, -why: List<&2, V.Why>, n: Nat) -> Data:
  match n:
    case 0n:
      Unit
    case 1n++p:
      Sp.And<Judged<ds, old, why, p>, AllJudged(ds, old, why, p)>

# when the run is sure, each of the first defs is judged
def Clean(sure: Bool, -ds: Defs(), -old: Nm.Trie<Bool>, -why: List<&2, V.Why>, from: Nat) -> Data:
  match sure:
    case True{}:
      AllJudged(ds, old, why, from)
    case False{}:
      Unit

# the def at the index from on, what is known of the ones before them
type Of<-ds: Defs(), -old: Nm.Trie<Bool>, -rest: Defs(), -from: Nat, -why: List<&2, V.Why>, -clean: Bool> is Data:
  Of{
    er: {after(from, ds) == rest : Defs()}, en: {Nat.add(List.length(&2, Bk.Def, rest), from) == List.length(&2, Bk.Def, ds) : Nat},
    ew: Whys(ds, why), ec: Clean(clean, ds, old, why, from)}

type Heard.Of<-ds: Defs(), -old: Nm.Trie<Bool>, -why: List<&2, V.Why>, -clean: Bool> is Data:
  Heard.Of{ew: Whys(ds, why), ec: Clean(clean, ds, old, why, List.length(&2, Bk.Def, ds))}

def Heard.Ok(-ds: Defs(), -old: Nm.Trie<Bool>, x: V.Heard) -> Data:
  match x:
    case V.Heard{why, clean}:
      Heard.Of<ds, old, why, clean>

def judged_more(-ds: Defs(), -old: Nm.Trie<Bool>, +w: V.Why, +why: List<&2, V.Why>, -j: Nat, x: Judged<ds, old, why, j>) -> Judged<ds, old, Con{w, why}, j>:
  match w x:
    case _ Judged.one{f}:
      Judged.one{f}
    case _ Judged.held{d, get, h}:
      Judged.held{d, get, h}
    case V.Why{_, +n, _} Judged.no{+d, get, h}:
      Judged.no{d, get, (%Equal.sym(Bool, Whys.has(why, L.Def.name(d)), True{}, h) : {Bool.or(Sd.Name.is_eq(n, L.Def.name(d)), _) == True{} : Bool}; K.or.t(Sd.Name.is_eq(n, L.Def.name(d))))}

def all_more(-ds: Defs(), -old: Nm.Trie<Bool>, +w: V.Why, +why: List<&2, V.Why>, n: Nat, x: AllJudged(ds, old, why, n)) -> AllJudged(ds, old, Con{w, why}, n):
  match n x:
    case 0n _:
      Unit{}
    case 1n++p Sp.And{a, b}:
      Sp.And{judged_more(ds, old, w, why, p, a), all_more(ds, old, w, why, p, b)}

def found_of(+ds: Defs(), +j: Nat, +b: Word(8n), one: {V.Byte.is_one(b) == True{} : Bool}, t: Sl.Told<ds, j, b>) -> L.Found<ds, j>:
  match t:
    case Sl.Told{+cs, +from, +count, +n, read, at, said}:
      L.Found{cs, from, count, n, read, at,
        (%Ck.one_some(b, one) : {L.Bytes.at(L.Reply.bytes(C.Core.run(L.Command.ask(from, count), L.Core.after(cs, C.Core.first()))), Nat.add(12n, n)) == Some{_} : Maybe<&2, Word(8n)>}; said)}

def judged_one(-old: Nm.Trie<Bool>, -why: List<&2, V.Why>, +ds: Defs(), +from: Nat, +d: Bk.Def, +b: Word(8n), at: {List.get(&2, Bk.Def, ds, from) == Some{d} : Maybe<&2, Bk.Def>}, ef: {V.Index.fits(from) == True{} : Bool}, eo: {V.Byte.is_one(b) == True{} : Bool},
  x: Say<ds, old, from, d, b>) -> Judged<ds, old, why, from>:
  match x:
    case Say.told{t}:
      Judged.one{found_of(ds, from, b, eo, (%ef : Told.if(_, ds, from, b); t))}
    case Say.held{h, _}:
      Judged.held{d, at, h}

def clean_next(clean: Bool, fits: Bool, one: Bool, +ds: Defs(), -old: Nm.Trie<Bool>, +d: Bk.Def, +rest: Defs(), +from: Nat, +why: List<&2, V.Why>, +b: Word(8n),
  ef: {V.Index.fits(from) == fits : Bool}, eo: {V.Byte.is_one(b) == one : Bool}, said: Say<ds, old, from, d, b>, er: {after(from, ds) == Con{d, rest} : Defs()}, h: Clean(clean, ds, old, why, from)) ->
  Clean(Bool.and(clean, fits), ds, old, V.Why.put(Bool.and(fits, Bool.not(one)), L.Def.name(d), from, b, why), 1n+from):
  match clean fits one:
    case True{} True{} True{}:
      Sp.And{judged_one(old, why, ds, from, d, b, after_get(from, ds, d, rest, er), ef, eo, said), h}
    case True{} True{} False{}:
      Sp.And{
        Judged.no{d, after_get(from, ds, d, rest, er), (%Equal.sym(Bool, Sd.Name.is_eq(L.Def.name(d), L.Def.name(d)), True{}, Np.name.refl(L.Def.name(d))) : {Bool.or(_, Whys.has(why, L.Def.name(d))) == True{} : Bool}; {==})},
        all_more(ds, old, V.Why{from, L.Def.name(d), b}, why, from, h)}
    case True{} False{} _:
      Unit{}
    case False{} _ _:
      Unit{}

def why_told(+ds: Defs(), -old: Nm.Trie<Bool>, +from: Nat, +d: Bk.Def, +b: Word(8n), ef: {V.Index.fits(from) == True{} : Bool}, eo: {V.Byte.is_one(b) == False{} : Bool}, x: Say<ds, old, from, d, b>) -> Sl.Told<ds, from, b>:
  match x:
    case Say.told{t}:
      %ef : Told.if(_, ds, from, b)
      t
    case Say.held{_, e}:
      K.ft(Sl.Told<ds, from, b>, Equal.trans(Bool, True{}, V.Byte.is_one(b), False{}, Equal.sym(Bool, V.Byte.is_one(b), True{}, e), eo))

def why_next(fits: Bool, one: Bool, +ds: Defs(), -old: Nm.Trie<Bool>, +d: Bk.Def, +rest: Defs(), +from: Nat, -why: List<&2, V.Why>, +b: Word(8n),
  ef: {V.Index.fits(from) == fits : Bool}, +eo: {V.Byte.is_one(b) == one : Bool}, said: Say<ds, old, from, d, b>, er: {after(from, ds) == Con{d, rest} : Defs()}, ew: Whys(ds, why)) ->
  Whys(ds, V.Why.put(Bool.and(fits, Bool.not(one)), L.Def.name(d), from, b, why)):
  match fits one:
    case True{} False{}:
      Sp.And{Sp.And{Sp.Def.At{d, after_get(from, ds, d, rest, er), {==}}, Sp.And{eo, why_told(ds, old, from, d, b, ef, eo, said)}}, ew}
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

# each letter tells of its def, from the index from on
def Tells(+ds: Defs(), -old: Nm.Trie<Bool>, rest: Defs(), more: Bytes(), +from: Nat) -> Data:
  match rest more:
    case Nil{} _:
      Unit
    case Con{_, _} Nil{}:
      Unit
    case Con{d, rest} Con{b, more}:
      Sp.And<Say<ds, old, from, d, b>, Tells(ds, old, rest, more, 1n+from)>

def next(+ds: Defs(), -old: Nm.Trie<Bool>, +d: Bk.Def, +rest: Defs(), +from: Nat, +why: List<&2, V.Why>, +clean: Bool, +b: Word(8n), +said: Say<ds, old, from, d, b>, o: Of<ds, old, Con{d, rest}, from, why, clean>) ->
  Of<ds, old, rest, 1n+from, V.Why.put(Bool.and(V.Index.fits(from), Bool.not(V.Byte.is_one(b))), L.Def.name(d), from, b, why), Bool.and(clean, V.Index.fits(from))>:
  match o:
    case Of{+er, en, ew, ec}:
      Of{
        after_succ(from, ds, d, rest, er), length_succ(ds, rest, from, en),
        why_next(V.Index.fits(from), V.Byte.is_one(b), ds, old, d, rest, from, why, b, {==}, {==}, said, er, ew),
        clean_next(clean, V.Index.fits(from), V.Byte.is_one(b), ds, old, d, rest, from, why, b, {==}, {==}, said, er, ec)}

def heard_end(-ds: Defs(), -old: Nm.Trie<Bool>, -from: Nat, -why: List<&2, V.Why>, -clean: Bool, o: Of<ds, old, Nil{}, from, why, clean>) -> Heard.Of<ds, old, why, clean>:
  match o:
    case Of{_, en, ew, ec}:
      Heard.Of{ew, (%en : Clean(clean, ds, old, why, _)
        ec)}

def heard_short(-ds: Defs(), -old: Nm.Trie<Bool>, -rest: Defs(), -from: Nat, -why: List<&2, V.Why>, -clean: Bool, o: Of<ds, old, rest, from, why, clean>) -> Heard.Of<ds, old, why, False{}>:
  match o:
    case Of{_, _, ew, _}:
      Heard.Of{ew, Unit{}}

# more: the letters that are left
def heard(rest: Defs(), more: Bytes(), +ds: Defs(), -old: Nm.Trie<Bool>, +from: Nat, +why: List<&2, V.Why>, +clean: Bool, ts: Tells(ds, old, rest, more, from), o: Of<ds, old, rest, from, why, clean>) -> Heard.Ok(ds, old, V.Heard.of(rest, more, from, why, clean)):
  match rest more ts:
    case Nil{} _ _:
      heard_end(ds, old, from, why, clean, o)
    case Con{d, rest} Nil{} _:
      heard_short(ds, old, Con{d, rest}, from, why, clean, o)
    case Con{+d, +rest} Con{+b, +more} Sp.And{a, ts}:
      heard(rest, more, ds, old, 1n+from, V.Why.put(Bool.and(V.Index.fits(from), Bool.not(V.Byte.is_one(b))), L.Def.name(d), from, b, why), Bool.and(clean, V.Index.fits(from)),
        ts, next(ds, old, d, rest, from, why, clean, b, a, o))

# All defs asked at once
# ----------------------

def told_whole(fits: Bool, +n: Sl.Sizes, +ds: Defs(), +from: Nat, +bs: Bytes(), +b: Word(8n), read: Ck.Reads(ds, Sl.Commands.whole(n, ds)), eb: Ck.Is.reply(bs, n, ds), ef: {V.Index.fits(from) == fits : Bool}, said: Ck.Letter(bs, from, b)) -> Told.if(fits, ds, from, b):
  match fits:
    case True{}:
      Ck.told_of(n, ds, from, bs, b, read, eb, ef, said)
    case False{}:
      Unit{}

def tells_whole(rest: Defs(), more: Bytes(), +n: Sl.Sizes, +ds: Defs(), -old: Nm.Trie<Bool>, +from: Nat, +bs: Bytes(), +read: Ck.Reads(ds, Sl.Commands.whole(n, ds)), +eb: Ck.Is.reply(bs, n, ds),
  +el: {V.Bytes.drop(from, V.Bytes.drop(12n, bs)) == more : Bytes()}) -> Tells(ds, old, rest, more, from):
  match rest more:
    case Nil{} _:
      Unit{}
    case Con{d, rest} Nil{}:
      Unit{}
    case Con{+d, +rest} Con{+b, +more}:
      Sp.And{Say.told{told_whole(V.Index.fits(from), n, ds, from, bs, b, read, eb, {==}, drop_get(from, V.Bytes.drop(12n, bs), b, more, el))},
        tells_whole(rest, more, n, ds, old, 1n+from, bs, read, eb, drop_succ(from, V.Bytes.drop(12n, bs), b, more, el))}

# One def asked at a time
# -----------------------

def told_one(fits: Bool, +ds: Defs(), +from: Nat, +cs: List<&2, Bytes()>, +b: Word(8n), read: Ck.Reads(ds, cs), ef: {V.Index.fits(from) == fits : Bool},
  said: {L.Bytes.at(L.Reply.bytes(C.Core.run(J.Ask(from), L.Core.after(cs, C.Core.first()))), 12n) == Some{b} : Maybe<&2, Word(8n)>}) -> Told.if(fits, ds, from, b):
  match fits:
    case True{}:
      Sl.Told{cs, U32.from_nat(from), 1, 0n, read,
        (%U32.add_comm(0, U32.from_nat(from)) : {from == U32.to_nat(_) : Nat}; K.eq.nat(from, U32.to_nat(U32.add(0, U32.from_nat(from))), ef)), said}
    case False{}:
      Unit{}

def Each(+rest: Defs(), +old: Nm.Trie<Bool>, +from: Nat, c: C.Core) -> Bytes():
  V.Core.each(rest, old, U32.from_nat(from), c)

def each_put(m: Maybe<&2, Word(8n)>, +ds: Defs(), +old: Nm.Trie<Bool>, +d: Bk.Def, +rest: Defs(), +from: Nat, -c2: C.Core, +cs: List<&2, Bytes()>, read: Ck.Reads(ds, cs),
  said: {L.Bytes.at(L.Reply.bytes(C.Core.run(J.Ask(from), L.Core.after(cs, C.Core.first()))), 12n) == m : Maybe<&2, Word(8n)>}, rec: Tells(ds, old, rest, Each(rest, old, 1n+from, c2), 1n+from)) ->
  Tells(ds, old, Con{d, rest}, V.Letters.put(m, Each(rest, old, 1n+from, c2)), from):
  match m:
    case Some{+b}:
      Sp.And{Say.told{told_one(V.Index.fits(from), ds, from, cs, b, read, {==}, said)}, rec}
    case None{}:
      Unit{}

def each_said(r: C.Reply, +ds: Defs(), +old: Nm.Trie<Bool>, +d: Bk.Def, +rest: Defs(), +from: Nat, +cs: List<&2, Bytes()>, +read: Ck.Reads(ds, cs), +er: {C.Core.run(J.Ask(from), L.Core.after(cs, C.Core.first())) == r : C.Reply},
  rec: @-c: C.Core -> @+cs: List<&2, Bytes()> -> J.Is.after(c, cs) -> Ck.Reads(ds, cs) -> Tells(ds, old, rest, Each(rest, old, 1n+from, c), 1n+from)) ->
  Tells(ds, old, Con{d, rest}, V.Letters.next(V.Reply.next(r), c => Each(rest, old, 1n+from, c)), from):
  match r:
    case C.Reply{+bs, c2}:
      each_put(L.Bytes.at(bs, 12n), ds, old, d, rest, from, c2, cs, read,
        Equal.cong(C.Reply, Maybe<&2, Word(8n)>, r => L.Bytes.at(L.Reply.bytes(r), 12n), C.Core.run(J.Ask(from), L.Core.after(cs, C.Core.first())), C.Reply{bs, c2}, er),
        rec(c2, List.append(&2, Bytes(), cs, [J.Ask(from)]),
          (%Equal.cong(C.Reply, C.Core, r => L.Reply.core(r), C.Core.run(J.Ask(from), L.Core.after(cs, C.Core.first())), C.Reply{bs, c2}, er) : J.Is.after(_, List.append(&2, Bytes(), cs, [J.Ask(from)]));
           J.after_next(cs, J.Ask(from), L.Core.after(cs, C.Core.first()), {==})),
          J.reads_snoc(ds, cs, U32.from_nat(from), 1, read)))

def each_one(known: Bool, +ds: Defs(), +old: Nm.Trie<Bool>, +d: Bk.Def, +rest: Defs(), +from: Nat, +cs: List<&2, Bytes()>, +read: Ck.Reads(ds, cs), ek: {Y.Marks.has(L.Def.name(d), old) == known : Bool},
  rec: @-c: C.Core -> @+cs: List<&2, Bytes()> -> J.Is.after(c, cs) -> Ck.Reads(ds, cs) -> Tells(ds, old, rest, Each(rest, old, 1n+from, c), 1n+from)) ->
  Tells(ds, old, Con{d, rest}, V.Letters.next(V.Core.next(known, U32.from_nat(from), L.Core.after(cs, C.Core.first())), c => Each(rest, old, 1n+from, c)), from):
  match known:
    case True{}:
      Sp.And{Say.held{ek, {==}}, rec(L.Core.after(cs, C.Core.first()), cs, {==}, read)}
    case False{}:
      each_said(C.Core.run(J.Ask(from), L.Core.after(cs, C.Core.first())), ds, old, d, rest, from, cs, read, {==}, rec)

def tells_each(rest: Defs(), +ds: Defs(), +old: Nm.Trie<Bool>, +from: Nat, -c: C.Core, +cs: List<&2, Bytes()>, ec: J.Is.after(c, cs), +read: Ck.Reads(ds, cs)) -> Tells(ds, old, rest, Each(rest, old, from, c), from):
  match rest:
    case Nil{}:
      Unit{}
    case Con{+d, +rest}:
      %Equal.sym(C.Core, c, L.Core.after(cs, C.Core.first()), ec) : Tells(ds, old, Con{d, rest}, Each(Con{d, rest}, old, from, _), from)
      %Equal.sym(U32, U32.add(U32.from_nat(from), 1), U32.from_nat(1n+from), Co.add_one(U32.from_nat(from))) :
        Tells(ds, old, Con{d, rest}, V.Letters.next(V.Core.next(Y.Marks.has(L.Def.name(d), old), U32.from_nat(from), L.Core.after(cs, C.Core.first())), c => V.Core.each(rest, old, _, c)), from)
      each_one(Y.Marks.has(L.Def.name(d), old), ds, old, d, rest, from, cs, read, {==}, c2 => cs2 => ec2 => read2 => tells_each(rest, ds, old, 1n+from, c2, cs2, ec2, read2))

# A run of a part
# ---------------

def start(+ds: Defs(), -old: Nm.Trie<Bool>) -> Of<ds, old, ds, 0n, Nil{}, True{}>:
  Of{{==}, K.add.zero(List.length(&2, Bk.Def, ds)), Unit{}, Unit{}}

def Part.s(p: V.Part) -> Nm.Trie<Bool>:
  match p:
    case V.Part{_, s}:
      s

# what the core of the sizes n says of the book ds, when it is not asked for the defs old
def part_heard(+n: Sl.Sizes, +ds: Defs(), old: V.Part, +read: Ck.Reads(ds, Sl.Commands.whole(n, ds))) -> Heard.Ok(ds, Part.s(old), V.Part.heard(n, ds, old)):
  match old:
    case V.Part{Nil{}, +s}:
      heard(ds, V.Core.letters(n, ds), ds, s, 0n, Nil{}, True{}, tells_whole(ds, V.Core.letters(n, ds), n, ds, s, 0n, Ck.Reply(n, ds), read, {==}, {==}), start(ds, s))
    case V.Part{Con{k, ks}, +s}:
      heard(ds, V.Part.letters(n, ds, V.Part{Con{k, ks}, s}), ds, s, 0n, Nil{}, True{}, tells_each(ds, ds, s, 0n, L.Core.after(Sl.Commands.whole(n, ds), C.Core.first()), Sl.Commands.whole(n, ds), {==}, read), start(ds, s))

def core_heard(+n: Sl.Sizes, +ds: Defs(), -old: Nm.Trie<Bool>, +read: Ck.Reads(ds, Sl.Commands.whole(n, ds))) -> Heard.Ok(ds, old, V.Core.heard(n, ds)):
  heard(ds, V.Core.letters(n, ds), ds, old, 0n, Nil{}, True{}, tells_whole(ds, V.Core.letters(n, ds), n, ds, old, 0n, Ck.Reply(n, ds), read, {==}, {==}), start(ds, old))

# A run of which each def was accepted before asks for nothing
# ------------------------------------------------------------

def in_step(b: Bool, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +s: Nm.Trie<Bool>, eb: {Sd.Name.is_eq(j, k) == b : Bool}, +h: {Bool.and(Y.Marks.has(j, s), Y.Names.in(rest, s)) == True{} : Bool}, hk: {Bool.or(b, Th.Names.has(rest, k)) == True{} : Bool},
  go: {Y.Names.in(rest, s) == True{} : Bool} -> {Th.Names.has(rest, k) == True{} : Bool} -> {Y.Marks.has(k, s) == True{} : Bool}) -> {Y.Marks.has(k, s) == True{} : Bool}:
  match b:
    case True{}:
      %Np.name.eq(j, k, eb) : {Y.Marks.has(_, s) == True{} : Bool}
      K.and.l(Y.Marks.has(j, s), Y.Names.in(rest, s), h)
    case False{}:
      go(K.and.r(Y.Marks.has(j, s), Y.Names.in(rest, s), h), hk)

def in_has(ks: List<&2, List<&2, Word(8n)>>, +s: Nm.Trie<Bool>, +k: List<&2, Word(8n)>, +h: {Y.Names.in(ks, s) == True{} : Bool}, hk: {Th.Names.has(ks, k) == True{} : Bool}) -> {Y.Marks.has(k, s) == True{} : Bool}:
  match ks:
    case Nil{}:
      K.ff({Y.Marks.has(k, s) == True{} : Bool}, hk)
    case Con{+j, +rest}:
      in_step(Sd.Name.is_eq(j, k), j, k, rest, s, {==}, h, hk, a => b => in_has(rest, s, k, a, b))

def held_next(+ds: Defs(), +old: Nm.Trie<Bool>, +d: Bk.Def, +rest: Defs(), +from: Nat, h: {Y.Marks.has(L.Def.name(d), old) == True{} : Bool}, o: Of<ds, old, Con{d, rest}, from, Nil{}, True{}>) -> Of<ds, old, rest, 1n+from, Nil{}, True{}>:
  match o:
    case Of{+er, en, _, ec}:
      Of{after_succ(from, ds, d, rest, er), length_succ(ds, rest, from, en), Unit{}, Sp.And{Judged.held{d, after_get(from, ds, d, rest, er), h}, ec}}

def held_all(rest: Defs(), +ds: Defs(), +old: Nm.Trie<Bool>, +ks: List<&2, List<&2, Word(8n)>>, +from: Nat, +hi: {Y.Names.in(ks, old) == True{} : Bool}, +hn: {Th.Names.within(Sl.Defs.names(rest), ks) == True{} : Bool}, o: Of<ds, old, rest, from, Nil{}, True{}>) -> Heard.Of<ds, old, Nil{}, True{}>:
  match rest:
    case Nil{}:
      heard_end(ds, old, from, Nil{}, True{}, o)
    case Con{Bk.Def{+k, +T, +v, +o1}, +rest}:
      held_all(rest, ds, old, ks, 1n+from, hi, K.and.r(Th.Names.has(ks, k), Th.Names.within(Sl.Defs.names(rest), ks), hn),
        held_next(ds, old, Bk.Def{k, T, v, o1}, rest, from, in_has(ks, old, k, hi, K.and.l(Th.Names.has(ks, k), Th.Names.within(Sl.Defs.names(rest), ks), hn)), o))
