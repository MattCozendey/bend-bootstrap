import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../impl.bend as S
import ../impl.bend as C
import ../laws.bend as L
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ./solver_check.bend as Ck
import ./solver_every.bend as E

# A run of a part keeps its meaning
# =================================

def Defs() -> Data:
  List<&2, Bk.Def>

def after_succ(n: Nat, ds: Defs(), +d: Bk.Def, +rest: Defs(), h: {Sp.Defs.after(n, ds) == Con{d, rest} : Defs()}) -> {Sp.Defs.after(1n+n, ds) == rest : Defs()}:
  match n ds:
    case 0n Nil{}:
      K.ff({Sp.Defs.after(1n, Nil{}) == rest : Defs()}, Equal.cong(Defs(), Bool, xs => Nat.is_gt(List.length(&2, Bk.Def, xs), 0n), Nil{}, Con{d, rest}, h))
    case 0n Con{x, xs}:
      Equal.cong(Defs(), Defs(), ys => Sp.Defs.after(1n, ys), Con{x, xs}, Con{d, rest}, h)
    case 1n+m Nil{}:
      K.ff({Sp.Defs.after(2n+m, Nil{}) == rest : Defs()}, Equal.cong(Defs(), Bool, xs => Nat.is_gt(List.length(&2, Bk.Def, xs), 0n), Nil{}, Con{d, rest}, h))
    case 1n+m Con{_, xs}:
      after_succ(m, xs, d, rest, h)

def after_get(n: Nat, ds: Defs(), +d: Bk.Def, +rest: Defs(), h: {Sp.Defs.after(n, ds) == Con{d, rest} : Defs()}) -> {List.get(&2, Bk.Def, ds, n) == Some{d} : Maybe<&2, Bk.Def>}:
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

# the byte that the core said of the def at the index from
def Said(-core: C.Core, from: Nat, b: Maybe<&2, Word(8n)>) -> Data:
  {L.Bytes.at(L.Reply.bytes(C.Core.run(Ck.Ask(from), core)), 12n) == b : Maybe<&2, Word(8n)>}

def Of(-ds: Defs(), -rest: Defs(), -from: Nat, -why: Nm.Trie<V.Why>, -clean: Bool) -> Data:
  Sp.Run.Of<ds, rest, from, why, clean>

def clean_next(clean: Bool, +ds: Defs(), +from: Nat, f: L.Found<ds, from>, h: Sp.Clean(clean, ds, from)) -> Sp.Clean(clean, ds, 1n+from):
  match clean:
    case True{}:
      Tuple{f, h}
    case False{}:
      Unit{}

def is_one(+from: Nat, -core: C.Core, -b: Maybe<&2, Word(8n)>, said: Said(core, from, b), one: {V.Byte.is_one(b) == True{} : Bool}) ->
  {V.Byte.is_one(L.Bytes.at(L.Reply.bytes(C.Core.run(Ck.Ask(from), core)), 12n)) == True{} : Bool}:
  %Equal.sym(Maybe<&2, Word(8n)>, L.Bytes.at(L.Reply.bytes(C.Core.run(Ck.Ask(from), core)), 12n), b, said) : {V.Byte.is_one(_) == True{} : Bool}
  one

def Next(+i: S.Instance, +world: List<&2, Bk.Term>, +p: V.Part, +d: Bk.Def, rest: Defs(), +from: Nat, why: Nm.Trie<V.Why>, clean: Bool, +b: Maybe<&2, Word(8n)>, +fits: Bool, +one: Bool) -> Data:
  Sp.Run.Ok(i, world, V.Run.put(V.Def.why(Bool.and(fits, Bool.not(one)), L.Def.name(d), from, b), L.Def.name(d), p, rest, from, why, Bool.and(clean, Bool.and(fits, one))))

# the run goes on, with nothing learned of the def
def unsaid(+ds: Defs(), +d: Bk.Def, +rest: Defs(), +from: Nat, -why: Nm.Trie<V.Why>, +clean: Bool, o: Of(ds, Con{d, rest}, from, why, clean)) -> Of(ds, rest, 1n+from, why, Bool.and(clean, False{})):
  match o:
    case Sp.Run.Of{er, en, ew, _}:
      %Equal.sym(Bool, Bool.and(clean, False{}), False{}, K.and.f(clean)) : Of(ds, rest, 1n+from, why, _)
      Sp.Run.Of{after_succ(from, ds, d, rest, er), length_succ(ds, rest, from, en), ew, Unit{}}

def found(+ds: Defs(), +d: Bk.Def, +rest: Defs(), +from: Nat, -why: Nm.Trie<V.Why>, +clean: Bool, -b: Maybe<&2, Word(8n)>, +cs: List<&2, List<&2, Word(8n)>>, -core: C.Core, +ec: Ck.Is.after(core, cs), +read: Ck.Reads(ds, cs),
  +said: Said(core, from, b), +ef: {V.Index.fits(from) == True{} : Bool}, +eo: {V.Byte.is_one(b) == True{} : Bool}, o: Of(ds, Con{d, rest}, from, why, clean)) -> Of(ds, rest, 1n+from, why, Bool.and(clean, True{})):
  match o:
    case Sp.Run.Of{er, en, ew, ec2}:
      %Equal.sym(Bool, Bool.and(clean, True{}), clean, K.and.t(clean)) : Of(ds, rest, 1n+from, why, _)
      Sp.Run.Of{
        after_succ(from, ds, d, rest, er), length_succ(ds, rest, from, en), ew,
        clean_next(clean, ds, from, Ck.found_of(ds, from, cs, core, ec, read, ef, is_one(from, core, b, said, eo)), ec2)}

def refused(+ds: Defs(), +d: Bk.Def, +rest: Defs(), +from: Nat, +why: Nm.Trie<V.Why>, +clean: Bool, +b: Word(8n), +cs: List<&2, List<&2, Word(8n)>>, -core: C.Core, +ec: Ck.Is.after(core, cs), +read: Ck.Reads(ds, cs),
  +said: Said(core, from, Some{b}), +ef: {V.Index.fits(from) == True{} : Bool}, +eo: {V.Byte.is_one(Some{b}) == False{} : Bool}, o: Of(ds, Con{d, rest}, from, why, clean)) ->
  Of(ds, rest, 1n+from, Nm.Trie.set(V.Why, L.Def.name(d), Some{V.Why{from, L.Def.name(d), b}}, why), Bool.and(clean, False{})):
  match o:
    case Sp.Run.Of{+er, en, ew, _}:
      %Equal.sym(Bool, Bool.and(clean, False{}), False{}, K.and.f(clean)) : Of(ds, rest, 1n+from, Nm.Trie.set(V.Why, L.Def.name(d), Some{V.Why{from, L.Def.name(d), b}}, why), _)
      Sp.Run.Of{
        after_succ(from, ds, d, rest, er), length_succ(ds, rest, from, en),
        E.set(V.Why, L.Def.name(d), V.Why{from, L.Def.name(d), b}, why, w => Sp.Why.Ok(ds, w),
          Sp.And{Sp.Def.At{d, after_get(from, ds, d, rest, er), {==}}, Sp.And{eo, Ck.told_of(ds, from, cs, core, ec, read, ef, b, said)}}, ew),
        Unit{}}

def next(+i: S.Instance, +world: List<&2, Bk.Term>, +p: V.Part, m: Sp.Part.Marked(p), +d: Bk.Def, +rest: Defs(), +from: Nat, +why: Nm.Trie<V.Why>, +clean: Bool, b: Maybe<&2, Word(8n)>, fits: Bool, one: Bool,
  +cs: List<&2, List<&2, Word(8n)>>, -core: C.Core, +ec: Ck.Is.after(core, cs), +read: Ck.Reads(V.Part.book(p, i, world), cs), +said: Said(core, from, b), +ef: {V.Index.fits(from) == fits : Bool}, +eo: {V.Byte.is_one(b) == one : Bool},
  +o: Of(V.Part.book(p, i, world), Con{d, rest}, from, why, clean)) -> Next(i, world, p, d, rest, from, why, clean, b, fits, one):
  match b fits one:
    case b False{} _:
      Sp.And{m, unsaid(V.Part.book(p, i, world), d, rest, from, why, clean, o)}
    case None{} True{} False{}:
      Sp.And{m, unsaid(V.Part.book(p, i, world), d, rest, from, why, clean, o)}
    case None{} True{} True{}:
      K.ff(Next(i, world, p, d, rest, from, why, clean, None{}, True{}, True{}), eo)
    case Some{+b} True{} True{}:
      Sp.And{m, found(V.Part.book(p, i, world), d, rest, from, why, clean, Some{b}, cs, core, ec, read, said, ef, eo, o)}
    case Some{+b} True{} False{}:
      Sp.And{m, refused(V.Part.book(p, i, world), d, rest, from, why, clean, b, cs, core, ec, read, said, ef, eo, o)}
