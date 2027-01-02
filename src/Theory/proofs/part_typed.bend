import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Solver/spec.bend as D
import ./typed_data.bend as TD
import ./part_book.bend as Pb
import ./part_fill.bend as Pf
import ../../Solver/Core/proofs/heads_typed.bend as Hd
import ../../Shared/shared.bend as Sd
import ../../Shared/proofs/split.bend as By
import ../../Compiler/Prims/proofs/kit.bend as Nr

# From a part to the book
# =======================
#
# What is typed in a part of a book is typed in the book. This is for the first-order derivations of
# ./typed_data.bend: Th.Fits.typ holds a function that takes a conversion, so it does not go from one book
# to the other in this way. The other way, from the book to the part, is not a theorem of the theory as far
# as is known: a λ of quantity 2 in a def of the part can have a type that only the book can write.

# ds is a part of ds2, or ds2 is the part and ds is filled
type Part<-ds: List<&2, Bk.Def>, -ds2: List<&2, Bk.Def>> is Data:
  Part{ks: List<&2, Pb.Name()>, e: {D.Defs.keep(ds2, ks) == ds : List<&2, Bk.Def>}}
  Part.filled{all: List<&2, Bk.Def>, ks: List<&2, Pb.Name()>, e: {ds == Pf.filled(all, ks) : List<&2, Bk.Def>}, e2: {ds2 == D.Defs.keep(all, ks) : List<&2, Bk.Def>}}

def got(-ds: List<&2, Bk.Def>, +ds2: List<&2, Bk.Def>, pt: Part<ds, ds2>, +k: Pb.Name(), -x: Bk.Def, e: {Ev.Book.get(ds, k) == Some{x} : Maybe<Bk.Def>}) -> {Ev.Book.get(ds2, k) == Some{x} : Maybe<Bk.Def>}:
  match pt:
    case Part{+ks, ek}:
      Pb.get_part(ds2, ks, k, x, (%Equal.sym(List<&2, Bk.Def>, D.Defs.keep(ds2, ks), ds, ek) : {Ev.Book.get(_, k) == Some{x} : Maybe<Bk.Def>}; e))
    case Part.filled{+all, +ks, e1, e2}:
      %Equal.sym(List<&2, Bk.Def>, ds2, D.Defs.keep(all, ks), e2) : {Ev.Book.get(_, k) == Some{x} : Maybe<Bk.Def>}
      %Pf.get_filled(all, ks, k) : {_ == Some{x} : Maybe<Bk.Def>}
      %e1 : {Ev.Book.get(_, k) == Some{x} : Maybe<Bk.Def>}
      e

def Def.flag(d: Bk.Def) -> Bool:
  match d:
    case Bk.Def{_, _, _, o}:
      o

# the def that is got has the name
def named(ds: List<&2, Bk.Def>, +k: Pb.Name(), +d: Bk.Def, e: {Ev.Book.get(ds, k) == Some{d} : Maybe<Bk.Def>}) -> {Hd.Def.name(d) == k : Pb.Name()}:
  match ds:
    case Nil{}:
      Hd.none_some({Hd.Def.name(d) == k : Pb.Name()}, d, e)
    case Con{Bk.Def{+j, +T, +v, +o}, +rest}:
      By.bool.of(Sd.Name.is_eq(j, k), b => @e2: {Ev.Book.get.if(b, Bk.Def{j, T, v, o}, Ev.Book.get(rest, k)) == Some{d} : Maybe<Bk.Def>} -> {Hd.Def.name(d) == k : Pb.Name()}, eb => e2 => Hd.same(x => {Hd.Def.name(x) == k : Pb.Name()}, Bk.Def{j, T, v, o}, d, e2, Nr.name.eq(j, k, eb)), _ => e2 => named(rest, k, d, e2))(e)

def Parts(ds: List<&2, Bk.Def>, ds2: List<&2, Bk.Def>) -> Data:
  Part<ds, ds2>

def gets(+ds: List<&2, Bk.Def>, +ds2: List<&2, Bk.Def>, +pt: Parts(ds, ds2), +k: Pb.Name(), +n: Pb.Name(), +T: Bk.Term, -v: Bk.Term, -o: Bool, +eg: {Ev.Book.get(ds, k) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}) -> Hd.Got<ds2, k, n, T, v>:
  +d = Hd.Def.or(Ev.Book.get(ds, k), Bk.Def{n, T, Bk.Term.Efq{}, False{}})
  +t1: Bk.Def = Bk.Def{n, T, Hd.Def.body(d), Def.flag(d)}
  +ed = Equal.cong(Maybe<Bk.Def>, Bk.Def, m => Hd.Def.or(m, Bk.Def{n, T, Bk.Term.Efq{}, False{}}), Ev.Book.get(ds, k), Some{Bk.Def{n, T, v, o}}, eg)
  +ev = Equal.cong(Bk.Def, Bk.Term, x => Hd.Def.body(x), d, Bk.Def{n, T, v, o}, ed)
  +eo = Equal.cong(Bk.Def, Bool, x => Def.flag(x), d, Bk.Def{n, T, v, o}, ed)
  +e2 = {(%Equal.sym(Bk.Term, Hd.Def.body(d), v, ev) : {Ev.Book.get(ds, k) == Some{Bk.Def{n, T, _, Def.flag(d)}} : Maybe<Bk.Def>}; %Equal.sym(Bool, Def.flag(d), o, eo) : {Ev.Book.get(ds, k) == Some{Bk.Def{n, T, v, _}} : Maybe<Bk.Def>}; eg) : {Ev.Book.get(ds, k) == Some{t1} : Maybe<Bk.Def>}}
  Hd.Got{Hd.Def.body(d), Def.flag(d), got(ds, ds2, pt, k, t1, e2), named(ds, k, t1, e2), Hd.BodyOf.same{Equal.sym(Bk.Term, Hd.Def.body(d), v, ev)}}

def typed(+ds: List<&2, Bk.Def>, +ds2: List<&2, Bk.Def>, +sub: Part<ds, ds2>, -G: List<&2, Bk.Term>, -t: Bk.Term, -T: Bk.Term, p: TD.TypedD<ds, G, t, T>) -> TD.TypedD<ds2, G, t, T>:
  Hd.typed_in(~Parts, ~gets, ds, ds2, sub, G, t, T, p)
