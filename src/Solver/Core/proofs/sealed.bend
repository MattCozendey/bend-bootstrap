import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../spec.bend as D
import ../laws.bend as L
import ./heads_typed.bend as Hd

# The book with a head in the place of each opaque body
# =====================================================
#
# What is typed there rests on no opaque body (../laws.bend, Law.Seals).

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Defs() -> Data:
  List<&2, Bk.Def>

def Sealed.def(o: Bool, +k: Name(), T: Bk.Term, v: Bk.Term) -> Bk.Def:
  match o:
    case True{}:
      Bk.Def{k, T, Bk.Term.Ref{k}, True{}}
    case False{}:
      Bk.Def{k, T, v, False{}}

def Sealed(ds: Defs()) -> Defs():
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{k, T, v, o}, rest}:
      Con{Sealed.def(o, k, T, v), Sealed(rest)}

def Got.flag(m: Maybe<&2, Bk.Def>) -> Bool:
  match m:
    case Some{Bk.Def{_, _, _, o}}:
      o
    case None{}:
      False{}

# the def at the index i is opaque
def Def.flag(ds: Defs(), i: Nat) -> Bool:
  Got.flag(List.get(&2, Bk.Def, ds, i))

# The core said 1 of the def at j in the book bs, where it rests on the defs S. These are the defs T of another book, with
# heads for some. Then the 1 rests on no opaque body of T, but when the def itself is opaque. o: it is opaque there
type Seal<-bs: Defs(), -j: Nat, -S: Defs(), -T: Defs(), -o: Bool> is Data:
  Seal.opaque{e: {o == True{} : Bool}}
  Seal.both{e: {Def.flag(bs, j) == False{} : Bool}, h: Hd.Heads(Sealed(S), Sealed(T))}
  Seal.whole{h: Hd.Heads(S, Sealed(T))}

# Parts
# -----

def keep_con(o: Bool, b: Bool, +k: Name(), +T: Bk.Term, +v: Bk.Term, +rest: Defs(), +ks: Names(), eb: {Th.Names.has(ks, k) == b : Bool}, -x: Defs(), ih: {Sealed(x) == D.Defs.keep(rest, ks) : Defs()}) -> {Sealed(D.Defs.keep.if(b, Bk.Def{k, T, v, o}, x)) == D.Defs.keep(Con{Sealed.def(o, k, T, v), rest}, ks) : Defs()}:
  match o b:
    case True{} True{}:
      %Equal.sym(Bool, Th.Names.has(ks, k), True{}, eb) : {Con{Bk.Def{k, T, Bk.Term.Ref{k}, True{}}, Sealed(x)} == D.Defs.keep.if(_, Bk.Def{k, T, Bk.Term.Ref{k}, True{}}, D.Defs.keep(rest, ks)) : Defs()}
      Equal.cong(Defs(), Defs(), r => Con{Bk.Def{k, T, Bk.Term.Ref{k}, True{}}, r}, Sealed(x), D.Defs.keep(rest, ks), ih)
    case True{} False{}:
      %Equal.sym(Bool, Th.Names.has(ks, k), False{}, eb) : {Sealed(x) == D.Defs.keep.if(_, Bk.Def{k, T, Bk.Term.Ref{k}, True{}}, D.Defs.keep(rest, ks)) : Defs()}
      ih
    case False{} True{}:
      %Equal.sym(Bool, Th.Names.has(ks, k), True{}, eb) : {Con{Bk.Def{k, T, v, False{}}, Sealed(x)} == D.Defs.keep.if(_, Bk.Def{k, T, v, False{}}, D.Defs.keep(rest, ks)) : Defs()}
      Equal.cong(Defs(), Defs(), r => Con{Bk.Def{k, T, v, False{}}, r}, Sealed(x), D.Defs.keep(rest, ks), ih)
    case False{} False{}:
      %Equal.sym(Bool, Th.Names.has(ks, k), False{}, eb) : {Sealed(x) == D.Defs.keep.if(_, Bk.Def{k, T, v, False{}}, D.Defs.keep(rest, ks)) : Defs()}
      ih

def seal_keep(ds: Defs(), +ks: Names()) -> {Sealed(D.Defs.keep(ds, ks)) == D.Defs.keep(Sealed(ds), ks) : Defs()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      keep_con(o, Th.Names.has(ks, k), k, T, v, Sealed(rest), ks, {==}, D.Defs.keep(rest, ks), seal_keep(rest, ks))

# a book has the bodies for the heads of its own sealed book
def own_heads(ds: Defs()) -> Hd.Heads(Sealed(ds), ds):
  match ds:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{k, T, v, True{}}, rest}:
      ({==}, ({==}, (Hd.BodyOf.head{{==}}, own_heads(rest))))
    case Con{Bk.Def{k, T, v, False{}}, rest}:
      ({==}, ({==}, (Hd.BodyOf.same{{==}}, own_heads(rest))))
