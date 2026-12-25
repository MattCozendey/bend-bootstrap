import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/part_book.bend as Pb
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../spec.bend as D
import ../laws.bend as L
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ./heads_typed.bend as Hd

# What an edit leaves of a 1 of a small book
# ==========================================
#
# The core said 1 of a def in a small book. ks: the names that this rests on there. shown: the ones whose bodies the small
# book has; the others are heads. The 1 stands in each book that has the same types of the names ks, in the same order, and
# the same bodies of the names shown.

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Defs() -> Data:
  List<&2, Bk.Def>

# the same body, when it is shown
def Body.stays(is_shown: Bool, -v: Bk.Term, -v2: Bk.Term) -> Data:
  match is_shown:
    case True{}:
      {v == v2 : Bk.Term}
    case False{}:
      Unit

# b has the defs of a, but for bodies that are not shown
def Stays(+shown: Names(), a: Defs(), b: Defs()) -> Data:
  match a b:
    case Nil{} Nil{}:
      Unit
    case Con{Bk.Def{+k, T, v, _}, r} Con{Bk.Def{k2, T2, v2, _}, r2}:
      Sp.And<{k == k2 : Name()}, Sp.And<{T == T2 : Bk.Term}, Sp.And<Body.stays(Th.Names.has(shown, k), v, v2), Stays(shown, r, r2)>>>
    case _ _:
      Empty

def Body.shown(is_shown: Bool, +k: Name(), -v: Bk.Term) -> Data:
  match is_shown:
    case True{}:
      Unit
    case False{}:
      {v == Bk.Term.Ref{k} : Bk.Term}

# each def of the small book is a head, or has a name of shown
def Shows(+shown: Names(), a: Defs()) -> Data:
  match a:
    case Nil{}:
      Unit
    case Con{Bk.Def{+k, _, v, _}, r}:
      Sp.And<Body.shown(Th.Names.has(shown, k), k, v), Shows(shown, r)>

def body_stands(b: Bool, +k: Name(), -v: Bk.Term, -v1: Bk.Term, -v2: Bk.Term, x: Body.shown(b, k, v), h: Hd.BodyOf<k, v, v1>, s: Body.stays(b, v1, v2)) -> Hd.BodyOf<k, v, v2>:
  match b x h:
    case False{} x _:
      Hd.BodyOf.head{x}
    case True{} _ Hd.BodyOf.head{e}:
      Hd.BodyOf.head{e}
    case True{} _ Hd.BodyOf.same{e}:
      Hd.BodyOf.same{Equal.trans(Bk.Term, v, v1, v2, e, s)}

# a: the small book. b, c: the defs that it is made of, before and after
def stands(a: Defs(), b: Defs(), c: Defs(), +shown: Names(), x: Shows(shown, a), h: Hd.Heads(a, b), s: Stays(shown, b, c)) -> Hd.Heads(a, c):
  match a b c x h s:
    case Nil{} Nil{} Nil{} _ _ _:
      Unit{}
    case Nil{} Nil{} Con{_, _} _ _ s:
      Empty.absurd(Hd.Heads(Nil{}, c), s)
    case Nil{} Con{_, _} _ _ h _:
      Empty.absurd(Hd.Heads(Nil{}, c), h)
    case Con{_, _} Nil{} _ _ h _:
      Empty.absurd(Hd.Heads(a, c), h)
    case Con{_, _} Con{_, _} Nil{} _ _ s:
      Empty.absurd(Hd.Heads(a, Nil{}), s)
    case Con{Bk.Def{+k, +T, +v, _}, r} Con{Bk.Def{+k1, +T1, +v1, _}, r1} Con{Bk.Def{+k2, +T2, +v2, _}, r2} Sp.And{x, xs} Tuple{+ek, Tuple{eT, Tuple{h, hs}}} Sp.And{ek2, Sp.And{eT2, Sp.And{s, ss}}}:
      (Equal.trans(Name(), k, k1, k2, ek, ek2), (Equal.trans(Bk.Term, T, T1, T2, eT, eT2),
        (body_stands(Th.Names.has(shown, k), k, v, v1, v2, x, h, (%Equal.sym(Name(), k, k1, ek) : Body.stays(Th.Names.has(shown, _), v1, v2); s)), stands(r, r1, r2, shown, xs, hs, ss))))

def body_same(b: Bool, -v: Bk.Term) -> Body.stays(b, v, v):
  match b:
    case True{}:
      {==}
    case False{}:
      Unit{}

def stays_refl(a: Defs(), +shown: Names()) -> Stays(shown, a, a):
  match a:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+k, T, v, _}, r}:
      Sp.And{{==}, Sp.And{{==}, Sp.And{body_same(Th.Names.has(shown, k), v), stays_refl(r, shown)}}}

# The core said 1 of the def at j of the small book bs, that is made of the book ds, where the def is at i. In the book ds2
# it is at i2, and the edit left all that the small book has of the names ks
def known_stands(+bs: Defs(), +j: Nat, +ks: Names(), +shown: Names(), +ds: Defs(), +i: Nat, +ds2: Defs(), +i2: Nat, f: L.Found<bs, j>, kb: {Pb.kept(bs, j, ks) == True{} : Bool}, closed: {Sl.Defs.within(D.Defs.keep(bs, ks), ks) == True{} : Bool},
  x: Shows(shown, D.Defs.keep(bs, ks)), h: Hd.Heads(D.Defs.keep(bs, ks), D.Defs.keep(ds, ks)), s: Stays(shown, D.Defs.keep(ds, ks), D.Defs.keep(ds2, ks)),
  er: {Pb.rank(bs, j, ks) == Pb.rank(ds, i, ks) : Nat}, er2: {Pb.rank(ds, i, ks) == Pb.rank(ds2, i2, ks) : Nat}, kd: {Pb.kept(ds2, i2, ks) == True{} : Bool}) -> Sp.Known<ds2, i2>:
  Sp.Known{bs, j, ks, ks, f, kb, kd, Equal.trans(Nat, Pb.rank(bs, j, ks), Pb.rank(ds, i, ks), Pb.rank(ds2, i2, ks), er, er2),
    stands(D.Defs.keep(bs, ks), D.Defs.keep(ds, ks), D.Defs.keep(ds2, ks), shown, x, h, s), closed}
