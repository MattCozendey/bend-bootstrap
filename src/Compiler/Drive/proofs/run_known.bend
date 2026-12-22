# Drive: the names of a book
# ==========================
#
# A name has a def in the book, or no template. What the book's def takes is what its code
# says: only a function has arguments.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Naive/proofs/ghost.bend as Gh
import ../../Naive/proofs/sigs.bend as Sg
import ../../Face/impl.bend as Fc
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Build/impl.bend as Bd
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_kit.bend as K
import ./tab_nat.bend as T
import ./run.bend as N
import ./run_spec.bend as S
import ./run_book.bend as B
import ./run_find.bend as F
import ./run_lists.bend as Li
import ./run_plain.bend as Px
import ./run_homes.bend as H
import ./run_look.bend as Lo
import ./call_defs.bend as Cf
import ./made_names.bend as Mn

def book.of(m: Maybe<Bk.Term>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +g: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == Cf.core.of(m, k) : Maybe<&2, Bk.Def>}, +f: {Cd.Def.find(Nv.Book.code(ds), k) == Sg.dfm(m, Nv.Sigs.of(ds), k) : Maybe<&2, Cd.Def>}, -G: Type,
  a: @+g: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == None{} : Maybe<&2, Bk.Def>} -> @+f: {Cd.Def.find(Nv.Book.code(ds), k) == None{} : Maybe<&2, Cd.Def>} -> G, b: @+d: Bk.Def -> @+at: S.Def.at(ds, k, d) -> G) -> G:
  match m:
    case Some{+v}:
      b(Cf.core(k, v), g)
    case None{}:
      a(g, f)

# the book has no def k, or it has d
def book.case(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -G: Type,
  a: @+g: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == None{} : Maybe<&2, Bk.Def>} -> @+f: {Cd.Def.find(Nv.Book.code(ds), k) == None{} : Maybe<&2, Cd.Def>} -> G, b: @+d: Bk.Def -> @+at: S.Def.at(ds, k, d) -> G) -> G:
  book.of(Gh.bod(El.Book.get(ds, k)), ds, k, Cf.get(ds, k), Sg.find.code(ds, Nv.Sigs.of(ds), k), G, a, b)

# A name without a def
# --------------------

def and.first(a: Bool, -b: Bool, c: Bool, h: {b == False{} : Bool}) -> {Bool.and(Bool.and(a, b), c) == False{} : Bool}:
  match a:
    case True{}:
      %Equal.sym(Bool, b, False{}, h) : {Bool.and(_, c) == False{} : Bool}
      {==}
    case False{}:
      {==}

def none.if(b: Bool, +d: Cd.Def, +rest: List<&2, Cd.Def>, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +u: Nat, q: {Sd.Name.is_eq(Cd.Def.name(d), k) == b : Bool}, e: {Cd.Def.find.if(b, d, x => Cd.Def.find(rest, k)) == None{} : Maybe<&2, Cd.Def>},
  ih: @e: {Cd.Def.find(rest, k) == None{} : Maybe<&2, Cd.Def>} -> Lo.Lacks(B.Entries.specs(rest, ds), Nt.Fn.def{s, k, u})) -> Lo.Lacks(B.Entries.specs(Con{d, rest}, ds), Nt.Fn.def{s, k, u}):
  match b:
    case True{}:
      K.none.some(Cd.Def, Lo.Lacks(B.Entries.specs(Con{d, rest}, ds), Nt.Fn.def{s, k, u}), d, Equal.sym(Maybe<&2, Cd.Def>, Some{d}, None{}, e))
    case False{}:
      (and.first(Nt.Side.is_eq(Nt.Side.call{}, s), Sd.Name.is_eq(Cd.Def.name(d), k), Nat.is_eq(0n, u), q), ih(e))

def entries.none(kd: List<&2, Cd.Def>, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +u: Nat, e: {Cd.Def.find(kd, k) == None{} : Maybe<&2, Cd.Def>}) -> Lo.Lacks(B.Entries.specs(kd, ds), Nt.Fn.def{s, k, u}):
  match kd:
    case Nil{}:
      Unit{}
    case Con{+d, +rest}:
      none.if(Sd.Name.is_eq(Cd.Def.name(d), k), d, rest, ds, s, k, u, {==}, e, e2 => entries.none(rest, ds, s, k, u, e2))

# no template has its name
def unknown(-G: Type, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +s: Nt.Side, +k: List<&2, Word(8n)>, +u: Nat, +t: Dr.Tpl, +g: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == None{} : Maybe<&2, Bk.Def>}, +f: {Cd.Def.find(Nv.Book.code(ds), k) == None{} : Maybe<&2, Cd.Def>},
  e: Lo.Found(H.Tpls(n, ds, hs), Nt.Fn.def{s, k, u}, t)) -> G:
  +j = {Nt.Fn.def{s, k, u} : Nt.Fn}
  +a = List.append(&2, D.Spec, B.Start.specs(ds), B.Homes.specs(hs, n, ds))
  K.none.some(Dr.Tpl, G, t, (%g : {D.Spec.find(B.Home.specs.of(_, s, n, ds), j) == Some{t} : Maybe<&2, Dr.Tpl>};
    Lo.homes.find(hs, n, ds, Nt.Home.def{s, k}, u, t,
      (%Lo.find.skip(B.Start.specs(ds), B.Homes.specs(hs, n, ds), j, Lo.lacks.home(B.Start.specs(ds), Nt.Home.rt{}, 72n, Nt.Home.def{s, k}, u, {==}, H.fine.named(B.Start.specs(ds), Nt.Home.rt{}, 72n, H.start.fine(ds)))) : {_ == Some{t} : Maybe<&2, Dr.Tpl>};
        (%Lo.find.skip(B.Entries.specs(Nv.Book.code(ds), ds), a, j, entries.none(Nv.Book.code(ds), ds, s, k, u, f)) : {_ == Some{t} : Maybe<&2, Dr.Tpl>}; e)))))

# What a def takes
# ----------------

def ds.args(i: Fc.Info) -> {Fc.Info.args(Some{i}) == Dr.Info.ds(i) : List<&2, Bool>}:
  match i:
    case Fc.Info{_, _, _, _}:
      {==}

def known.args(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +d: Bk.Def, h: Mn.Known(ds, k, d)) -> {Fc.Info.args(D.Info.of(ds, k)) == Dr.Info.ds(S.Def.info(ds, d)) : List<&2, Bool>}:
  (_, (i, _)) = h
  %Equal.sym(Maybe<&2, Fc.Info>, D.Info.of(ds, k), Some{S.Def.info(ds, d)}, i) : {Fc.Info.args(_) == Dr.Info.ds(S.Def.info(ds, d)) : List<&2, Bool>}
  ds.args(S.Def.info(ds, d))

# the arguments of the def d are those of its name
def args(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +d: Bk.Def, at: S.Def.at(ds, k, d)) -> {Fc.Info.args(D.Info.of(ds, k)) == Dr.Info.ds(S.Def.info(ds, d)) : List<&2, Bool>}:
  known.args(ds, k, d, Mn.known(ds, k, d, at))

def known.code(-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -d: Bk.Def, h: Mn.Known(ds, k, d)) -> {Cd.Def.find(Nv.Book.code(ds), k) == Some{S.Def.code(ds, d)} : Maybe<&2, Cd.Def>}:
  (_, (_, f)) = h
  f

def code(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +d: Bk.Def, at: S.Def.at(ds, k, d)) -> {Cd.Def.find(Nv.Book.code(ds), k) == Some{S.Def.code(ds, d)} : Maybe<&2, Cd.Def>}:
  known.code(ds, k, d, Mn.known(ds, k, d, at))

def known.name(-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -d: Bk.Def, h: Mn.Known(ds, k, d)) -> {k == Cd.Def.name(S.Def.code(ds, d)) : List<&2, Word(8n)>}:
  (e, _) = h
  e

def name(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +d: Bk.Def, at: S.Def.at(ds, k, d)) -> {k == Cd.Def.name(S.Def.code(ds, d)) : List<&2, Word(8n)>}:
  known.name(ds, k, d, Mn.known(ds, k, d, at))

def known.info(-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -d: Bk.Def, h: Mn.Known(ds, k, d)) -> {D.Info.of(ds, k) == Some{S.Def.info(ds, d)} : Maybe<&2, Fc.Info>}:
  (_, (i, _)) = h
  i

def info(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +d: Bk.Def, at: S.Def.at(ds, k, d)) -> {D.Info.of(ds, k) == Some{S.Def.info(ds, d)} : Maybe<&2, Fc.Info>}:
  known.info(ds, k, d, Mn.known(ds, k, d, at))
