# Drive: which home has the template of a block
# =============================================
#
# The other way round: a template that the program has for the name of a block is in the
# list of the block's home.

import Base
import ../../shared.bend as Cfg
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Native/impl.bend as Nt
import ../../Native/proofs/same.bend as Same
import ../impl.bend as Dr
import ../../Build/proofs/whole.bend as Bw
import ./den.bend as D
import ./rel.bend as R
import ./tab_kit.bend as K
import ./tab_nat.bend as T
import ./run_book.bend as B
import ./run_lists.bend as Li
import ./run_plain.bend as Px
import ./run_homes.bend as H
import ./prog_find.bend as P
import ../../Flow/spec.bend as Fs

# Two lists
# ---------

def append.if(hit: Bool, -t: Dr.Tpl, -r: Maybe<&2, Dr.Tpl>, -s: Maybe<&2, Dr.Tpl>, -n: Maybe<&2, Dr.Tpl>, e: {s == D.Tpl.or(r, z => n) : Maybe<&2, Dr.Tpl>}) ->
  {D.Spec.find.if(hit, t, u => s) == D.Tpl.or(D.Spec.find.if(hit, t, u => r), z => n) : Maybe<&2, Dr.Tpl>}:
  match hit:
    case True{}:
      {==}
    case False{}:
      e

def find.append(as: List<&2, D.Spec>, +bs: List<&2, D.Spec>, +f: Nt.Fn) -> {D.Spec.find(List.append(&2, D.Spec, as, bs), f) == D.Tpl.or(D.Spec.find(as, f), z => D.Spec.find(bs, f)) : Maybe<&2, Dr.Tpl>}:
  match as:
    case Nil{}:
      {==}
    case Con{D.Spec{+g, t, _, _}, +rest}:
      append.if(Nt.Fn.is_eq(g, f), t, D.Spec.find(rest, f), D.Spec.find(List.append(&2, D.Spec, rest, bs), f), D.Spec.find(bs, f), find.append(rest, bs, f))

# no entry of ss has the name f
def Lacks(ss: List<&2, D.Spec>, +f: Nt.Fn) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{D.Spec{j, _, _, _}, rest}:
      R.P2({Nt.Fn.is_eq(j, f) == False{} : Bool}, Lacks(rest, f))

def lacks.none(ss: List<&2, D.Spec>, +f: Nt.Fn, l: Lacks(ss, f)) -> {D.Spec.find(ss, f) == None{} : Maybe<&2, Dr.Tpl>}:
  match ss:
    case Nil{}:
      {==}
    case Con{D.Spec{+j, +t, _, _}, +rest}:
      (e, l2) = l
      %Equal.sym(Bool, Nt.Fn.is_eq(j, f), False{}, e) : {D.Spec.find.if(_, t, u => D.Spec.find(rest, f)) == None{} : Maybe<&2, Dr.Tpl>}
      lacks.none(rest, f, l2)

# after a list that lacks the name
def find.skip(+as: List<&2, D.Spec>, +bs: List<&2, D.Spec>, +f: Nt.Fn, l: Lacks(as, f)) -> {D.Spec.find(List.append(&2, D.Spec, as, bs), f) == D.Spec.find(bs, f) : Maybe<&2, Dr.Tpl>}:
  Equal.trans(Maybe<&2, Dr.Tpl>, D.Spec.find(List.append(&2, D.Spec, as, bs), f), D.Tpl.or(D.Spec.find(as, f), z => D.Spec.find(bs, f)), D.Spec.find(bs, f), find.append(as, bs, f),
    (%Equal.sym(Maybe<&2, Dr.Tpl>, D.Spec.find(as, f), None{}, lacks.none(as, f, l)) : {D.Tpl.or(_, z => D.Spec.find(bs, f)) == D.Spec.find(bs, f) : Maybe<&2, Dr.Tpl>}; {==}))

# a list of another home lacks the names of h
def lacks.home(ss: List<&2, D.Spec>, +g: Nt.Home, -lo: Nat, +h: Nt.Home, +v: Nat, +e: {Nt.Home.is_eq(g, h) == False{} : Bool}, n: Li.Named(ss, g, lo)) -> Lacks(ss, Nt.Home.fn(h, v)):
  match ss:
    case Nil{}:
      Unit{}
    case Con{D.Spec{+j, _, _, _}, rest}:
      ((+u, (a, _)), r) = n
      ((%Equal.sym(Nt.Fn, j, Nt.Home.fn(g, u), a) : {Nt.Fn.is_eq(_, Nt.Home.fn(h, v)) == False{} : Bool}; P.home.other(g, h, u, v, e)), lacks.home(rest, g, lo, h, v, e, r))

# The homes
# ---------

# a template in one of two lists, r: what the first one says
def or.first(r: Maybe<&2, Dr.Tpl>, -n: Maybe<&2, Dr.Tpl>, -t: Dr.Tpl, -G: Type, e: {D.Tpl.or(r, z => n) == Some{t} : Maybe<&2, Dr.Tpl>}, a: {r == Some{t} : Maybe<&2, Dr.Tpl>} -> G, b: {n == Some{t} : Maybe<&2, Dr.Tpl>} -> G) -> G:
  match r:
    case Some{_}:
      a(e)
    case None{}:
      b(e)

def Found(-ss: List<&2, D.Spec>, -f: Nt.Fn, -t: Dr.Tpl) -> Data:
  {D.Spec.find(ss, f) == Some{t} : Maybe<&2, Dr.Tpl>}

def homes.if(~limits: Cfg.Limits, b: Bool, +g: Nt.Home, +rest: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +h: Nt.Home, +v: Nat, +t: Dr.Tpl, +q: {Nt.Home.is_eq(g, h) == b : Bool},
  e: Found(List.append(&2, D.Spec, B.Home.specs(~limits, g, n, ds), B.Homes.specs(~limits, rest, n, ds)), Nt.Home.fn(h, v), t), ih: Found(B.Homes.specs(~limits, rest, n, ds), Nt.Home.fn(h, v), t) -> Found(B.Home.specs(~limits, h, n, ds), Nt.Home.fn(h, v), t)) -> Found(B.Home.specs(~limits, h, n, ds), Nt.Home.fn(h, v), t):
  match b:
    case True{}:
      +f = Nt.Home.fn(h, v)
      or.first(D.Spec.find(B.Home.specs(~limits, g, n, ds), f), D.Spec.find(B.Homes.specs(~limits, rest, n, ds), f), t, Found(B.Home.specs(~limits, h, n, ds), f, t),
        (%find.append(B.Home.specs(~limits, g, n, ds), B.Homes.specs(~limits, rest, n, ds), f) : {_ == Some{t} : Maybe<&2, Dr.Tpl>}; e),
        a => (%Same.home.eq(g, h, q) : Found(B.Home.specs(~limits, _, n, ds), f, t); a), ih)
    case False{}:
      +f = Nt.Home.fn(h, v)
      ih((%find.skip(B.Home.specs(~limits, g, n, ds), B.Homes.specs(~limits, rest, n, ds), f, lacks.home(B.Home.specs(~limits, g, n, ds), g, H.Home.first(g), h, v, q, H.fine.named(B.Home.specs(~limits, g, n, ds), g, H.Home.first(g), H.home.fine(~limits, g, n, ds)))) : {_ == Some{t} : Maybe<&2, Dr.Tpl>}; e))

# a template for a name of the home h comes from the list of h
def homes.find(~limits: Cfg.Limits, hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +h: Nt.Home, +v: Nat, +t: Dr.Tpl, e: Found(B.Homes.specs(~limits, hs, n, ds), Nt.Home.fn(h, v), t)) -> Found(B.Home.specs(~limits, h, n, ds), Nt.Home.fn(h, v), t):
  match hs:
    case Nil{}:
      K.none.some(Dr.Tpl, Found(B.Home.specs(~limits, h, n, ds), Nt.Home.fn(h, v), t), t, e)
    case Con{+g, +rest}:
      homes.if(~limits, Nt.Home.is_eq(g, h), g, rest, n, ds, h, v, t, {==}, e, a => homes.find(~limits, rest, n, ds, h, v, t, a))

# The whole list
# --------------

# the calls of the defs have the number 0
def entries.lacks(kd: List<&2, Cd.Def>, +ds: List<&2, Bk.Def>, s: Nt.Side, +k: List<&2, Word(8n)>, u: Nat, +l: T.Le(Px.Side.first(s), u)) -> Lacks(B.Entries.specs(kd, ds), Nt.Fn.def{s, k, u}):
  match kd s u:
    case Nil{} _ _:
      Unit{}
    case Con{+d, rest} Nt.Side.call{} 0n:
      K.ff(Lacks(B.Entries.specs(Con{d, rest}, ds), Nt.Fn.def{Nt.Side.call{}, k, 0n}), l)
    case Con{+d, rest} Nt.Side.call{} 1n+(+v):
      (Bo.and.f.r(Sd.Name.is_eq(Cd.Def.name(d), k), False{}, {==}), entries.lacks(rest, ds, Nt.Side.call{}, k, 1n+v, l))
    case Con{+d, rest} Nt.Side.value{} +v:
      ({==}, entries.lacks(rest, ds, Nt.Side.value{}, k, v, l))
    case Con{+d, rest} Nt.Side.tree{} +v:
      ({==}, entries.lacks(rest, ds, Nt.Side.tree{}, k, v, l))

def entries.rt(kd: List<&2, Cd.Def>, +ds: List<&2, Bk.Def>, +u: Nat) -> Lacks(B.Entries.specs(kd, ds), Nt.Fn.rt{u}):
  match kd:
    case Nil{}:
      Unit{}
    case Con{+d, rest}:
      ({==}, entries.rt(rest, ds, u))

# but for the calls, a template for a block of a def comes from its home
def def.find(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +s: Nt.Side, +k: List<&2, Word(8n)>, +u: Nat, +t: Dr.Tpl, l: T.Le(Px.Side.first(s), u), e: Found(H.Tpls(~limits, n, ds, hs), Nt.Fn.def{s, k, u}, t)) -> Found(B.Home.specs(~limits, Nt.Home.def{s, k}, n, ds), Nt.Fn.def{s, k, u}, t):
  +f = {Nt.Fn.def{s, k, u} : Nt.Fn}
  +a = List.append(&2, D.Spec, B.Start.specs(~limits, ds), B.Homes.specs(~limits, hs, n, ds))
  homes.find(~limits, hs, n, ds, Nt.Home.def{s, k}, u, t,
    (%find.skip(B.Start.specs(~limits, ds), B.Homes.specs(~limits, hs, n, ds), f, lacks.home(B.Start.specs(~limits, ds), Nt.Home.rt{}, Fs.Prog.start(), Nt.Home.def{s, k}, u, {==}, H.fine.named(B.Start.specs(~limits, ds), Nt.Home.rt{}, Fs.Prog.start(), H.start.fine(~limits, ds)))) : {_ == Some{t} : Maybe<&2, Dr.Tpl>};
      (%find.skip(B.Entries.specs(Bw.Book.made(ds), ds), a, f, entries.lacks(Bw.Book.made(ds), ds, s, k, u, l)) : {_ == Some{t} : Maybe<&2, Dr.Tpl>}; e)))

# one for a block of the runtime comes from the start
def rt.find(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +u: Nat, +t: Dr.Tpl, e: Found(H.Tpls(~limits, n, ds, hs), Nt.Fn.rt{u}, t)) -> Found(B.Start.specs(~limits, ds), Nt.Fn.rt{u}, t):
  +f = {Nt.Fn.rt{u} : Nt.Fn}
  +a = List.append(&2, D.Spec, B.Start.specs(~limits, ds), B.Homes.specs(~limits, hs, n, ds))
  or.first(D.Spec.find(B.Start.specs(~limits, ds), f), D.Spec.find(B.Homes.specs(~limits, hs, n, ds), f), t, Found(B.Start.specs(~limits, ds), f, t),
    (%find.append(B.Start.specs(~limits, ds), B.Homes.specs(~limits, hs, n, ds), f) : {_ == Some{t} : Maybe<&2, Dr.Tpl>};
      (%find.skip(B.Entries.specs(Bw.Book.made(ds), ds), a, f, entries.rt(Bw.Book.made(ds), ds, u)) : {_ == Some{t} : Maybe<&2, Dr.Tpl>}; e)),
    b => b, b => K.none.some(Dr.Tpl, Found(B.Start.specs(~limits, ds), f, t), t, homes.find(~limits, hs, n, ds, Nt.Home.rt{}, u, t, b)))
