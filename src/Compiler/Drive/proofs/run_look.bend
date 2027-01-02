# Drive: which home has the template of a block
# =============================================
#
# The other way round: a template that the program has for the name of a block is in the
# list of the block's home.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Native/impl.bend as Nt
import ../impl.bend as Dr
import ../../Build/proofs/whole.bend as Bw
import ./den.bend as D
import ./tab_nat.bend as T
import ./run_book.bend as B
import ./run_lists.bend as Li
import ./run_plain.bend as Px
import ./run_homes.bend as H
import ./prog_find.bend as P
import ../../Flow/spec.bend as Fs
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/bools.bend as Bo

# Two lists
# ---------


def find.append(as: List<&2, D.Spec>, +bs: List<&2, D.Spec>, +f: Nt.Fn) -> {D.Spec.find(List.append(&2, D.Spec, as, bs), f) == D.Tpl.or(D.Spec.find(as, f), z => D.Spec.find(bs, f)) : Maybe<&2, Dr.Tpl>}:
  match as:
    case Nil{}:
      {==}
    case Con{D.Spec{+g, +t, _, _}, +rest}:
      By.bool(Nt.Fn.is_eq(g, f), hit => {D.Spec.find.if(hit, t, u => D.Spec.find(List.append(&2, D.Spec, rest, bs), f)) == D.Tpl.or(D.Spec.find.if(hit, t, u => D.Spec.find(rest, f)), z2 => D.Spec.find(bs, f)) : Maybe<&2, Dr.Tpl>}, {==}, find.append(rest, bs, f))

# no entry of ss has the name f
def Lacks(ss: List<&2, D.Spec>, +f: Nt.Fn) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{D.Spec{j, _, _, _}, rest}:
      K1.P2(K1.No(Nt.Fn.is_eq(j, f)), Lacks(rest, f))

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
  -t1 = D.Spec.find(bs, f)
  Equal.trans(Maybe<&2, Dr.Tpl>, D.Spec.find(List.append(&2, D.Spec, as, bs), f), D.Tpl.or(D.Spec.find(as, f), z => t1), t1, find.append(as, bs, f),
    (%Equal.sym(Maybe<&2, Dr.Tpl>, D.Spec.find(as, f), None{}, lacks.none(as, f, l)) : {D.Tpl.or(_, z => t1) == t1 : Maybe<&2, Dr.Tpl>}; {==}))

# a list of another home lacks the names of h
def lacks.home(ss: List<&2, D.Spec>, +g: Nt.Home, -lo: Nat, +h: Nt.Home, +v: Nat, +e: K1.No(Nt.Home.is_eq(g, h)), n: Li.Named(ss, g, lo)) -> Lacks(ss, Nt.Home.fn(h, v)):
  match ss:
    case Nil{}:
      Unit{}
    case Con{D.Spec{+j, _, _, _}, rest}:
      ((+u, (a, _)), r) = n
      ((%Equal.sym(Nt.Fn, j, Nt.Home.fn(g, u), a) : K1.No(Nt.Fn.is_eq(_, Nt.Home.fn(h, v))); P.home.other(g, h, u, v, e)), lacks.home(rest, g, lo, h, v, e, r))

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

# a template for a name of the home h comes from the list of h
def homes.find(hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +h: Nt.Home, +v: Nat, +t: Dr.Tpl, +e: Found(B.Homes.specs(hs, n, ds), Nt.Home.fn(h, v), t)) -> Found(B.Home.specs(h, n, ds), Nt.Home.fn(h, v), t):
  match hs:
    case Nil{}:
      K1.none.some(Dr.Tpl, Found(B.Home.specs(h, n, ds), Nt.Home.fn(h, v), t), t, e)
    case Con{+g, +rest}:
      +t2 = B.Homes.specs(rest, n, ds)
      +t1 = B.Home.specs(g, n, ds)
      By.bool.of(Nt.Home.is_eq(g, h), b => Found(B.Home.specs(h, n, ds), Nt.Home.fn(h, v), t), +q => (+f = Nt.Home.fn(h, v); or.first(D.Spec.find(t1, f), D.Spec.find(t2, f), t, Found(B.Home.specs(h, n, ds), f, t), (%find.append(t1, t2, f) : {_ == Some{t} : Maybe<&2, Dr.Tpl>}; e), a2 => (%P.home.eq(g, h, q) : Found(B.Home.specs(_, n, ds), f, t); a2), a => homes.find(rest, n, ds, h, v, t, a))), q => (+f = Nt.Home.fn(h, v); homes.find(rest, n, ds, h, v, t, (%find.skip(t1, t2, f, lacks.home(t1, g, H.Home.first(g), h, v, q, H.fine.named(t1, g, H.Home.first(g), H.home.fine(g, n, ds)))) : {_ == Some{t} : Maybe<&2, Dr.Tpl>}; e))))

# The whole list
# --------------

# the calls of the defs have the number 0
def entries.lacks(kd: List<&2, Cd.Def>, +ds: List<&2, Bk.Def>, s: Nt.Side, +k: List<&2, Word(8n)>, u: Nat, +l: T.Le(Px.Side.first(s), u)) -> Lacks(B.Entries.specs(kd, ds), Nt.Fn.def{s, k, u}):
  match kd s u:
    case Nil{} _ _:
      Unit{}
    case Con{_, _} Nt.Side.call{} 0n:
      K1.ff(Lacks(B.Entries.specs(kd, ds), Nt.Fn.def{s, k, 0n}), l)
    case Con{+d, rest} Nt.Side.call{} 1n+(+v):
      (Bo.and.fr(Sd.Name.is_eq(Cd.Def.name(d), k), False{}, {==}), entries.lacks(rest, ds, s, k, 1n+v, l))
    case Con{_, rest} Nt.Side.value{} +v:
      ({==}, entries.lacks(rest, ds, s, k, v, l))
    case Con{_, rest} Nt.Side.tree{} +v:
      ({==}, entries.lacks(rest, ds, s, k, v, l))

def entries.rt(kd: List<&2, Cd.Def>, +ds: List<&2, Bk.Def>, +u: Nat) -> Lacks(B.Entries.specs(kd, ds), Nt.Fn.rt{u}):
  match kd:
    case Nil{}:
      Unit{}
    case Con{_, rest}:
      ({==}, entries.rt(rest, ds, u))

# one for a block of the runtime comes from the start
def rt.find(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +u: Nat, +t: Dr.Tpl, e: Found(H.Tpls(n, ds, hs), Nt.Fn.rt{u}, t)) -> Found(B.Start.specs(ds), Nt.Fn.rt{u}, t):
  +t1 = B.Start.specs(ds)
  +f = {Nt.Fn.rt{u} : Nt.Fn}
  +a = B.append.specs(ds, hs, n)
  or.first(D.Spec.find(t1, f), D.Spec.find(B.Homes.specs(hs, n, ds), f), t, Found(t1, f, t),
    (%find.append(t1, B.Homes.specs(hs, n, ds), f) : {_ == Some{t} : Maybe<&2, Dr.Tpl>};
      (%find.skip(B.Entries.specs(Bw.Book.made(ds), ds), a, f, entries.rt(Bw.Book.made(ds), ds, u)) : {_ == Some{t} : Maybe<&2, Dr.Tpl>}; e)),
    b => b, b => K1.none.some(Dr.Tpl, Found(t1, f, t), t, homes.find(hs, n, ds, Nt.Home.rt{}, u, t, b)))
