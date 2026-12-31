# The engine: what a program from nothing keeps
# =============================================
#
# odd: each home of a program that names a hidden function of another one is in the list that
# Edits.odd makes. stay: the program that a walk finds stays (La.Stay): its homes have their
# objects in the engine, and miss no home that has a def.

import Base
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/shared/label.bend as Lb
import ../../../Targets/Wasm/Link/numbers.bend as Nb
import ../../../Targets/shared/proofs/home_order.bend as O
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Shared/proofs/kit.bend as K
import ../core.bend as Co
import ./ops.bend as Op
import ./laws.bend as La
# the proof of a law that is used here
import ../../../Targets/shared/walk.bend as Wk
import ../../../Targets/shared/backend.bend as Be
import ../../../Targets/shared/parts.bend as Pt
import ../../../Compiler/shared.bend as Cfg
import ./tab_laws.bend as Pf

# Homes that are there
# --------------------

def is.some(-TO: Data, m: Maybe<&2, Wk.Seen<TO>>, -o: TO, e: {Wk.Seen.obj(TO, m) == Some{o} : Maybe<&2, TO>}) -> {Maybe.is_some(&2, Wk.Seen<TO>, m) == True{} : Bool}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      K.none.some(TO, {False{} == True{} : Bool}, o, e)

def get.if(-TO: Data, c: Cmp, +j: Nt.Home, +i: Nt.Home, +p: TO, +q: TO, -m: Maybe<&2, Nb.Part>, +hs: Hm.Homes<Wk.Seen<TO>>, ec: {Hm.Home.cmp(j, i) == c : Cmp}, e: {G.Its(TO, Lb.Sorted.find.if(Nb.Part, c, Pt.Part{i, p}, u => m)) == Some{q} : Maybe<&2, TO>},
  a: {Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, i, hs)) == Some{p} : Maybe<&2, TO>}, ih: {G.Its(TO, m) == Some{q} : Maybe<&2, TO>} -> {Maybe.is_some(&2, Wk.Seen<TO>, Hm.Homes.get(Wk.Seen<TO>, j, hs)) == True{} : Bool}) -> {Maybe.is_some(&2, Wk.Seen<TO>, Hm.Homes.get(Wk.Seen<TO>, j, hs)) == True{} : Bool}:
  match c:
    case LT{}:
      K.none.some(TO, {Maybe.is_some(&2, Wk.Seen<TO>, Hm.Homes.get(Wk.Seen<TO>, j, hs)) == True{} : Bool}, q, e)
    case EQ{}:
      %Equal.sym(Nt.Home, j, i, O.home.eq(j, i, ec)) : {Maybe.is_some(&2, Wk.Seen<TO>, Hm.Homes.get(Wk.Seen<TO>, _, hs)) == True{} : Bool}
      is.some(TO, Hm.Homes.get(Wk.Seen<TO>, i, hs), p, a)
    case GT{}:
      ih(e)

# a home of the program is in the table
def get(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, gs: G.Reg(TO), +g: G.Reg(TO), +hs: Hm.Homes<Wk.Seen<TO>>, +ss: List<&2, Nt.Home>, +f: Nat, +ds: List<&2, Bk.Def>, +j: Nt.Home, +q: TO, r: La.Reached(~lim, ~TO, ~mk, ~hom, ~nam, gs, g, hs, ss, f, ds), e: {G.Get(TO, gs, j) == Some{q} : Maybe<&2, TO>}) -> {Maybe.is_some(&2, Wk.Seen<TO>, Hm.Homes.get(Wk.Seen<TO>, j, hs)) == True{} : Bool}:
  match gs:
    case Nil{}:
      K.none.some(TO, {Maybe.is_some(&2, Wk.Seen<TO>, Hm.Homes.get(Wk.Seen<TO>, j, hs)) == True{} : Bool}, q, e)
    case Con{Pt.Part{+i, +p}, +rest}:
      (_, r1) = r
      (a, r2) = r1
      (_, r3) = r2
      (_, r4) = r3
      get.if(TO, Hm.Home.cmp(j, i), j, i, p, q, G.Find(TO, rest, j), hs, {==}, e, a, x => get(~lim, ~TO, ~mk, ~hom, ~nam, rest, g, hs, ss, f, ds, j, q, r4, x))

# Homes without a def
# -------------------

def out.none(-TO: Data, o: Wk.Out<TO>, -b: Bd.Book, e: {La.Got.obj(TO, Bd.Book, Wk.Got{Some{o}, b}) == None{} : Maybe<&2, TO>}) -> {False{} == True{} : Bool}:
  match o:
    case Wk.Out{+q, _, _}:
      K.none.some(TO, {False{} == True{} : Bool}, q, Equal.sym(Maybe<&2, TO>, Some{q}, None{}, e))

def free.of(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, d: Maybe<&2, Bk.Def>, +kn: Bd.Known, +s: Nt.Side, -b: Bd.Book, e: {La.Got.obj(TO, Bd.Book, Wk.Got{Wk.Known.made(~lim, ~TO, ~mk, d, kn, s), b}) == None{} : Maybe<&2, TO>}) -> {Bool.not(Maybe.is_some(&2, Bk.Def, d)) == True{} : Bool}:
  match d:
    case Some{+d0}:
      out.none(TO, Wk.Known.out(~lim, ~TO, ~mk, kn, s, d0), b, e)
    case None{}:
      {==}

# a home that a fresh compile has no object for has no def in the engine
def free(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: R -> L, j: Nt.Home, +n: Op.Seed<R>, +h: Op.Ops(TO, L), +ds: List<&2, Bk.Def>, +same: Op.Same(TO, L, ds, h), e: {La.Object(~lim, ~TO, ~mk, Op.Seed.fuel(R, n), ds, j) == None{} : Maybe<&2, TO>}) -> {Be.Home.is_free(j, Co.Engine.defs(R, TO, L, Op.run(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, h, n))) == True{} : Bool}:
  match j:
    case Nt.Home.rt{}:
      {==}
    case Nt.Home.def{+s, +k}:
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Co.Engine.defs(R, TO, L, Op.run(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, h, n))), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), La.the_defs(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, n, h, ds, same, k)) : {Bool.not(Maybe.is_some(&2, Bk.Def, _)) == True{} : Bool}
      free.of(~lim, ~TO, ~mk, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Op.Fresh(~lim, Op.Seed.fuel(R, n), ds), s, Op.Fresh.book(~lim, Op.Seed.fuel(R, n), ds), e)

def there.one(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~emp: R -> L, m: Maybe<&2, TO>, +j: Nt.Home, +g: G.Reg(TO), +hs: Hm.Homes<Wk.Seen<TO>>, +ss: List<&2, Nt.Home>, +n: Op.Seed<R>, +h: Op.Ops(TO, L), +ds: List<&2, Bk.Def>, +same: Op.Same(TO, L, ds, h), r: La.Reached(~lim, ~TO, ~mk, ~hom, ~nam, g, g, hs, ss, Op.Seed.fuel(R, n), ds), e: {G.Get(TO, g, j) == m : Maybe<&2, TO>},
  u: La.Unless(Maybe.is_some(&2, TO, m), {La.Object(~lim, ~TO, ~mk, Op.Seed.fuel(R, n), ds, j) == None{} : Maybe<&2, TO>})) -> {Bool.or(Wk.Homes.has(Wk.Seen<TO>, j, hs), Be.Home.is_free(j, Co.Engine.defs(R, TO, L, Op.run(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, h, n)))) == True{} : Bool}:
  match m:
    case Some{+q}:
      %Equal.sym(Bool, Wk.Homes.has(Wk.Seen<TO>, j, hs), True{}, get(~lim, ~TO, ~mk, ~hom, ~nam, g, g, hs, ss, Op.Seed.fuel(R, n), ds, j, q, r, e)) : {Bool.or(_, Be.Home.is_free(j, Co.Engine.defs(R, TO, L, Op.run(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, h, n)))) == True{} : Bool}
      {==}
    case None{}:
      Bo.or.r(Wk.Homes.has(Wk.Seen<TO>, j, hs), Be.Home.is_free(j, Co.Engine.defs(R, TO, L, Op.run(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, h, n))), free(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, j, n, h, ds, same, u))

def there(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~emp: R -> L, js: List<&2, Nt.Home>, +g: G.Reg(TO), +hs: Hm.Homes<Wk.Seen<TO>>, +ss: List<&2, Nt.Home>, +n: Op.Seed<R>, +h: Op.Ops(TO, L), +ds: List<&2, Bk.Def>, +same: Op.Same(TO, L, ds, h), +r: La.Reached(~lim, ~TO, ~mk, ~hom, ~nam, g, g, hs, ss, Op.Seed.fuel(R, n), ds), t: La.There(~lim, ~TO, ~mk, js, g, Op.Seed.fuel(R, n), ds)) ->
  {Co.Homes.are_there(TO, js, hs, Co.Engine.defs(R, TO, L, Op.run(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, h, n))) == True{} : Bool}:
  match js:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      (a, b) = t
      K.and.i(Bool.or(Wk.Homes.has(Wk.Seen<TO>, j, hs), Be.Home.is_free(j, Co.Engine.defs(R, TO, L, Op.run(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, h, n)))), Co.Homes.are_there(TO, rest, hs, Co.Engine.defs(R, TO, L, Op.run(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, h, n))), there.one(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~nam, ~emp, G.Get(TO, g, j), j, g, hs, ss, n, h, ds, same, r, {==}, a), there(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~nam, ~emp, rest, g, hs, ss, n, h, ds, same, r, b))

# FACT: a program whose objects the engine has, stays
def stay(~lim: Cfg.Limits, ~R: Data, ~TO: Data, ~L: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~emp: R -> L, gs: G.Reg(TO), +g: G.Reg(TO), +hs: Hm.Homes<Wk.Seen<TO>>, +ss: List<&2, Nt.Home>, +n: Op.Seed<R>, +h: Op.Ops(TO, L), +ds: List<&2, Bk.Def>, +same: Op.Same(TO, L, ds, h), +l: L, +k: Nat, +os: List<&2, Nt.Home>, +all: La.Reached(~lim, ~TO, ~mk, ~hom, ~nam, g, g, hs, ss, Op.Seed.fuel(R, n), ds),
  r: La.Reached(~lim, ~TO, ~mk, ~hom, ~nam, gs, g, hs, ss, Op.Seed.fuel(R, n), ds), d: La.Had(R, TO, L, gs, Op.run(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, h, n))) -> La.Stay(~R, ~TO, ~L, ~hom, ~nam, gs, Co.Last{l, hs, k, ss, os, Co.Picked.empty()}, Op.run(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~emp, h, n)):
  match gs:
    case Nil{}:
      Unit{}
    case Con{Pt.Part{+i, +o}, +rest}:
      (_, r1) = r
      (a, r2) = r1
      (b, r3) = r2
      (t, r4) = r3
      (c, d2) = d
      ((a, (b, (c, there(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~nam, ~emp, hom(o), g, hs, ss, n, h, ds, same, all, t)))), stay(~lim, ~R, ~TO, ~L, ~mk, ~hom, ~nam, ~emp, rest, g, hs, ss, n, h, ds, same, l, k, os, all, r4, d2))
