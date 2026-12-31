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
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/shared/label.bend as Lb
import ../../../Targets/Wasm/Link/numbers.bend as Nb
import ../../../Targets/shared/proofs/home_order.bend as O
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as En
import ./prog_one.bend as Po
import ../core.bend as Co
import ./ops.bend as Op
import ./turns.bend as Tn
import ./laws.bend as La
# the proof of a law that is used here
import ./tab_laws.bend as Ta
import ../../../Targets/Wasm/Build/impl.bend as Bui
import ../../../Targets/shared/walk.bend as Wk
import ../../../Compiler/Native/proofs/same.bend as Same
import ../../../Targets/shared/backend.bend as Be
import ../../../Targets/shared/parts.bend as Pt

# Hidden functions
# ----------------

def One(+h: Nt.Home, +o: Ob.Obj, +os: List<&2, Nt.Home>) -> Data:
  {Bool.or(Lk.Home.keeps(h, o), En.Homes.are_in(os, h)) == True{} : Bool}

def or.more(a: Bool, b: Bool, -c: Bool, e: {Bool.or(a, c) == True{} : Bool}) -> {Bool.or(a, Bool.or(b, c)) == True{} : Bool}:
  match a b:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      e

def odd.more(g: G.Reg(Ob.Obj), +i: Nt.Home, +os: List<&2, Nt.Home>, q: Tn.Odd(g, os)) -> Tn.Odd(g, Con{i, os}):
  match g:
    case Nil{}:
      Unit{}
    case Con{Pt.Part{+h, +o}, +rest}:
      (a, b) = q
      %Po.homes.or(i, os, h) :
        K.P2({Bool.or(Lk.Home.keeps(h, o), _) == True{} : Bool}, Tn.Odd(rest, Con{i, os}))
      (or.more(Lk.Home.keeps(h, o), Nt.Home.is_eq(i, h), En.Homes.are_in(os, h), a), odd.more(rest, i, os, b))

def odd.if(b: Bool, +h: Nt.Home, +os: List<&2, Nt.Home>, +g: G.Reg(Ob.Obj), q: Tn.Odd(g, os)) -> Tn.Odd(g, En.Home.odd.if(b, h, os)):
  match b:
    case True{}:
      q
    case False{}:
      odd.more(g, h, os, q)

def one.new(b: Bool, +h: Nt.Home, +o: Ob.Obj, +os: List<&2, Nt.Home>, e: {Lk.Home.keeps(h, o) == b : Bool}) -> One(h, o, En.Home.odd.if(b, h, os)):
  match b:
    case True{}:
      %Equal.sym(Bool, Lk.Home.keeps(h, o), True{}, e) : {Bool.or(_, En.Homes.are_in(os, h)) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Bool, Lk.Home.keeps(h, o), False{}, e) : {Bool.or(_, En.Homes.are_in(Con{h, os}, h)) == True{} : Bool}
      Po.homes.head(h, os, h, Same.home.refl(h))

def odd.set.if(c: Cmp, +h: Nt.Home, +o: Ob.Obj, +i: Nt.Home, +p: Ob.Obj, +rest: G.Reg(Ob.Obj), -s: G.Reg(Ob.Obj), +os: List<&2, Nt.Home>, n: One(h, o, os), a: One(i, p, os), b: Tn.Odd(rest, os), ih: Tn.Odd(s, os)) ->
  Tn.Odd(Lb.Sorted.set.if(Nb.Part, c, Pt.Part{h, o}, Pt.Part{i, p}, rest, u => s), os):
  match c:
    case LT{}:
      (n, (a, b))
    case EQ{}:
      (n, b)
    case GT{}:
      (a, ih)

def odd.set(g: G.Reg(Ob.Obj), +h: Nt.Home, +o: Ob.Obj, +os: List<&2, Nt.Home>, +n: One(h, o, os), q: Tn.Odd(g, os)) -> Tn.Odd(G.Reg.set(Ob.Obj, g, h, o), os):
  match g:
    case Nil{}:
      (n, Unit{})
    case Con{Pt.Part{+i, +p}, +rest}:
      (a, +b) = q
      odd.set.if(Hm.Home.cmp(h, i), h, o, i, p, rest, G.Reg.set(Ob.Obj, rest, h, o), os, n, a, b, odd.set(rest, h, o, os, n, b))

def odd.cut.if(c: Cmp, +i: Nt.Home, +p: Ob.Obj, +rest: G.Reg(Ob.Obj), -s: G.Reg(Ob.Obj), +os: List<&2, Nt.Home>, a: One(i, p, os), b: Tn.Odd(rest, os), ih: Tn.Odd(s, os)) -> Tn.Odd(Lb.Sorted.cut.if(Nb.Part, c, Pt.Part{i, p}, rest, u => s), os):
  match c:
    case LT{}:
      (a, b)
    case EQ{}:
      b
    case GT{}:
      (a, ih)

def odd.cut(g: G.Reg(Ob.Obj), +h: Nt.Home, +os: List<&2, Nt.Home>, q: Tn.Odd(g, os)) -> Tn.Odd(G.Reg.cut(Ob.Obj, g, h), os):
  match g:
    case Nil{}:
      Unit{}
    case Con{Pt.Part{+i, +p}, +rest}:
      (a, +b) = q
      odd.cut.if(Hm.Home.cmp(h, i), i, p, rest, G.Reg.cut(Ob.Obj, rest, h), os, a, b, odd.cut(rest, h, os, b))

# FACT: after the edits es the list has the homes that it needs
def odd(es: List<&2, Be.Edit<Ob.Obj>>, +g: G.Reg(Ob.Obj), +os: List<&2, Nt.Home>, +q: Tn.Odd(g, os)) -> Tn.Odd(G.Reg.edits(Ob.Obj, es, g), En.Edits.odd(es, os)):
  match es:
    case Nil{}:
      q
    case Con{Be.Edit{+h, _, Some{+o}}, +rest}:
      +b = Lk.Home.keeps(h, o)
      +os2 = En.Home.odd.if(b, h, os)
      odd(rest, G.Reg.set(Ob.Obj, g, h, o), os2, odd.set(g, h, o, os2, one.new(b, h, o, os, {==}), odd.if(b, h, os, g, q)))
    case Con{Be.Edit{+h, _, None{}}, +rest}:
      odd(rest, G.Reg.cut(Ob.Obj, g, h), os, odd.cut(g, h, os, q))

# Homes that are there
# --------------------

def is.some(m: Maybe<&2, Wk.Seen<Ob.Obj>>, -o: Ob.Obj, e: {Wk.Seen.obj(Ob.Obj, m) == Some{o} : Maybe<&2, Ob.Obj>}) -> {Maybe.is_some(&2, Wk.Seen<Ob.Obj>, m) == True{} : Bool}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      K.none.some(Ob.Obj, {False{} == True{} : Bool}, o, e)

def get.if(c: Cmp, +j: Nt.Home, +i: Nt.Home, +p: Ob.Obj, +q: Ob.Obj, -m: Maybe<&2, Nb.Part>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, ec: {Hm.Home.cmp(j, i) == c : Cmp}, e: {G.Its(Ob.Obj, Lb.Sorted.find.if(Nb.Part, c, Pt.Part{i, p}, u => m)) == Some{q} : Maybe<&2, Ob.Obj>},
  a: {Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, hs)) == Some{p} : Maybe<&2, Ob.Obj>}, ih: {G.Its(Ob.Obj, m) == Some{q} : Maybe<&2, Ob.Obj>} -> {Maybe.is_some(&2, Wk.Seen<Ob.Obj>, Hm.Homes.get(Wk.Seen<Ob.Obj>, j, hs)) == True{} : Bool}) -> {Maybe.is_some(&2, Wk.Seen<Ob.Obj>, Hm.Homes.get(Wk.Seen<Ob.Obj>, j, hs)) == True{} : Bool}:
  match c:
    case LT{}:
      K.none.some(Ob.Obj, {Maybe.is_some(&2, Wk.Seen<Ob.Obj>, Hm.Homes.get(Wk.Seen<Ob.Obj>, j, hs)) == True{} : Bool}, q, e)
    case EQ{}:
      %Equal.sym(Nt.Home, j, i, O.home.eq(j, i, ec)) : {Maybe.is_some(&2, Wk.Seen<Ob.Obj>, Hm.Homes.get(Wk.Seen<Ob.Obj>, _, hs)) == True{} : Bool}
      is.some(Hm.Homes.get(Wk.Seen<Ob.Obj>, i, hs), p, a)
    case GT{}:
      ih(e)

# a home of the program is in the table
def get(gs: G.Reg(Ob.Obj), +g: G.Reg(Ob.Obj), +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +ss: List<&2, Nt.Home>, +f: Nat, +ds: List<&2, Bk.Def>, +j: Nt.Home, +q: Ob.Obj, r: La.Reached(gs, g, hs, ss, f, ds), e: {G.Get(Ob.Obj, gs, j) == Some{q} : Maybe<&2, Ob.Obj>}) -> {Maybe.is_some(&2, Wk.Seen<Ob.Obj>, Hm.Homes.get(Wk.Seen<Ob.Obj>, j, hs)) == True{} : Bool}:
  match gs:
    case Nil{}:
      K.none.some(Ob.Obj, {Maybe.is_some(&2, Wk.Seen<Ob.Obj>, Hm.Homes.get(Wk.Seen<Ob.Obj>, j, hs)) == True{} : Bool}, q, e)
    case Con{Pt.Part{+i, +p}, +rest}:
      (_, r1) = r
      (a, r2) = r1
      (_, r3) = r2
      (_, r4) = r3
      get.if(Hm.Home.cmp(j, i), j, i, p, q, G.Find(Ob.Obj, rest, j), hs, {==}, e, a, x => get(rest, g, hs, ss, f, ds, j, q, r4, x))

# Homes without a def
# -------------------

def out.none(o: Wk.Out<Ob.Obj>, -b: Bd.Book, e: {La.Got.obj(Bd.Book, Wk.Got{Some{o}, b}) == None{} : Maybe<&2, Ob.Obj>}) -> {False{} == True{} : Bool}:
  match o:
    case Wk.Out{+q, _, _}:
      K.none.some(Ob.Obj, {False{} == True{} : Bool}, q, Equal.sym(Maybe<&2, Ob.Obj>, Some{q}, None{}, e))

def free.of(d: Maybe<&2, Bk.Def>, +kn: Bd.Known, +s: Nt.Side, -b: Bd.Book, e: {La.Got.obj(Bd.Book, Wk.Got{Bui.Known.made(d, kn, s), b}) == None{} : Maybe<&2, Ob.Obj>}) -> {Bool.not(Maybe.is_some(&2, Bk.Def, d)) == True{} : Bool}:
  match d:
    case Some{+d0}:
      out.none(Bui.Known.out(kn, s, d0), b, e)
    case None{}:
      {==}

# a home that a fresh compile has no object for has no def in the engine
def free(j: Nt.Home, +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +same: Op.Same(Ob.Obj, Lk.Linked, ds, h), e: {La.Object(Op.Seed.fuel(Ob.Obj, n), ds, j) == None{} : Maybe<&2, Ob.Obj>}) -> {Be.Home.is_free(j, En.Engine.defs(Op.run(h, n))) == True{} : Bool}:
  match j:
    case Nt.Home.rt{}:
      {==}
    case Nt.Home.def{+s, +k}:
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, En.Engine.defs(Op.run(h, n))), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), La.the_defs(n, h, ds, same, k)) : {Bool.not(Maybe.is_some(&2, Bk.Def, _)) == True{} : Bool}
      free.of(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Op.Fresh(Op.Seed.fuel(Ob.Obj, n), ds), s, Op.Fresh.book(Op.Seed.fuel(Ob.Obj, n), ds), e)

def there.one(m: Maybe<&2, Ob.Obj>, +j: Nt.Home, +g: G.Reg(Ob.Obj), +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +ss: List<&2, Nt.Home>, +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +same: Op.Same(Ob.Obj, Lk.Linked, ds, h), r: La.Reached(g, g, hs, ss, Op.Seed.fuel(Ob.Obj, n), ds), e: {G.Get(Ob.Obj, g, j) == m : Maybe<&2, Ob.Obj>},
  u: La.Unless(Maybe.is_some(&2, Ob.Obj, m), {La.Object(Op.Seed.fuel(Ob.Obj, n), ds, j) == None{} : Maybe<&2, Ob.Obj>})) -> {Bool.or(Wk.Homes.has(Wk.Seen<Ob.Obj>, j, hs), Be.Home.is_free(j, En.Engine.defs(Op.run(h, n)))) == True{} : Bool}:
  match m:
    case Some{+q}:
      %Equal.sym(Bool, Wk.Homes.has(Wk.Seen<Ob.Obj>, j, hs), True{}, get(g, g, hs, ss, Op.Seed.fuel(Ob.Obj, n), ds, j, q, r, e)) : {Bool.or(_, Be.Home.is_free(j, En.Engine.defs(Op.run(h, n)))) == True{} : Bool}
      {==}
    case None{}:
      Bo.or.r(Wk.Homes.has(Wk.Seen<Ob.Obj>, j, hs), Be.Home.is_free(j, En.Engine.defs(Op.run(h, n))), free(j, n, h, ds, same, u))

def there(js: List<&2, Nt.Home>, +g: G.Reg(Ob.Obj), +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +ss: List<&2, Nt.Home>, +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +same: Op.Same(Ob.Obj, Lk.Linked, ds, h), +r: La.Reached(g, g, hs, ss, Op.Seed.fuel(Ob.Obj, n), ds), t: La.There(js, g, Op.Seed.fuel(Ob.Obj, n), ds)) ->
  {En.Homes.are_there(js, hs, En.Engine.defs(Op.run(h, n))) == True{} : Bool}:
  match js:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      (a, b) = t
      K.and.i(Bool.or(Wk.Homes.has(Wk.Seen<Ob.Obj>, j, hs), Be.Home.is_free(j, En.Engine.defs(Op.run(h, n)))), En.Homes.are_there(rest, hs, En.Engine.defs(Op.run(h, n))), there.one(G.Get(Ob.Obj, g, j), j, g, hs, ss, n, h, ds, same, r, {==}, a), there(rest, g, hs, ss, n, h, ds, same, r, b))

# FACT: a program whose objects the engine has, stays
def stay(gs: G.Reg(Ob.Obj), +g: G.Reg(Ob.Obj), +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +ss: List<&2, Nt.Home>, +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), +ds: List<&2, Bk.Def>, +same: Op.Same(Ob.Obj, Lk.Linked, ds, h), +l: Lk.Linked, +k: Nat, +os: List<&2, Nt.Home>, +all: La.Reached(g, g, hs, ss, Op.Seed.fuel(Ob.Obj, n), ds),
  r: La.Reached(gs, g, hs, ss, Op.Seed.fuel(Ob.Obj, n), ds), d: La.Had(gs, Op.run(h, n))) -> La.Stay(gs, Co.Last{l, hs, k, ss, os, Co.Picked.empty()}, Op.run(h, n)):
  match gs:
    case Nil{}:
      Unit{}
    case Con{Pt.Part{+i, +o}, +rest}:
      (_, r1) = r
      (a, r2) = r1
      (b, r3) = r2
      (t, r4) = r3
      (c, d2) = d
      ((a, (b, (c, there(Ob.Obj.homes(o, Nil{}), g, hs, ss, n, h, ds, same, all, t)))), stay(rest, g, hs, ss, n, h, ds, same, l, k, os, all, r4, d2))
