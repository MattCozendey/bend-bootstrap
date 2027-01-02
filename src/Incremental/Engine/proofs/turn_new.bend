# The engine: what a program from nothing keeps
# =============================================
#
# odd: each home of a program that names a hidden function of another one is in the list that
# Edits.odd makes. stay: the program that a walk finds stays (La.Stay): its homes have their
# objects in the engine, and miss no home that has a def.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/numbers.bend as Nb
import ../../../Compiler/Wasm/Link/proofs/num_order.bend as O
import ../../../Compiler/Wasm/Link/proofs/num_reg.bend as G
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as En
import ./ops.bend as Op
import ./turns.bend as Tn
import ./laws.bend as La
# the proof of a law that is used here
import ./tab_laws.bend as Ta
import ../../../Compiler/Wasm/Build/impl.bend as Bui
import ../../../Shared/proofs/split.bend as By

# Hidden functions
# ----------------

def One(+h: Nt.Home, +o: Ob.Obj, +os: List<&2, Nt.Home>) -> Data:
  {Bool.or(Lk.Home.keeps(h, o), En.Homes.are_in(os, h)) == True{} : Bool}

def odd.more(g: G.Reg(), +i: Nt.Home, +os: List<&2, Nt.Home>, q: Tn.Odd(g, os)) -> Tn.Odd(g, Con{i, os}):
  match g:
    case Nil{}:
      Unit{}
    case Con{Nb.Part{+h, +o}, +rest}:
      (a, b) = q
      ({\{True: _ => e2 => {==}; \{False: \{True: e2 => {==}; \{False: e2 => e2; \{}}}; \{}}} : @a2: Bool -> @b2: Bool -> @e2: {Bool.or(a2, En.Homes.are_in(os, h)) == True{} : Bool} -> {Bool.or(a2, Bool.or(b2, En.Homes.are_in(os, h))) == True{} : Bool}}(Lk.Home.keeps(h, o), En.Home.is_eq(i, h), a), odd.more(rest, i, os, b))

def odd.set.if(c: Cmp, +h: Nt.Home, +o: Ob.Obj, +i: Nt.Home, +p: Ob.Obj, +rest: G.Reg(), -s: G.Reg(), +os: List<&2, Nt.Home>, n: One(h, o, os), a: One(i, p, os), b: Tn.Odd(rest, os), ih: Tn.Odd(s, os)) ->
  Tn.Odd(Lk.Sorted.set.if(Nb.Part, c, Nb.Part{h, o}, Nb.Part{i, p}, rest, u => s), os):
  match c:
    case LT{}:
      (n, (a, b))
    case EQ{}:
      (n, b)
    case GT{}:
      (a, ih)

def odd.set(g: G.Reg(), +h: Nt.Home, +o: Ob.Obj, +os: List<&2, Nt.Home>, +n: One(h, o, os), q: Tn.Odd(g, os)) -> Tn.Odd(G.Reg.set(g, h, o), os):
  match g:
    case Nil{}:
      (n, Unit{})
    case Con{Nb.Part{+i, +p}, +rest}:
      (a, +b) = q
      odd.set.if(Lk.Home.cmp(h, i), h, o, i, p, rest, G.Reg.set(rest, h, o), os, n, a, b, odd.set(rest, h, o, os, n, b))

def odd.cut(g: G.Reg(), +h: Nt.Home, +os: List<&2, Nt.Home>, q: Tn.Odd(g, os)) -> Tn.Odd(G.Reg.cut(g, h), os):
  match g:
    case Nil{}:
      Unit{}
    case Con{Nb.Part{+i, +p}, +rest}:
      (+a, +b) = q
      By.cmp(Lk.Home.cmp(h, i), c => Tn.Odd(Lk.Sorted.cut.if(Nb.Part, c, Nb.Part{i, p}, rest, u => G.Reg.cut(rest, h)), os), (a, b), b, (a, odd.cut(rest, h, os, b)))

# FACT: after the edits es the list has the homes that it needs
def odd(es: List<&2, Lk.Edit>, +g: G.Reg(), +os: List<&2, Nt.Home>, +q: Tn.Odd(g, os)) -> Tn.Odd(G.Reg.edits(es, g), En.Edits.odd(es, os)):
  match es:
    case Nil{}:
      q
    case Con{Lk.Edit{+h, _, Some{+o}}, +rest}:
      +b = Lk.Home.keeps(h, o)
      +os2 = En.Home.odd.if(b, h, os)
      odd(rest, G.Reg.set(g, h, o), os2, odd.set(g, h, o, os2, By.bool(b, b3 => @e: {Lk.Home.keeps(h, o) == b3 : Bool} -> One(h, o, En.Home.odd.if(b3, h, os)), e => (%Equal.sym(Bool, Lk.Home.keeps(h, o), True{}, e) : {Bool.or(_, En.Homes.are_in(os, h)) == True{} : Bool}; {==}), e => (%Equal.sym(Bool, Lk.Home.keeps(h, o), False{}, e) : {Bool.or(_, En.Homes.are_in(Con{h, os}, h)) == True{} : Bool}; %Equal.sym(Cmp, Lk.Home.cmp(h, h), EQ{}, O.home.refl(h)) : {Bool.or(Cmp.is_eq(_), En.Homes.are_in(os, h)) == True{} : Bool}; {==}))({==}), By.bool(b, b2 => Tn.Odd(g, En.Home.odd.if(b2, h, os)), q, odd.more(g, h, os, q))))
    case Con{Lk.Edit{+h, _, None{}}, +rest}:
      odd(rest, G.Reg.cut(g, h), os, odd.cut(g, h, os, q))

# a home of the program is in the table
def get(gs: G.Reg(), +g: G.Reg(), +hs: Lk.Homes<Bui.Seen>, +ss: List<&2, Nt.Home>, +f: Nat, +ds: List<&2, Bk.Def>, +j: Nt.Home, +q: Ob.Obj, r: La.Reached(gs, g, hs, ss, f, ds), e: {G.Get(gs, j) == Some{q} : G.Obj()}) -> {Maybe.is_some(&2, Bui.Seen, Lk.Homes.get(Bui.Seen, j, hs)) == True{} : Bool}:
  match gs:
    case Nil{}:
      K.none.some(Ob.Obj, {Maybe.is_some(&2, Bui.Seen, Lk.Homes.get(Bui.Seen, j, hs)) == True{} : Bool}, q, e)
    case Con{Nb.Part{+i, +p}, +rest}:
      (_, r1) = r
      (a, r2) = r1
      (_, r3) = r2
      (_, r4) = r3
      By.cmp.of(Lk.Home.cmp(j, i), c => @e3: {G.Its(Lk.Sorted.find.if(Nb.Part, c, Nb.Part{i, p}, u => Lk.Sorted.find(~Nb.Part, ~G.cmp, rest, G.Key(j)))) == Some{q} : G.Obj()} -> {Maybe.is_some(&2, Bui.Seen, Lk.Homes.get(Bui.Seen, j, hs)) == True{} : Bool}, ec => e3 => K.none.some(Ob.Obj, {Maybe.is_some(&2, Bui.Seen, Lk.Homes.get(Bui.Seen, j, hs)) == True{} : Bool}, q, e3), ec => e3 => (%Equal.sym(Nt.Home, j, i, O.home.eq(j, i, ec)) : {Maybe.is_some(&2, Bui.Seen, Lk.Homes.get(Bui.Seen, _, hs)) == True{} : Bool}; By.maybe(Bui.Seen, Lk.Homes.get(Bui.Seen, i, hs), m2 => @e2: {Bui.Seen.obj(m2) == Some{p} : G.Obj()} -> {Maybe.is_some(&2, Bui.Seen, m2) == True{} : Bool}, e2 => K.none.some(Ob.Obj, {False{} == True{} : Bool}, p, e2), _ => e2 => {==})(a)), ec => e3 => get(rest, g, hs, ss, f, ds, j, q, r4, e3))(e)

def there(js: List<&2, Nt.Home>, +g: G.Reg(), +hs: Lk.Homes<Bui.Seen>, +ss: List<&2, Nt.Home>, +n: Op.Seed, +h: Op.Ops(), +ds: List<&2, Bk.Def>, +same: Op.Same(ds, h), +r: La.Reached(g, g, hs, ss, Op.Seed.fuel(n), ds), t: La.There(js, g, Op.Seed.fuel(n), ds)) ->
  {En.Homes.are_there(js, hs, En.Engine.defs(Op.run(h, n))) == True{} : Bool}:
  match js:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      (a, b) = t
      K.and.i(Bool.or(Bui.Homes.has(Bui.Seen, j, hs), En.Home.is_free(j, En.Engine.defs(Op.run(h, n)))), En.Homes.are_there(rest, hs, En.Engine.defs(Op.run(h, n))), {\{Some: +q => e5 => u2 => (%Equal.sym(Bool, Bui.Homes.has(Bui.Seen, j, hs), True{}, get(g, g, hs, ss, Op.Seed.fuel(n), ds, j, q, r, e5)) : {Bool.or(_, En.Home.is_free(j, En.Engine.defs(Op.run(h, n)))) == True{} : Bool}; {==}); \{None: e5 => u2 => By.bool(Bui.Homes.has(Bui.Seen, j, hs), a2 => {Bool.or(a2, En.Home.is_free(j, En.Engine.defs(Op.run(h, n)))) == True{} : Bool}, {==}, {\{Nt.Home.rt: e4 => {==}; \{Nt.Home.def: +s => +k => e4 => (%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, En.Engine.defs(Op.run(h, n))), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), La.the_defs(n, h, ds, same, k)) : {Bool.not(Maybe.is_some(&2, Bk.Def, _)) == True{} : Bool}; By.maybe(Bk.Def, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), d => @e2: {La.Got.obj(Bd.Book, Bui.Got{Bui.Known.made(d, Op.Fresh(Op.Seed.fuel(n), ds), s), Op.Fresh.book(Op.Seed.fuel(n), ds)}) == None{} : G.Obj()} -> {Bool.not(Maybe.is_some(&2, Bk.Def, d)) == True{} : Bool}, e2 => {==}, +d0 => e2 => {\{Bui.Out: +q2 => _ => _ => e3 => K.none.some(Ob.Obj, {False{} == True{} : Bool}, q2, Equal.sym(G.Obj(), Some{q2}, None{}, e3)); \{}} : @o2: Bui.Out -> @e3: {La.Got.obj(Bd.Book, Bui.Got{Some{o2}, Op.Fresh.book(Op.Seed.fuel(n), ds)}) == None{} : G.Obj()} -> {False{} == True{} : Bool}}(Bui.Known.out(Op.Fresh(Op.Seed.fuel(n), ds), s, d0), e2))(e4)); \{}}} : @j2: Nt.Home -> @e4: {La.Object(Op.Seed.fuel(n), ds, j2) == None{} : G.Obj()} -> {En.Home.is_free(j2, En.Engine.defs(Op.run(h, n))) == True{} : Bool}}(j, u2)); \{}}} : @m2: G.Obj() -> @e5: {G.Get(g, j) == m2 : G.Obj()} -> @u2: La.Unless(Maybe.is_some(&2, Ob.Obj, m2), {La.Object(Op.Seed.fuel(n), ds, j) == None{} : G.Obj()}) -> {Bool.or(Bui.Homes.has(Bui.Seen, j, hs), En.Home.is_free(j, En.Engine.defs(Op.run(h, n)))) == True{} : Bool}}(G.Get(g, j), {==}, a), there(rest, g, hs, ss, n, h, ds, same, r, b))

# FACT: a program whose objects the engine has, stays
def stay(gs: G.Reg(), +g: G.Reg(), +hs: Lk.Homes<Bui.Seen>, +ss: List<&2, Nt.Home>, +n: Op.Seed, +h: Op.Ops(), +ds: List<&2, Bk.Def>, +same: Op.Same(ds, h), +l: Lk.Linked, +k: Nat, +os: List<&2, Nt.Home>, +all: La.Reached(g, g, hs, ss, Op.Seed.fuel(n), ds),
  r: La.Reached(gs, g, hs, ss, Op.Seed.fuel(n), ds), d: La.Had(gs, Op.run(h, n))) -> La.Stay(gs, En.Last{l, hs, k, ss, os, En.Picked.empty()}, Op.run(h, n)):
  match gs:
    case Nil{}:
      Unit{}
    case Con{Nb.Part{_, +o}, +rest}:
      (_, r1) = r
      (a, r2) = r1
      (b, r3) = r2
      (t, r4) = r3
      (c, d2) = d
      ((a, (b, (c, there(Ob.Obj.homes(o, Nil{}), g, hs, ss, n, h, ds, same, all, t)))), stay(rest, g, hs, ss, n, h, ds, same, l, k, os, all, r4, d2))
