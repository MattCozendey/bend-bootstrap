# Link: a program that is made again
# ==================================
#
# When a step cannot start from the program before it, the linker makes the program from
# nothing, with the homes that it finds in the maps of the members. These are the homes
# of the program, each once (again.get, again.fair).

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Np
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../../../Shared/proofs/kit.bend as K
import ../impl.bend as Lk
import ../../../shared/homes.bend as Hm
import ../../../shared/label.bend as Lb
import ../numbers.bend as Nb
import ./num_order.bend as O
import ../../../shared/proofs/label_sorted.bend as S
import ./num_reg.bend as G
import ./num_edit.bend as E
import ./num_mem.bend as Me
import ./num_old.bend as Ol
import ./num_made.bend as Mk
import ../../../shared/proofs/label_cells.bend as La
import ./num_pages.bend as Pa

def Got() -> Data:
  Maybe<&2, Lk.Member>

def Homes() -> Data:
  List<&2, Nt.Home>

# Numbers do not change the objects
# ---------------------------------

def find.obj(has: Bool, zero: Bool, -v: Got(), -w: Got(), -l1: Got(), -l2: Got(), -h1: Got(), -h2: Got(), ev: {Lk.Member.obj(v) == Lk.Member.obj(w) : G.Obj()}, el: {Lk.Member.obj(l1) == Lk.Member.obj(l2) : G.Obj()}, eh: {Lk.Member.obj(h1) == Lk.Member.obj(h2) : G.Obj()}) ->
  {Lk.Member.obj(Nm.Find.if(Lk.Member, has, zero, v, u => l1, u => h1)) == Lk.Member.obj(Nm.Find.if(Lk.Member, has, zero, w, u => l2, u => h2)) : G.Obj()}:
  match has zero:
    case True{} _:
      ev
    case False{} True{}:
      el
    case False{} False{}:
      eh

# the ways of the new number (has, zero) and of the look-up (h2, z2)
def node.obj(has: Bool, zero: Bool, +j: U32, +l: O.Name(), +m: Got(), -lo: Nm.Trie<Lk.Member>, -hi: Nm.Trie<Lk.Member>, -lo2: Nm.Trie<Lk.Member>, -hi2: Nm.Trie<Lk.Member>, +u: Nat, +i: U32, +c: U32, +g: U32, +k: O.Name(),
  el: {Lk.Member.obj(Nm.Trie.find(Lk.Member, lo2, U32.shr(c), g, k)) == Lk.Member.obj(Nm.Trie.find(Lk.Member, lo, U32.shr(c), g, k)) : G.Obj()},
  eh: {Lk.Member.obj(Nm.Trie.find(Lk.Member, hi2, U32.shr(c), g, k)) == Lk.Member.obj(Nm.Trie.find(Lk.Member, hi, U32.shr(c), g, k)) : G.Obj()}) ->
  {Lk.Member.obj(Nm.Trie.find(Lk.Member, Nm.Put.if(Lk.Member, has, zero, x => Nm.Trie.node{j, l, Lk.Member.numbered(m, u, i), lo, hi}, x => Nm.Trie.node{j, l, m, lo2, hi}, x => Nm.Trie.node{j, l, m, lo, hi2}), c, g, k)) ==
    Lk.Member.obj(Nm.Trie.find(Lk.Member, Nm.Trie.node{j, l, m, lo, hi}, c, g, k)) : G.Obj()}:
  match has zero:
    case True{} _:
      find.obj(Nm.Node.has(j, l, g, k), Nm.Bit.is_zero(c), Lk.Member.numbered(m, u, i), m, Nm.Trie.find(Lk.Member, lo, U32.shr(c), g, k), Nm.Trie.find(Lk.Member, lo, U32.shr(c), g, k), Nm.Trie.find(Lk.Member, hi, U32.shr(c), g, k), Nm.Trie.find(Lk.Member, hi, U32.shr(c), g, k),
        Me.numbered.obj(m, u, i), {==}, {==})
    case False{} True{}:
      find.obj(Nm.Node.has(j, l, g, k), Nm.Bit.is_zero(c), m, m, Nm.Trie.find(Lk.Member, lo2, U32.shr(c), g, k), Nm.Trie.find(Lk.Member, lo, U32.shr(c), g, k), Nm.Trie.find(Lk.Member, hi, U32.shr(c), g, k), Nm.Trie.find(Lk.Member, hi, U32.shr(c), g, k),
        {==}, el, {==})
    case False{} False{}:
      find.obj(Nm.Node.has(j, l, g, k), Nm.Bit.is_zero(c), m, m, Nm.Trie.find(Lk.Member, lo, U32.shr(c), g, k), Nm.Trie.find(Lk.Member, lo, U32.shr(c), g, k), Nm.Trie.find(Lk.Member, hi2, U32.shr(c), g, k), Nm.Trie.find(Lk.Member, hi, U32.shr(c), g, k),
        {==}, {==}, eh)

def find.none(has: Bool, zero: Bool) -> {Lk.Member.obj(Nm.Find.if(Lk.Member, has, zero, None{}, u => None{}, u => None{})) == None{} : G.Obj()}:
  match has zero:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def trie.obj(t: Nm.Trie<Lk.Member>, +b: U32, +h: U32, +j: O.Name(), +u: Nat, +i: U32, +c: U32, +g: U32, +k: O.Name()) ->
  {Lk.Member.obj(Nm.Trie.find(Lk.Member, Lk.Trie.number(t, b, h, j, u, i), c, g, k)) == Lk.Member.obj(Nm.Trie.find(Lk.Member, t, c, g, k)) : G.Obj()}:
  match t:
    case Nm.Trie.empty{}:
      find.none(Nm.Node.has(h, j, g, k), Nm.Bit.is_zero(c))
    case Nm.Trie.node{+x, +l, +m, +lo, +hi}:
      node.obj(Nm.Node.has(x, l, h, j), Nm.Bit.is_zero(b), x, l, m, lo, hi, Lk.Trie.number(lo, U32.shr(b), h, j, u, i), Lk.Trie.number(hi, U32.shr(b), h, j, u, i), u, i, c, g, k,
        trie.obj(lo, U32.shr(b), h, j, u, i, U32.shr(c), g, k), trie.obj(hi, U32.shr(b), h, j, u, i, U32.shr(c), g, k))

def homes.obj(i: Nt.Home, h: Nt.Home, +a: U32, +u: Nat, +n: U32, ms: Me.Members()) -> {Me.Its(Lk.Homes.number(i, a, u, n, ms), h) == Me.Its(ms, h) : G.Obj()}:
  match i h ms:
    case Nt.Home.rt{} _ _:
      {==}
    case Nt.Home.def{Nt.Side.call{}, +j} Nt.Home.def{Nt.Side.call{}, +k} Hm.Homes{+cs, _, _}:
      Np.to.get(Lk.Member, m => {Lk.Member.obj(m) == Lk.Member.obj(Nm.Trie.get(Lk.Member, k, cs)) : G.Obj()}, k, Lk.Trie.number(cs, a, a, j, u, n),
        Np.to.get(Lk.Member, m => {Lk.Member.obj(Nm.Trie.find(Lk.Member, Lk.Trie.number(cs, a, a, j, u, n), Nm.Name.hash(k), Nm.Name.hash(k), k)) == Lk.Member.obj(m) : G.Obj()}, k, cs, trie.obj(cs, a, a, j, u, n, Nm.Name.hash(k), Nm.Name.hash(k), k)))
    case Nt.Home.def{Nt.Side.value{}, +j} Nt.Home.def{Nt.Side.value{}, +k} Hm.Homes{_, +vs, _}:
      Np.to.get(Lk.Member, m => {Lk.Member.obj(m) == Lk.Member.obj(Nm.Trie.get(Lk.Member, k, vs)) : G.Obj()}, k, Lk.Trie.number(vs, a, a, j, u, n),
        Np.to.get(Lk.Member, m => {Lk.Member.obj(Nm.Trie.find(Lk.Member, Lk.Trie.number(vs, a, a, j, u, n), Nm.Name.hash(k), Nm.Name.hash(k), k)) == Lk.Member.obj(m) : G.Obj()}, k, vs, trie.obj(vs, a, a, j, u, n, Nm.Name.hash(k), Nm.Name.hash(k), k)))
    case Nt.Home.def{Nt.Side.tree{}, +j} Nt.Home.def{Nt.Side.tree{}, +k} Hm.Homes{_, _, +ts}:
      Np.to.get(Lk.Member, m => {Lk.Member.obj(m) == Lk.Member.obj(Nm.Trie.get(Lk.Member, k, ts)) : G.Obj()}, k, Lk.Trie.number(ts, a, a, j, u, n),
        Np.to.get(Lk.Member, m => {Lk.Member.obj(Nm.Trie.find(Lk.Member, Lk.Trie.number(ts, a, a, j, u, n), Nm.Name.hash(k), Nm.Name.hash(k), k)) == Lk.Member.obj(m) : G.Obj()}, k, ts, trie.obj(ts, a, a, j, u, n, Nm.Name.hash(k), Nm.Name.hash(k), k)))
    case Nt.Home.def{Nt.Side.call{}, _} Nt.Home.def{Nt.Side.value{}, _} Hm.Homes{_, _, _}:
      {==}
    case Nt.Home.def{Nt.Side.call{}, _} Nt.Home.def{Nt.Side.tree{}, _} Hm.Homes{_, _, _}:
      {==}
    case Nt.Home.def{Nt.Side.call{}, _} Nt.Home.rt{} Hm.Homes{_, _, _}:
      {==}
    case Nt.Home.def{Nt.Side.value{}, _} Nt.Home.def{Nt.Side.call{}, _} Hm.Homes{_, _, _}:
      {==}
    case Nt.Home.def{Nt.Side.value{}, _} Nt.Home.def{Nt.Side.tree{}, _} Hm.Homes{_, _, _}:
      {==}
    case Nt.Home.def{Nt.Side.value{}, _} Nt.Home.rt{} Hm.Homes{_, _, _}:
      {==}
    case Nt.Home.def{Nt.Side.tree{}, _} Nt.Home.def{Nt.Side.call{}, _} Hm.Homes{_, _, _}:
      {==}
    case Nt.Home.def{Nt.Side.tree{}, _} Nt.Home.def{Nt.Side.value{}, _} Hm.Homes{_, _, _}:
      {==}
    case Nt.Home.def{Nt.Side.tree{}, _} Nt.Home.rt{} Hm.Homes{_, _, _}:
      {==}

def number.obj(p: Lk.Put, +h: Nt.Home, +ms: Me.Members()) -> {Me.Its(Lk.Members.number(p, ms), h) == Me.Its(ms, h) : G.Obj()}:
  match p:
    case Lk.Put{Lk.Func{_, +i, +u, +a, _, _, _, _}, +n}:
      homes.obj(i, h, a, u, n, ms)

# FACT: a home has the same object after any new numbers
def numbers.obj(ps: List<&2, Lk.Put>, +h: Nt.Home, +ms: Me.Members()) -> {Me.Its(Lk.Members.numbers(ps, ms), h) == Me.Its(ms, h) : G.Obj()}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      Equal.trans(G.Obj(), Me.Its(Lk.Members.numbers(rest, Lk.Members.number(p, ms)), h), Me.Its(Lk.Members.number(p, ms), h), Me.Its(ms, h), numbers.obj(rest, h, Lk.Members.number(p, ms)), number.obj(p, h, ms))

# a function that is gone gets the number 0
def zero.obj(fs: List<&2, Lk.Func>, +h: Nt.Home, +ms: Me.Members()) -> {Me.Its(Lk.Members.zero(fs, ms), h) == Me.Its(ms, h) : G.Obj()}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      Equal.trans(G.Obj(), Me.Its(Lk.Members.zero(rest, Lk.Members.number(Lk.Put{f, 0}, ms)), h), Me.Its(Lk.Members.number(Lk.Put{f, 0}, ms), h), Me.Its(ms, h), zero.obj(rest, h, Lk.Members.number(Lk.Put{f, 0}, ms)), number.obj(Lk.Put{f, 0}, h, ms))

# FACT: each home has the object that it has after the edits
def now.obj(+es: List<&2, Lk.Edit>, +g: G.Reg(), +ms: Me.Members(), +h: Nt.Home, +d: Ol.Def(h), +gi: G.Is(g), +f: E.Fair(es, g), o: {Me.Its(ms, h) == G.Get(g, h) : G.Obj()}) -> {Me.Its(Ol.Now(es, ms), h) == G.Get(G.Reg.edits(es, g), h) : G.Obj()}:
  +e = E.Edited(es, h)
  Equal.trans(G.Obj(), Me.Its(Ol.Now(es, ms), h), Me.Its(Lk.Edits.members(es, ms), h), G.Get(G.Reg.edits(es, g), h), zero.obj(Lk.Edits.cuts(es), h, Lk.Edits.members(es, ms)),
    (%Equal.sym(Got(), Ol.Get(Lk.Edits.members(es, ms), h), Ol.Then(e, Ol.Get(ms, h)), Ol.edited(es, g, ms, h, d, f)) : {Lk.Member.obj(_) == G.Get(G.Reg.edits(es, g), h) : G.Obj()};
     Equal.trans(G.Obj(), Lk.Member.obj(Ol.Then(e, Ol.Get(ms, h))), Ol.Next(e, Me.Its(ms, h)), G.Get(G.Reg.edits(es, g), h), Ol.then.obj(e, Ol.Get(ms, h)),
       (%Equal.sym(G.Obj(), Me.Its(ms, h), G.Get(g, h), o) : {Ol.Next(e, _) == G.Get(G.Reg.edits(es, g), h) : G.Obj()};
        Equal.trans(G.Obj(), Ol.Next(e, G.Get(g, h)), G.After(es, h, G.Get(g, h)), G.Get(G.Reg.edits(es, g), h), Ol.next.is(e, es, g, h, 0n, Ob.Body.filler(), E.says(es, g, h, 0n, Ob.Body.filler(), f)),
          Equal.sym(G.Obj(), G.Get(G.Reg.edits(es, g), h), G.After(es, h, G.Get(g, h)), G.edits.get(es, g, h, gi)))))))

# Lists of homes
# --------------

def Among(hs: Homes(), +h: Nt.Home) -> Bool:
  match hs:
    case Nil{}:
      False{}
    case Con{i, rest}:
      Bool.or(Cmp.is_eq(Lk.Home.cmp(h, i)), Among(rest, h))

def Def(+h: Nt.Home) -> Data:
  {E.Def.is(h) == True{} : Bool}

def Defs(hs: Homes()) -> Data:
  match hs:
    case Nil{}:
      Unit
    case Con{h, rest}:
      K.P2({E.Def.is(h) == True{} : Bool}, Defs(rest))

def Taken(+t: Hm.Homes<Unit>, +h: Nt.Home) -> Bool:
  Maybe.is_some(&2, Unit, Hm.Homes.get(Unit, h, t))

def take.same(+h: Nt.Home, +t: Hm.Homes<Unit>, d: Def(h)) -> {Taken(Hm.Homes.set(Unit, h, Some{Unit{}}, t), h) == True{} : Bool}:
  %Equal.sym(Maybe<&2, Unit>, Hm.Homes.get(Unit, h, Hm.Homes.set(Unit, h, Some{Unit{}}, t)), Some{Unit{}}, Me.get.set(Unit, h, Some{Unit{}}, t, d)) : {Maybe.is_some(&2, Unit, _) == True{} : Bool}
  {==}

def take.other(+h: Nt.Home, +i: Nt.Home, +t: Hm.Homes<Unit>, a: {Cmp.is_eq(Lk.Home.cmp(h, i)) == False{} : Bool}) -> {Taken(Hm.Homes.set(Unit, i, Some{Unit{}}, t), h) == Taken(t, h) : Bool}:
  Equal.cong(Maybe<&2, Unit>, Bool, m => Maybe.is_some(&2, Unit, m), Hm.Homes.get(Unit, h, Hm.Homes.set(Unit, i, Some{Unit{}}, t)), Hm.Homes.get(Unit, h, t), Me.get.other(Unit, i, h, Some{Unit{}}, t, a))

# a home that is taken is not one that is not
def apart(b: Bool, +h: Nt.Home, +i: Nt.Home, +t: Hm.Homes<Unit>, eb: {Cmp.is_eq(Lk.Home.cmp(h, i)) == b : Bool}, th: {Taken(t, h) == True{} : Bool}, ti: {Taken(t, i) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Equal.trans(Bool, True{}, Taken(t, h), False{}, Equal.sym(Bool, Taken(t, h), True{}, th), (%Equal.sym(Nt.Home, h, i, O.home.eq(h, i, E.is.eq(Lk.Home.cmp(h, i), eb))) : {Taken(t, _) == False{} : Bool}; ti))
    case False{}:
      {==}

# The edits of the homes, each once
# ---------------------------------

def Once(+hs: Homes(), +t: Hm.Homes<Unit>, +ms: Me.Members()) -> List<&2, Lk.Edit>:
  Lk.Homes.edits(Lk.Homes.once(hs, t), ms)

def Took(+i: Nt.Home, +t: Hm.Homes<Unit>) -> Hm.Homes<Unit>:
  Hm.Homes.set(Unit, i, Some{Unit{}}, t)

def Rest(+i: Nt.Home, +ms: Me.Members(), +rest: Homes(), +t: Hm.Homes<Unit>) -> List<&2, Lk.Edit>:
  Con{Lk.Edit{i, None{}, Me.Its(ms, i)}, Once(rest, Took(i, t), ms)}

# the first home is there already, or it is new
def once.first(b: Bool, +i: Nt.Home, +rest: Homes(), +t: Hm.Homes<Unit>, +ms: Me.Members()) -> {Lk.Homes.edits(Lk.Homes.once.if(b, i, t, u => Lk.Homes.once(rest, u)), ms) == Bool.pick(List<&2, Lk.Edit>, b, Once(rest, t, ms), Rest(i, ms, rest, t)) : List<&2, Lk.Edit>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def once.is(b: Bool, +i: Nt.Home, +rest: Homes(), +t: Hm.Homes<Unit>, +ms: Me.Members(), e: {Taken(t, i) == b : Bool}) -> {Once(Con{i, rest}, t, ms) == Bool.pick(List<&2, Lk.Edit>, b, Once(rest, t, ms), Rest(i, ms, rest, t)) : List<&2, Lk.Edit>}:
  %e : {Once(Con{i, rest}, t, ms) == Bool.pick(List<&2, Lk.Edit>, _, Once(rest, t, ms), Rest(i, ms, rest, t)) : List<&2, Lk.Edit>}
  once.first(Taken(t, i), i, rest, t, ms)

def none.if(b: Bool, +i: Nt.Home, +rest: Homes(), +t: Hm.Homes<Unit>, +ms: Me.Members(), +h: Nt.Home, +eb: {Taken(t, i) == b : Bool}, +th: {Taken(t, h) == True{} : Bool}, one: {E.Edited(Once(rest, t, ms), h) == None{} : E.Edit()}, two: {E.Edited(Once(rest, Took(i, t), ms), h) == None{} : E.Edit()}) ->
  {E.Edited(Bool.pick(List<&2, Lk.Edit>, b, Once(rest, t, ms), Rest(i, ms, rest, t)), h) == None{} : E.Edit()}:
  match b:
    case True{}:
      one
    case False{}:
      %Equal.sym(Bool, Cmp.is_eq(Lk.Home.cmp(h, i)), False{}, apart(Cmp.is_eq(Lk.Home.cmp(h, i)), h, i, t, {==}, th, eb)) : {E.Edited.if(_, Lk.Edit{i, None{}, Me.Its(ms, i)}, E.Edited(Once(rest, Took(i, t), ms), h)) == None{} : E.Edit()}
      two

def took.taken(b: Bool, +h: Nt.Home, +i: Nt.Home, +t: Hm.Homes<Unit>, +d: Def(h), +eb: {Cmp.is_eq(Lk.Home.cmp(h, i)) == b : Bool}, th: {Taken(t, h) == True{} : Bool}) -> {Taken(Took(i, t), h) == True{} : Bool}:
  match b:
    case True{}:
      %O.home.eq(h, i, E.is.eq(Lk.Home.cmp(h, i), eb)) : {Taken(Took(_, t), h) == True{} : Bool}
      take.same(h, t, d)
    case False{}:
      Equal.trans(Bool, Taken(Took(i, t), h), Taken(t, h), True{}, take.other(h, i, t, eb), th)

# a home that is taken has no edit
def once.none(hs: Homes(), +t: Hm.Homes<Unit>, +ms: Me.Members(), +h: Nt.Home, +d: Def(h), +th: {Taken(t, h) == True{} : Bool}) -> {E.Edited(Once(hs, t, ms), h) == None{} : E.Edit()}:
  match hs:
    case Nil{}:
      {==}
    case Con{+i, +rest}:
      %Equal.sym(List<&2, Lk.Edit>, Once(Con{i, rest}, t, ms), Bool.pick(List<&2, Lk.Edit>, Taken(t, i), Once(rest, t, ms), Rest(i, ms, rest, t)), once.is(Taken(t, i), i, rest, t, ms, {==})) : {E.Edited(_, h) == None{} : E.Edit()}
      none.if(Taken(t, i), i, rest, t, ms, h, {==}, th, once.none(rest, t, ms, h, d, th), once.none(rest, Took(i, t), ms, h, d, took.taken(Cmp.is_eq(Lk.Home.cmp(h, i)), h, i, t, d, {==}, th)))

def fair.if(b: Bool, +i: Nt.Home, +rest: Homes(), +t: Hm.Homes<Unit>, +ms: Me.Members(), +d: Def(i), one: E.Fair(Once(rest, t, ms), Nil{}), two: E.Fair(Once(rest, Took(i, t), ms), Nil{})) -> E.Fair(Bool.pick(List<&2, Lk.Edit>, b, Once(rest, t, ms), Rest(i, ms, rest, t)), Nil{}):
  match b:
    case True{}:
      one
    case False{}:
      (d, ({==}, (once.none(rest, Took(i, t), ms, i, d, take.same(i, t, d)), two)))

# FACT: they are edits of no program
def once.fair(hs: Homes(), +t: Hm.Homes<Unit>, +ms: Me.Members(), ds: Defs(hs)) -> E.Fair(Once(hs, t, ms), Nil{}):
  match hs:
    case Nil{}:
      Unit{}
    case Con{+i, +rest}:
      (+d, +dr) = ds
      %Equal.sym(List<&2, Lk.Edit>, Once(Con{i, rest}, t, ms), Bool.pick(List<&2, Lk.Edit>, Taken(t, i), Once(rest, t, ms), Rest(i, ms, rest, t)), once.is(Taken(t, i), i, rest, t, ms, {==})) : E.Fair(_, Nil{})
      fair.if(Taken(t, i), i, rest, t, ms, d, once.fair(rest, t, ms, dr), once.fair(rest, Took(i, t), ms, dr))

# What they make
# --------------

# h is among hs, or it has no object
def Cares(+hs: Homes(), +ms: Me.Members(), +h: Nt.Home) -> Bool:
  Bool.or(Among(hs, h), Bool.not(Maybe.is_some(&2, Ob.Obj, Me.Its(ms, h))))

def not.some(m: G.Obj(), h: {Bool.not(Maybe.is_some(&2, Ob.Obj, m)) == True{} : Bool}) -> {None{} == m : G.Obj()}:
  match m:
    case None{}:
      {==}
    case Some{+o}:
      K.ff({None{} == Some{o} : G.Obj()}, h)

# the first home, i, is h or not (c); it is there already or not (b)
def after.if(c: Bool, b: Bool, +i: Nt.Home, +rest: Homes(), +t: Hm.Homes<Unit>, +ms: Me.Members(), +h: Nt.Home, +d: Def(h), +ec: {Cmp.is_eq(Lk.Home.cmp(h, i)) == c : Bool}, +eb: {Taken(t, i) == b : Bool}, +th: {Taken(t, h) == False{} : Bool},
  one: {Cares(rest, ms, h) == True{} : Bool} -> {G.After(Once(rest, t, ms), h, None{}) == Me.Its(ms, h) : G.Obj()},
  two: {Taken(Took(i, t), h) == False{} : Bool} -> {Cares(rest, ms, h) == True{} : Bool} -> {G.After(Once(rest, Took(i, t), ms), h, None{}) == Me.Its(ms, h) : G.Obj()},
  care: {Bool.or(Bool.or(c, Among(rest, h)), Bool.not(Maybe.is_some(&2, Ob.Obj, Me.Its(ms, h)))) == True{} : Bool}) ->
  {G.After(Bool.pick(List<&2, Lk.Edit>, b, Once(rest, t, ms), Rest(i, ms, rest, t)), h, None{}) == Me.Its(ms, h) : G.Obj()}:
  match c b:
    case True{} True{}:
      K.ft({G.After(Once(rest, t, ms), h, None{}) == Me.Its(ms, h) : G.Obj()}, Equal.trans(Bool, True{}, Taken(t, h), False{}, Equal.sym(Bool, Taken(t, h), True{}, (%Equal.sym(Nt.Home, h, i, O.home.eq(h, i, E.is.eq(Lk.Home.cmp(h, i), ec))) : {Taken(t, _) == True{} : Bool}; eb)), th))
    case True{} False{}:
      +q = O.home.eq(h, i, E.is.eq(Lk.Home.cmp(h, i), ec))
      %Equal.sym(Cmp, Lk.Home.cmp(h, i), EQ{}, E.is.eq(Lk.Home.cmp(h, i), ec)) : {G.After(Once(rest, Took(i, t), ms), h, S.At(Ob.Obj, _, Me.Its(ms, i), None{})) == Me.Its(ms, h) : G.Obj()}
      %q : {G.After(Once(rest, Took(_, t), ms), h, Me.Its(ms, _)) == Me.Its(ms, h) : G.Obj()}
      E.after.quiet(Once(rest, Took(h, t), ms), h, Me.Its(ms, h), once.none(rest, Took(h, t), ms, h, d, take.same(h, t, d)))
    case False{} True{}:
      one(care)
    case False{} False{}:
      %Equal.sym(G.Obj(), S.At(Ob.Obj, Lk.Home.cmp(h, i), Me.Its(ms, i), None{}), None{}, E.at.no(Ob.Obj, Lk.Home.cmp(h, i), Me.Its(ms, i), None{}, ec)) : {G.After(Once(rest, Took(i, t), ms), h, _) == Me.Its(ms, h) : G.Obj()}
      two(Equal.trans(Bool, Taken(Took(i, t), h), Taken(t, h), False{}, take.other(h, i, t, ec), th), care)

# each home has the object of its member after them
def once.after(hs: Homes(), +t: Hm.Homes<Unit>, +ms: Me.Members(), +h: Nt.Home, +d: Def(h), +th: {Taken(t, h) == False{} : Bool}, +care: {Cares(hs, ms, h) == True{} : Bool}) -> {G.After(Once(hs, t, ms), h, None{}) == Me.Its(ms, h) : G.Obj()}:
  match hs:
    case Nil{}:
      not.some(Me.Its(ms, h), care)
    case Con{+i, +rest}:
      %Equal.sym(List<&2, Lk.Edit>, Once(Con{i, rest}, t, ms), Bool.pick(List<&2, Lk.Edit>, Taken(t, i), Once(rest, t, ms), Rest(i, ms, rest, t)), once.is(Taken(t, i), i, rest, t, ms, {==})) : {G.After(_, h, None{}) == Me.Its(ms, h) : G.Obj()}
      after.if(Cmp.is_eq(Lk.Home.cmp(h, i)), Taken(t, i), i, rest, t, ms, h, d, {==}, {==}, th,
        c => once.after(rest, t, ms, h, d, th, c), th2 => c => once.after(rest, Took(i, t), ms, h, d, th2, c), care)

# All homes of a program
# ----------------------

def or.l(a: Bool, -b: Bool, h: {a == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      K.ft({b == True{} : Bool}, Equal.sym(Bool, False{}, True{}, h))

def or.r(a: Bool, -b: Bool, h: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def All(+s: Nt.Side, +t: Nm.Trie<Lk.Member>, +ms: Me.Members(), +r: Homes()) -> Homes():
  Lk.Trie.homes(s, t, ms, r)

def in.keep(t: Nm.Trie<Lk.Member>, +s: Nt.Side, +ms: Me.Members(), +r: Homes(), +h: Nt.Home, +e: {Among(r, h) == True{} : Bool}) -> {Among(All(s, t, ms, r), h) == True{} : Bool}:
  match t:
    case Nm.Trie.empty{}:
      e
    case Nm.Trie.node{_, +k, _, +lo, +hi}:
      or.r(Cmp.is_eq(Lk.Home.cmp(h, Nt.Home.def{s, k})), Among(All(s, lo, ms, All(s, hi, ms, r)), h), in.keep(lo, s, ms, All(s, hi, ms, r), h, in.keep(hi, s, ms, r, h, e)))

def in.node(has: Bool, zero: Bool, +s: Nt.Side, +ms: Me.Members(), +r: Homes(), +j: U32, +l: O.Name(), +g: U32, +k: O.Name(), +lo: Nm.Trie<Lk.Member>, +hi: Nm.Trie<Lk.Member>, -v: Got(), -a: Got(), -b: Got(), eh: {Nm.Node.has(j, l, g, k) == has : Bool},
  il: {Maybe.is_some(&2, Ob.Obj, Lk.Member.obj(a)) == True{} : Bool} -> {Among(All(s, lo, ms, All(s, hi, ms, r)), Nt.Home.def{s, k}) == True{} : Bool},
  ih: {Maybe.is_some(&2, Ob.Obj, Lk.Member.obj(b)) == True{} : Bool} -> {Among(All(s, hi, ms, r), Nt.Home.def{s, k}) == True{} : Bool},
  e: {Maybe.is_some(&2, Ob.Obj, Lk.Member.obj(Nm.Find.if(Lk.Member, has, zero, v, u => a, u => b))) == True{} : Bool}) ->
  {Bool.or(Cmp.is_eq(Lk.Home.cmp(Nt.Home.def{s, k}, Nt.Home.def{s, l})), Among(All(s, lo, ms, All(s, hi, ms, r)), Nt.Home.def{s, k})) == True{} : Bool}:
  match has zero:
    case True{} _:
      or.l(Cmp.is_eq(Lk.Home.cmp(Nt.Home.def{s, k}, Nt.Home.def{s, l})), Among(All(s, lo, ms, All(s, hi, ms, r)), Nt.Home.def{s, k}),
        (%Equal.sym(O.Name(), l, k, Np.name.eq(l, k, Np.same.t(U32.is_eq(j, g), l, k, eh))) : {Cmp.is_eq(Lk.Home.cmp(Nt.Home.def{s, k}, Nt.Home.def{s, _})) == True{} : Bool};
         %Equal.sym(Cmp, Lk.Home.cmp(Nt.Home.def{s, k}, Nt.Home.def{s, k}), EQ{}, O.home.refl(Nt.Home.def{s, k})) : {Cmp.is_eq(_) == True{} : Bool}; {==}))
    case False{} True{}:
      or.r(Cmp.is_eq(Lk.Home.cmp(Nt.Home.def{s, k}, Nt.Home.def{s, l})), Among(All(s, lo, ms, All(s, hi, ms, r)), Nt.Home.def{s, k}), il(e))
    case False{} False{}:
      or.r(Cmp.is_eq(Lk.Home.cmp(Nt.Home.def{s, k}, Nt.Home.def{s, l})), Among(All(s, lo, ms, All(s, hi, ms, r)), Nt.Home.def{s, k}), in.keep(lo, s, ms, All(s, hi, ms, r), Nt.Home.def{s, k}, ih(e)))

# a home that one finds is in the list of all
def in.trie(t: Nm.Trie<Lk.Member>, +s: Nt.Side, +ms: Me.Members(), +r: Homes(), +c: U32, +g: U32, +k: O.Name(), e: {Maybe.is_some(&2, Ob.Obj, Lk.Member.obj(Nm.Trie.find(Lk.Member, t, c, g, k))) == True{} : Bool}) -> {Among(All(s, t, ms, r), Nt.Home.def{s, k}) == True{} : Bool}:
  match t:
    case Nm.Trie.empty{}:
      K.ft({Among(r, Nt.Home.def{s, k}) == True{} : Bool}, Equal.sym(Bool, False{}, True{}, e))
    case Nm.Trie.node{+j, +l, +v, +lo, +hi}:
      in.node(Nm.Node.has(j, l, g, k), Nm.Bit.is_zero(c), s, ms, r, j, l, g, k, lo, hi, v, Nm.Trie.find(Lk.Member, lo, U32.shr(c), g, k), Nm.Trie.find(Lk.Member, hi, U32.shr(c), g, k), {==},
        q => in.trie(lo, s, ms, All(s, hi, ms, r), U32.shr(c), g, k, q), q => in.trie(hi, s, ms, r, U32.shr(c), g, k, q), e)

def in.all(ms: Me.Members(), h: Nt.Home, e: {Maybe.is_some(&2, Ob.Obj, Me.Its(ms, h)) == True{} : Bool}) -> {Among(Lk.Homes.all(ms), h) == True{} : Bool}:
  match ms h:
    case Hm.Homes{+cs, +vs, +ts} Nt.Home.def{Nt.Side.call{}, +k}:
      +m = {Hm.Homes{cs, vs, ts} : Me.Members()}
      in.trie(cs, Nt.Side.call{}, m, All(Nt.Side.value{}, vs, m, All(Nt.Side.tree{}, ts, m, Nil{})), Nm.Name.hash(k), Nm.Name.hash(k), k, Np.to.find(Lk.Member, m => {Maybe.is_some(&2, Ob.Obj, Lk.Member.obj(m)) == True{} : Bool}, k, cs, e))
    case Hm.Homes{+cs, +vs, +ts} Nt.Home.def{Nt.Side.value{}, +k}:
      +m = {Hm.Homes{cs, vs, ts} : Me.Members()}
      in.keep(cs, Nt.Side.call{}, m, All(Nt.Side.value{}, vs, m, All(Nt.Side.tree{}, ts, m, Nil{})), Nt.Home.def{Nt.Side.value{}, k}, in.trie(vs, Nt.Side.value{}, m, All(Nt.Side.tree{}, ts, m, Nil{}), Nm.Name.hash(k), Nm.Name.hash(k), k, Np.to.find(Lk.Member, m => {Maybe.is_some(&2, Ob.Obj, Lk.Member.obj(m)) == True{} : Bool}, k, vs, e)))
    case Hm.Homes{+cs, +vs, +ts} Nt.Home.def{Nt.Side.tree{}, +k}:
      +m = {Hm.Homes{cs, vs, ts} : Me.Members()}
      in.keep(cs, Nt.Side.call{}, m, All(Nt.Side.value{}, vs, m, All(Nt.Side.tree{}, ts, m, Nil{})), Nt.Home.def{Nt.Side.tree{}, k},
        in.keep(vs, Nt.Side.value{}, m, All(Nt.Side.tree{}, ts, m, Nil{}), Nt.Home.def{Nt.Side.tree{}, k}, in.trie(ts, Nt.Side.tree{}, m, Nil{}, Nm.Name.hash(k), Nm.Name.hash(k), k, Np.to.find(Lk.Member, m => {Maybe.is_some(&2, Ob.Obj, Lk.Member.obj(m)) == True{} : Bool}, k, ts, e))))
    case Hm.Homes{+cs, +vs, +ts} Nt.Home.rt{}:
      K.ft({Among(Lk.Homes.all(Hm.Homes{cs, vs, ts}), Nt.Home.rt{}) == True{} : Bool}, Equal.sym(Bool, False{}, True{}, e))

def cares.if(b: Bool, +ms: Me.Members(), +h: Nt.Home, eb: {Maybe.is_some(&2, Ob.Obj, Me.Its(ms, h)) == b : Bool}) -> {Bool.or(Among(Lk.Homes.all(ms), h), Bool.not(b)) == True{} : Bool}:
  match b:
    case True{}:
      or.l(Among(Lk.Homes.all(ms), h), False{}, in.all(ms, h, eb))
    case False{}:
      or.r(Among(Lk.Homes.all(ms), h), True{}, {==})

def defs.trie(t: Nm.Trie<Lk.Member>, +s: Nt.Side, +ms: Me.Members(), +r: Homes(), dr: Defs(r)) -> Defs(All(s, t, ms, r)):
  match t:
    case Nm.Trie.empty{}:
      dr
    case Nm.Trie.node{_, +k, _, +lo, +hi}:
      ({==}, defs.trie(lo, s, ms, All(s, hi, ms, r), defs.trie(hi, s, ms, r, dr)))

def defs.all(ms: Me.Members()) -> Defs(Lk.Homes.all(ms)):
  match ms:
    case Hm.Homes{+cs, +vs, +ts}:
      +m = {Hm.Homes{cs, vs, ts} : Me.Members()}
      defs.trie(cs, Nt.Side.call{}, m, All(Nt.Side.value{}, vs, m, All(Nt.Side.tree{}, ts, m, Nil{})), defs.trie(vs, Nt.Side.value{}, m, All(Nt.Side.tree{}, ts, m, Nil{}), defs.trie(ts, Nt.Side.tree{}, m, Nil{}, Unit{})))

# The program made again
# ----------------------

def Again(+ms: Me.Members()) -> List<&2, Lk.Edit>:
  Once(Lk.Homes.all(ms), Hm.Homes.none(Unit), ms)

def again.is(+m: Lk.Linked) -> {Again(Lk.Linked.members(m)) == Mk.Again(m) : List<&2, Lk.Edit>}:
  {==}

def none.taken(h: Nt.Home) -> {Taken(Hm.Homes.none(Unit), h) == False{} : Bool}:
  match h:
    case Nt.Home.def{Nt.Side.call{}, _}:
      {==}
    case Nt.Home.def{Nt.Side.value{}, _}:
      {==}
    case Nt.Home.def{Nt.Side.tree{}, _}:
      {==}
    case Nt.Home.rt{}:
      {==}

# FACT: its edits are edits of no program
def again.fair(+ms: Me.Members()) -> E.Fair(Again(ms), Nil{}):
  once.fair(Lk.Homes.all(ms), Hm.Homes.none(Unit), ms, defs.all(ms))

# FACT: each home gets the object of its member
def again.get(+ms: Me.Members(), +h: Nt.Home, +d: Def(h)) -> {G.Get(G.Reg.edits(Again(ms), Nil{}), h) == Me.Its(ms, h) : G.Obj()}:
  Equal.trans(G.Obj(), G.Get(G.Reg.edits(Again(ms), Nil{}), h), G.After(Again(ms), h, None{}), Me.Its(ms, h), G.edits.get(Again(ms), Nil{}, h, Unit{}),
    once.after(Lk.Homes.all(ms), Hm.Homes.none(Unit), ms, h, d, none.taken(h), cares.if(Maybe.is_some(&2, Ob.Obj, Me.Its(ms, h)), ms, h, {==})))

# Programs with the same homes
# ----------------------------

def Has(+g: G.Reg(), +h: Nt.Home, +o: Ob.Obj) -> Data:
  S.Has(~Nb.Part, ~G.cmp, g, Nb.Part{h, o})

def has.if(c: Cmp, +h: Nt.Home, +i: Nt.Home, +q: Ob.Obj, +o: Ob.Obj, +rest: G.Reg(), ec: {Lk.Home.cmp(h, i) == c : Cmp}, e: {G.Its(Lb.Sorted.find.if(Nb.Part, c, Nb.Part{i, q}, u => Lb.Sorted.find(~Nb.Part, ~G.cmp, rest, G.Key(h)))) == Some{o} : G.Obj()}, ih: {G.Get(rest, h) == Some{o} : G.Obj()} -> Has(rest, h, o)) ->
  {Lb.Sorted.find.if(Nb.Part, c, Nb.Part{i, q}, u => Lb.Sorted.find(~Nb.Part, ~G.cmp, rest, Nb.Part{h, o})) == Some{Nb.Part{h, o}} : Maybe<&2, Nb.Part>}:
  match c:
    case LT{}:
      K.none.some(Ob.Obj, {None{} == Some{Nb.Part{h, o}} : Maybe<&2, Nb.Part>}, o, e)
    case EQ{}:
      %O.home.eq(h, i, ec) : {Some{Nb.Part{_, q}} == Some{Nb.Part{h, o}} : Maybe<&2, Nb.Part>}
      %K.some.inj(Ob.Obj, q, o, e) : {Some{Nb.Part{h, q}} == Some{Nb.Part{h, _}} : Maybe<&2, Nb.Part>}
      {==}
    case GT{}:
      ih(e)

def get.has(g: G.Reg(), +h: Nt.Home, +o: Ob.Obj, e: {G.Get(g, h) == Some{o} : G.Obj()}) -> Has(g, h, o):
  match g:
    case Nil{}:
      K.none.some(Ob.Obj, Has(Nil{}, h, o), o, e)
    case Con{Nb.Part{+i, +q}, +rest}:
      has.if(Lk.Home.cmp(h, i), h, i, q, o, rest, {==}, e, a => get.has(rest, h, o, a))

def find.key(g: G.Reg(), +h: Nt.Home, +o: Ob.Obj) -> {Lb.Sorted.find(~Nb.Part, ~G.cmp, g, Nb.Part{h, o}) == Lb.Sorted.find(~Nb.Part, ~G.cmp, g, G.Key(h)) : Maybe<&2, Nb.Part>}:
  match g:
    case Nil{}:
      {==}
    case Con{Nb.Part{+i, +q}, +rest}:
      %Equal.sym(Maybe<&2, Nb.Part>, Lb.Sorted.find(~Nb.Part, ~G.cmp, rest, Nb.Part{h, o}), Lb.Sorted.find(~Nb.Part, ~G.cmp, rest, G.Key(h)), find.key(rest, h, o)) :
        {Lb.Sorted.find.if(Nb.Part, Lk.Home.cmp(h, i), Nb.Part{i, q}, u => _) == Lb.Sorted.find.if(Nb.Part, Lk.Home.cmp(h, i), Nb.Part{i, q}, u => Lb.Sorted.find(~Nb.Part, ~G.cmp, rest, G.Key(h))) : Maybe<&2, Nb.Part>}
      {==}

def has.get(+g: G.Reg(), +h: Nt.Home, +o: Ob.Obj, e: Has(g, h, o)) -> {G.Get(g, h) == Some{o} : G.Obj()}:
  %find.key(g, h, o) : {G.Its(_) == Some{o} : G.Obj()}
  Equal.cong(Maybe<&2, Nb.Part>, G.Obj(), m => G.Its(m), Lb.Sorted.find(~Nb.Part, ~G.cmp, g, Nb.Part{h, o}), Some{Nb.Part{h, o}}, e)

# each home of g is a side of a def
def Homed(+g: G.Reg()) -> Data:
  S.All(Nb.Part, g, p => {E.Def.is(G.home(p)) == True{} : Bool})

def put.homed(p: G.Obj(), +g: G.Reg(), +h: Nt.Home, +d: Def(h), hg: Homed(g)) -> Homed(G.Reg.put(g, h, p)):
  match p:
    case Some{+q}:
      La.set.all(~Nb.Part, ~G.cmp, g, Nb.Part{h, q}, y => {E.Def.is(G.home(y)) == True{} : Bool}, d, hg)
    case None{}:
      La.cut.all(~Nb.Part, ~G.cmp, g, G.Key(h), y => {E.Def.is(G.home(y)) == True{} : Bool}, hg)

# FACT: fair edits keep this
def edits.homed(es: List<&2, Lk.Edit>, +g: G.Reg(), -f: G.Reg(), fr: E.Fair(es, f), hg: Homed(g)) -> Homed(G.Reg.edits(es, g)):
  match es:
    case Nil{}:
      hg
    case Con{Lk.Edit{+h, +o, +p}, +rest}:
      (d, f1) = fr
      (_, f2) = f1
      (_, f3) = f2
      edits.homed(rest, G.Reg.put(g, h, p), f, f3, put.homed(p, g, h, d, hg))

def same.in(~X: Data, ~a: X -> G.Reg(), ~b: X -> G.Reg(), ~same: @+x: X -> @+h: Nt.Home -> @+d: {E.Def.is(h) == True{} : Bool} -> {G.Get(a(x), h) == G.Get(b(x), h) : G.Obj()}, +x: X, ps: G.Reg(), ds: Homed(ps), hs: S.All(Nb.Part, ps, p => S.Has(~Nb.Part, ~G.cmp, a(x), p))) ->
  S.All(Nb.Part, ps, p => S.Has(~Nb.Part, ~G.cmp, b(x), p)):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Nb.Part{+h, +o}, +rest}:
      (d, dr) = ds
      (e, er) = hs
      (get.has(b(x), h, o, Equal.trans(G.Obj(), G.Get(b(x), h), G.Get(a(x), h), Some{o}, Equal.sym(G.Obj(), G.Get(a(x), h), G.Get(b(x), h), same(x, h, d)), has.get(a(x), h, o, e))), same.in(~X, ~a, ~b, ~same, x, rest, dr, er))

# FACT: two programs in which each home has the same object have the same homes. x: what the
# programs a and b, and the fact, rest on
def homes.same(~X: Data, ~a: X -> G.Reg(), ~b: X -> G.Reg(), ~same: @+x: X -> @+h: Nt.Home -> @+d: {E.Def.is(h) == True{} : Bool} -> {G.Get(a(x), h) == G.Get(b(x), h) : G.Obj()},
  ~back: @+x: X -> @+h: Nt.Home -> @+d: {E.Def.is(h) == True{} : Bool} -> {G.Get(b(x), h) == G.Get(a(x), h) : G.Obj()}, +x: X, +ia: G.Is(a(x)), +ib: G.Is(b(x)), da: Homed(a(x)), db: Homed(b(x))) -> {a(x) == b(x) : G.Reg()}:
  S.ext(~Nb.Part, ~G.cmp, ~G.flip, ~G.trans, a(x), b(x), ia, ib,
    same.in(~X, ~a, ~b, ~same, x, a(x), da, S.self.all(~Nb.Part, ~G.cmp, ~G.flip, ~G.trans, ~Pa.reg.refl, a(x), ia)),
    same.in(~X, ~b, ~a, ~back, x, b(x), db, S.self.all(~Nb.Part, ~G.cmp, ~G.flip, ~G.trans, ~Pa.reg.refl, b(x), ib)))
