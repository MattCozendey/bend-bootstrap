# Link: the numbers of a module, as the proofs see them
# =====================================================
#
# The numbers are those of the program that the linker makes of some homes (Nums). The
# proofs about functions know only what this file says of them: each name has its number
# in the rows of an object (fn, kind), and what the laws of ../numbers.bend say of labels.

import Base
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Np
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../../../Shared/proofs/kit.bend as K
import ../../shared/proofs/fixed.bend as Fx
import ../../../../Shared/proofs/numop.bend as Q
import ../impl.bend as Lk
import ../../../shared/homes.bend as Hm
import ../../../shared/label.bend as Lb
import ../numbers.bend as Nb
import ./table.bend as Tb
# the fills of the laws on labels, for label, used and apart
import ./label_laws.bend as Ll
import ../../../../Shared/tree.bend as Tr
import ../../../shared/parts.bend as Pt

# Numbers
# -------

# the object rt of the runtime, the homes ps with theirs, and the program l that the linker
# makes of them (Made). l has a name here, since Bend would go through the linker if not
type Nums is Data:
  Nums{rt: Ob.Obj, ps: List<&2, Nb.Part>, l: Lk.Linked}

# those of no home
def Nums.none() -> Nums:
  Nums{Ob.Obj.empty(), Nil{}, Lk.Linked.empty()}

# the number of the label k
def Lab(n: Nums, +k: Tb.Key()) -> U32:
  match n:
    case Nums{_, _, l}:
      Nb.Num.label(l, k)

# the number of the function u of the set s of the def k
def Fun(n: Nums, s: Nt.Side, +k: Tb.Key(), u: Nat) -> U32:
  match n:
    case Nums{_, _, l}:
      Nb.Num.fn(l, Nt.Home.def{s, k}, u)

# all homes
def Homes(+rt: Ob.Obj, +ps: List<&2, Nb.Part>) -> List<&2, Nb.Part>:
  Con{Pt.Part{Nt.Home.rt{}, rt}, ps}

# Rows
# ----

# the numbers n at the places of the tables t
def Rows(n: Nums, t: Ob.Tables) -> Ob.Rows:
  match n:
    case Nums{_, _, Lk.Linked{_, ms, ls, _, _}}:
      Lk.Tables.rows(t, ms, ls)

# the row of a table has at the place of k the number of k
def row.kind(t: Tb.Tab(), p: Ob.Place, -f: Ob.Place -> Ob.Place, +k: Tb.Key(), +ls: Lb.Labels, o: Tb.Own(t, f), e: {Tb.at(t, p) == Some{k} : Maybe<&2, Tb.Key()>}) ->
  {Ob.Place.at(U32, p, Lk.Table.kinds(t, ls), 0) == Lb.Label.number(Nm.Name.hash(k), k, ls) : U32}:
  match t p:
    case Nm.Trie.empty{} +q:
      K.none.some(Tb.Key(), {Ob.Place.at(U32, q, Tr.Tree.none{}, 0) == Lb.Label.number(Nm.Name.hash(k), k, ls) : U32}, k, e)
    case Nm.Trie.node{+h, +j, _, _, _} Ob.Place.here{}:
      (_, r) = o
      (eh, _) = r
      %Equal.sym(U32, h, Nm.Name.hash(j), eh) : {Lb.Label.number(_, j, ls) == Lb.Label.number(Nm.Name.hash(k), k, ls) : U32}
      Equal.cong(Tb.Key(), U32, x => Lb.Label.number(Nm.Name.hash(x), x, ls), j, k, K.some.inj(Tb.Key(), j, k, e))
    case Nm.Trie.node{_, _, _, lo, _} Ob.Place.lo{q}:
      (_, r) = o
      (_, s) = r
      (ol, _) = s
      row.kind(lo, q, x => f(Ob.Place.lo{x}), k, ls, ol, e)
    case Nm.Trie.node{_, _, _, _, hi} Ob.Place.hi{q}:
      (_, r) = o
      (_, s) = r
      (_, oh) = s
      row.kind(hi, q, x => f(Ob.Place.hi{x}), k, ls, oh, e)

# or those of the functions of k
def row.fns(t: Tb.Tab(), p: Ob.Place, -f: Ob.Place -> Ob.Place, +k: Tb.Key(), +ms: Nm.Trie<Lk.Member>, o: Tb.Own(t, f), e: {Tb.at(t, p) == Some{k} : Maybe<&2, Tb.Key()>}) ->
  {Ob.Place.at(Tr.Tree<U32>, p, Lk.Table.fns(t, ms), Tr.Tree.none{}) == Lk.Member.fns(Nm.Trie.get(Lk.Member, k, ms)) : Tr.Tree<U32>}:
  match t p:
    case Nm.Trie.empty{} +q:
      K.none.some(Tb.Key(), {Ob.Place.at(Tr.Tree<U32>, q, Tr.Tree.none{}, Tr.Tree.none{}) == Lk.Member.fns(Nm.Trie.get(Lk.Member, k, ms)) : Tr.Tree<U32>}, k, e)
    case Nm.Trie.node{+h, +j, _, _, _} Ob.Place.here{}:
      (_, r) = o
      (eh, _) = r
      %Equal.sym(U32, h, Nm.Name.hash(j), eh) : {Lk.Member.fns(Nm.Trie.find(Lk.Member, ms, _, _, j)) == Lk.Member.fns(Nm.Trie.get(Lk.Member, k, ms)) : Tr.Tree<U32>}
      Np.to.find(Lk.Member, m => {Lk.Member.fns(m) == Lk.Member.fns(Nm.Trie.get(Lk.Member, k, ms)) : Tr.Tree<U32>}, j, ms, Equal.cong(Tb.Key(), Tr.Tree<U32>, x => Lk.Member.fns(Nm.Trie.get(Lk.Member, x, ms)), j, k, K.some.inj(Tb.Key(), j, k, e)))
    case Nm.Trie.node{_, _, _, lo, _} Ob.Place.lo{q}:
      (_, r) = o
      (_, s) = r
      (ol, _) = s
      row.fns(lo, q, x => f(Ob.Place.lo{x}), k, ms, ol, e)
    case Nm.Trie.node{_, _, _, _, hi} Ob.Place.hi{q}:
      (_, r) = o
      (_, s) = r
      (_, oh) = s
      row.fns(hi, q, x => f(Ob.Place.hi{x}), k, ms, oh, e)

# Tables of objects
# -----------------

def Tables.labels(t: Ob.Tables) -> Tb.Tab():
  match t:
    case Ob.Tables{ls, _, _, _}:
      ls

def Tables.side(s: Nt.Side, t: Ob.Tables) -> Tb.Tab():
  match s t:
    case Nt.Side.call{} Ob.Tables{_, cs, _, _}:
      cs
    case Nt.Side.value{} Ob.Tables{_, _, vs, _}:
      vs
    case Nt.Side.tree{} Ob.Tables{_, _, _, ts}:
      ts

# the label k has its number at its place
def kind(+p: Ob.Place, +k: Tb.Key(), n: Nums, t: Ob.Tables, o: Tb.Fine(Tables.labels(t)), e: {Tb.at(Tables.labels(t), p) == Some{k} : Maybe<&2, Tb.Key()>}) -> {Ob.Rows.kind(p, Rows(n, t)) == Lab(n, k) : U32}:
  match n t:
    case Nums{_, _, Lk.Linked{_, Hm.Homes{_, _, _}, +ls, _, _}} Ob.Tables{+tl, _, _, _}:
      row.kind(tl, p, q => q, k, ls, o, e)

# the functions of the set s of the def k have theirs
def fn(s: Nt.Side, +p: Ob.Place, +u: Nat, +k: Tb.Key(), n: Nums, t: Ob.Tables, o: Tb.Fine(Tables.side(s, t)), e: {Tb.at(Tables.side(s, t), p) == Some{k} : Maybe<&2, Tb.Key()>}) -> {Ob.Rows.fn(s, p, u, Rows(n, t)) == Fun(n, s, k, u) : U32}:
  match s n t:
    case Nt.Side.call{} Nums{_, _, Lk.Linked{_, Hm.Homes{+cs, _, _}, _, _, _}} Ob.Tables{_, +tc, _, _}:
      Equal.cong(Tr.Tree<U32>, U32, x => Ob.Fns.at(x, u), Ob.Place.at(Tr.Tree<U32>, p, Lk.Table.fns(tc, cs), Tr.Tree.none{}), Lk.Member.fns(Nm.Trie.get(Lk.Member, k, cs)), row.fns(tc, p, q => q, k, cs, o, e))
    case Nt.Side.value{} Nums{_, _, Lk.Linked{_, Hm.Homes{_, +vs, _}, _, _, _}} Ob.Tables{_, _, +tv, _}:
      Equal.cong(Tr.Tree<U32>, U32, x => Ob.Fns.at(x, u), Ob.Place.at(Tr.Tree<U32>, p, Lk.Table.fns(tv, vs), Tr.Tree.none{}), Lk.Member.fns(Nm.Trie.get(Lk.Member, k, vs)), row.fns(tv, p, q => q, k, vs, o, e))
    case Nt.Side.tree{} Nums{_, _, Lk.Linked{_, Hm.Homes{_, _, +ts}, _, _, _}} Ob.Tables{_, _, _, +tt}:
      Equal.cong(Tr.Tree<U32>, U32, x => Ob.Fns.at(x, u), Ob.Place.at(Tr.Tree<U32>, p, Lk.Table.fns(tt, ts), Tr.Tree.none{}), Lk.Member.fns(Nm.Trie.get(Lk.Member, k, ts)), row.fns(tt, p, q => q, k, ts, o, e))

# Labels
# ------
#
# The number of a label is below 2^25 - 1, which is the kind of the word none{}. When a
# program uses the label (Used), its number is not one of the 64 kinds of Emit, and no
# other such label has it.

# the linker made these numbers, of homes that are there once, and the module fits
def Made(n: Nums) -> Data:
  match n:
    case Nums{+rt, +ps, +l}:
      K.P2({l == Nb.Parts.linked(rt, ps) : Lk.Linked}, K.P2({Nb.Parts.are_new(ps, [Pt.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}, {Lk.Linked.fits(l) == True{} : Bool}))

def label(n: Nums, +k: Tb.Key(), h: Made(n)) -> {U32.is_lt(Lab(n, k), 33554431) == True{} : Bool}:
  match n:
    case Nums{+rt, +ps, +l}:
      (+e, r) = h
      (new, fits) = r
      %Equal.sym(Lk.Linked, l, Nb.Parts.linked(rt, ps), e) : {U32.is_lt(Nb.Num.label(_, k), 33554431) == True{} : Bool}
      Nb.a_label_has_a_small_number(rt, ps, new, (%e : {Lk.Linked.fits(_) == True{} : Bool}; fits : {Lk.Linked.fits(Nb.Parts.linked(rt, ps)) == True{} : Bool}), k)

# it is less than each kind of a flat array
def below(n: Nums, +k: Tb.Key(), h: Made(n)) -> {U32.is_lt(Lab(n, k), 16777216) == True{} : Bool}:
  match n:
    case Nums{+rt, +ps, +l}:
      (+e, r) = h
      (_, fits) = r
      %Equal.sym(Lk.Linked, l, Nb.Parts.linked(rt, ps), e) : {U32.is_lt(Nb.Num.label(_, k), 16777216) == True{} : Bool}
      Ll.below(rt, ps, (%e : {Lk.Linked.fits(_) == True{} : Bool}; fits : {Lk.Linked.fits(Nb.Parts.linked(rt, ps)) == True{} : Bool}), k)

def small(+n: Nums, +k: Tb.Key(), h: Made(n)) -> {Fx.small(Lab(n, k)) == True{} : Bool}:
  Q.lt.trans(Lab(n, k), 33554431, 134217728, label(n, k, h), {==})

# some object of the program has the label k
def Used(n: Nums, +k: Tb.Key()) -> Data:
  match n:
    case Nums{+rt, +ps, _}:
      Sigma<&2, &2, Nt.Home, h => Sigma<&2, &2, Ob.Obj, o => K.P2({Nb.Parts.find(Homes(rt, ps), h) == Some{o} : Maybe<&2, Ob.Obj>}, {Nb.Obj.uses(o, k) == True{} : Bool})>>

def used(n: Nums, +k: Tb.Key(), m: Made(n), u: Used(n, k)) -> {U32.is_le(64, Lab(n, k)) == True{} : Bool}:
  match n:
    case Nums{+rt, +ps, +l}:
      (+e, r) = m
      (new, fits) = r
      (+h, a) = u
      (+o, b) = a
      (there, uses) = b
      %Equal.sym(Lk.Linked, l, Nb.Parts.linked(rt, ps), e) : {U32.is_le(64, Nb.Num.label(_, k)) == True{} : Bool}
      Nb.a_used_label_has_its_number(rt, ps, new, (%e : {Lk.Linked.fits(_) == True{} : Bool}; fits : {Lk.Linked.fits(Nb.Parts.linked(rt, ps)) == True{} : Bool}), h, o, k, there, uses)

def apart(n: Nums, +j: Tb.Key(), +k: Tb.Key(), m: Made(n), hj: Used(n, j), hk: Used(n, k), e: {Lab(n, j) == Lab(n, k) : U32}) -> {j == k : Tb.Key()}:
  match n:
    case Nums{+rt, +ps, +l}:
      (+el, r) = m
      (new, fits) = r
      (+h, a1) = hj
      (+o, a2) = a1
      (th, uj) = a2
      (+i, b1) = hk
      (+p, b2) = b1
      (ti, uk) = b2
      Nb.two_labels_have_two_numbers(rt, ps, new, (%el : {Lk.Linked.fits(_) == True{} : Bool}; fits : {Lk.Linked.fits(Nb.Parts.linked(rt, ps)) == True{} : Bool}), h, i, o, p, j, k, th, ti, uj, uk,
        (%el : {Nb.Num.label(_, j) == Nb.Num.label(_, k) : U32}; e : {Nb.Num.label(Nb.Parts.linked(rt, ps), j) == Nb.Num.label(Nb.Parts.linked(rt, ps), k) : U32}))
