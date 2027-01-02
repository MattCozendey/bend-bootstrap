# Link: the numbers of a module, as the proofs see them
# =====================================================
#
# The numbers are those of the program that the linker makes of some homes (Nums). The
# proofs about functions know only what this file says of them: each name has its number
# in the rows of an object (fn, kind), and what the laws of ../numbers.bend say of labels.

import Base
import ../../../Names/impl.bend as Nm
import ../../../Names/proof.bend as Np
import ../../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../../../Shared/proofs/kit.bend as K
import ../../shared/proofs/fixed.bend as Fx
import ../../../../Shared/proofs/numop.bend as Q
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ./table.bend as Tb
# the fills of the laws on labels, for label, used and apart
import ./label_laws.bend as Ll
import ../../../../Shared/proofs/split.bend as Spl
import ./lab_nums.bend as Lab2
import ./num_labels.bend as Num
import ../../../../Shared/proofs/word.bend as Wor
import ./terms.bend as Te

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
  Con{Nb.Part{Nt.Home.rt{}, rt}, ps}

# Rows
# ----

# the numbers n at the places of the tables t
def Rows(n: Nums, t: Ob.Tables) -> Ob.Rows:
  match n:
    case Nums{_, _, Lk.Linked{_, ms, ls, _, _}}:
      Lk.Tables.rows(t, ms, ls)

# the row of a table has at the place of k the number of k
def row.kind(t: Tb.Tab(), p: Ob.Place, -f: Ob.Place -> Ob.Place, +k: Tb.Key(), +ls: Lk.Labels, o: Tb.Own(t, f), e: {Tb.at(t, p) == Some{k} : Maybe<&2, Tb.Key()>}) ->
  {Ob.Row.at(U32, p, Lk.Table.kinds(t, ls), 0) == Lk.Label.number(Nm.Name.hash(k), k, ls) : U32}:
  match t p:
    case Nm.Trie.empty{} +q:
      K.none.some(Tb.Key(), {Ob.Row.at(U32, q, Ob.Row.none{}, 0) == Lk.Label.number(Nm.Name.hash(k), k, ls) : U32}, k, e)
    case Nm.Trie.node{+h, +j, _, _, _} Ob.Place.here{}:
      (_, r) = o
      (eh, _) = r
      %Equal.sym(U32, h, Nm.Name.hash(j), eh) : {Lk.Label.number(_, j, ls) == Lk.Label.number(Nm.Name.hash(k), k, ls) : U32}
      Equal.cong(Tb.Key(), U32, x => Lk.Label.number(Nm.Name.hash(x), x, ls), j, k, K.some.inj(Tb.Key(), j, k, e))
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
  {Ob.Row.at(Ob.Fns, p, Lk.Table.fns(t, ms), Ob.Fns.none{}) == Lk.Member.fns(Nm.Trie.get(Lk.Member, k, ms)) : Ob.Fns}:
  match t p:
    case Nm.Trie.empty{} +q:
      K.none.some(Tb.Key(), {Ob.Row.at(Ob.Fns, q, Ob.Row.none{}, Ob.Fns.none{}) == Lk.Member.fns(Nm.Trie.get(Lk.Member, k, ms)) : Ob.Fns}, k, e)
    case Nm.Trie.node{+h, +j, _, _, _} Ob.Place.here{}:
      (_, r) = o
      (eh, _) = r
      -t1 = Lk.Member.fns(Nm.Trie.get(Lk.Member, k, ms))
      %Equal.sym(U32, h, Nm.Name.hash(j), eh) : {Lk.Member.fns(Nm.Trie.find(Lk.Member, ms, _, _, j)) == t1 : Ob.Fns}
      Np.to.find(Lk.Member, m => {Lk.Member.fns(m) == t1 : Ob.Fns}, j, ms, Equal.cong(Tb.Key(), Ob.Fns, x => Lk.Member.fns(Nm.Trie.get(Lk.Member, x, ms)), j, k, K.some.inj(Tb.Key(), j, k, e)))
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
    case Nums{_, _, Lk.Linked{_, Lk.Homes{_, _, _}, +ls, _, _}} Ob.Tables{+tl, _, _, _}:
      row.kind(tl, p, q => q, k, ls, o, e)

# the functions of the set s of the def k have theirs
def fn(s: Nt.Side, +p: Ob.Place, +u: Nat, +k: Tb.Key(), n: Nums, t: Ob.Tables, o: Tb.Fine(Tables.side(s, t)), e: {Tb.at(Tables.side(s, t), p) == Some{k} : Maybe<&2, Tb.Key()>}) -> {Ob.Rows.fn(s, p, u, Rows(n, t)) == Fun(n, s, k, u) : U32}:
  match s n t:
    case Nt.Side.call{} Nums{_, _, Lk.Linked{_, Lk.Homes{+cs, _, _}, _, _, _}} Ob.Tables{_, +tc, _, _}:
      %row.fns(tc, p, q => q, k, cs, o, e) : {Ob.Fns.at(Ob.Row.at(Ob.Fns, p, Lk.Table.fns(tc, cs), Ob.Fns.none{}), u) == Ob.Fns.at(_, u) : U32}
      {==}
    case Nt.Side.value{} Nums{_, _, Lk.Linked{_, Lk.Homes{_, +vs, _}, _, _, _}} Ob.Tables{_, _, +tv, _}:
      %row.fns(tv, p, q => q, k, vs, o, e) : {Ob.Fns.at(Ob.Row.at(Ob.Fns, p, Lk.Table.fns(tv, vs), Ob.Fns.none{}), u) == Ob.Fns.at(_, u) : U32}
      {==}
    case Nt.Side.tree{} Nums{_, _, Lk.Linked{_, Lk.Homes{_, _, +ts}, _, _, _}} Ob.Tables{_, _, _, +tt}:
      %row.fns(tt, p, q => q, k, ts, o, e) : {Ob.Fns.at(Ob.Row.at(Ob.Fns, p, Lk.Table.fns(tt, ts), Ob.Fns.none{}), u) == Ob.Fns.at(_, u) : U32}
      {==}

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
      K.P2({l == Nb.Parts.linked(rt, ps) : Lk.Linked}, K.P2(K.Yes(Te.are_new.Part(ps, rt)), K.Yes(Lk.Linked.fits(l))))

def label(n: Nums, +k: Tb.Key(), h: Made(n)) -> K.Yes(U32.is_lt(Lab(n, k), 33554431)):
  match n:
    case Nums{+rt, +ps, +l}:
      (+e, r) = h
      (new, fits) = r
      %Equal.sym(Lk.Linked, l, Nb.Parts.linked(rt, ps), e) : K.Yes(U32.is_lt(Nb.Num.label(_, k), 33554431))
      Nb.a_label_has_a_small_number(rt, ps, new, (%e : K.Yes(Lk.Linked.fits(_)); fits : K.Yes(Te.fits.linked(rt, ps))), k)

# it is less than each kind of a flat array
def below(n: Nums, +k: Tb.Key(), h: Made(n)) -> K.Yes(U32.is_lt(Lab(n, k), 16777216)):
  match n:
    case Nums{+rt, +ps, +l}:
      (+e, r) = h
      (_, fits) = r
      +t3 = Ll.Kinds(rt, ps)
      +t1 = Lk.Labels.others(t3)
      -t2 = Lk.Label.index(t1, k, 0)
      %Equal.sym(Lk.Linked, l, Nb.Parts.linked(rt, ps), e) : K.Yes(U32.is_lt(Nb.Num.label(_, k), 16777216))
      Spl.bool(Ll.Is(t3, k), b => K.Yes(U32.is_lt(Ll.Number(b, t3, k), 16777216)), Lab2.first.flat(Nm.Name.hash(k)), Spl.bool.of(Num.Mem(t1, k), b2 => K.Yes(U32.is_lt(t2, 16777216)), +e2 => (%Equal.sym(U32, t2, Lab2.Second(Ll.At(t1, k)), Ll.second.is(t3, k, e2)) : K.Yes(U32.is_lt(_, 16777216)); Lab2.second.flat(Ll.At(t1, k), Ll.at.fits(t1, k, e2, Ll.few(rt, ps, (%e : K.Yes(Lk.Linked.fits(_)); fits : K.Yes(Te.fits.linked(rt, ps))))))), e2 => (%Equal.sym(U32, t2, 0, Ll.index.none(t1, k, 0, e2)) : K.Yes(U32.is_lt(_, 16777216)); {==})))

# some object of the program has the label k
def Used(n: Nums, +k: Tb.Key()) -> Data:
  match n:
    case Nums{+rt, +ps, _}:
      Sigma<&2, &2, Nt.Home, h => Sigma<&2, &2, Ob.Obj, o => K.P2({Nb.Parts.find(Homes(rt, ps), h) == Some{o} : Maybe<&2, Ob.Obj>}, K.Yes(Nb.Obj.uses(o, k)))>>

def used(n: Nums, +k: Tb.Key(), m: Made(n), u: Used(n, k)) -> K.Yes(U32.is_le(64, Lab(n, k))):
  match n:
    case Nums{+rt, +ps, +l}:
      (+e, r) = m
      (new, fits) = r
      (+h, a) = u
      (+o, b) = a
      (there, uses) = b
      %Equal.sym(Lk.Linked, l, Nb.Parts.linked(rt, ps), e) : K.Yes(U32.is_le(64, Nb.Num.label(_, k)))
      Nb.a_used_label_has_its_number(rt, ps, new, (%e : K.Yes(Lk.Linked.fits(_)); fits : K.Yes(Te.fits.linked(rt, ps))), h, o, k, there, uses)

def apart(n: Nums, +j: Tb.Key(), +k: Tb.Key(), m: Made(n), hj: Used(n, j), hk: Used(n, k), e: {Lab(n, j) == Lab(n, k) : U32}) -> {j == k : Tb.Key()}:
  match n:
    case Nums{+rt, +ps, _}:
      (+el, r) = m
      (new, fits) = r
      (+h, a1) = hj
      (+o, a2) = a1
      (th, uj) = a2
      (+i, b1) = hk
      (+p, b2) = b1
      (ti, uk) = b2
      Nb.two_labels_have_two_numbers(rt, ps, new, (%el : K.Yes(Lk.Linked.fits(_)); fits : K.Yes(Te.fits.linked(rt, ps))), h, i, o, p, j, k, th, ti, uj, uk,
        (%el : {Nb.Num.label(_, j) == Nb.Num.label(_, k) : U32}; e : {Nb.Num.label(Nb.Parts.linked(rt, ps), j) == Nb.Num.label(Nb.Parts.linked(rt, ps), k) : U32}))
