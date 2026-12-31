# The engine: twins have one module
# =================================
#
# Two programs with the same runtime, as many functions and the same pages, and with the same
# answers for each name (one_facts: Twins), have the same bytes: the linker reads the tables of
# the homes and of the labels only by a name.

import Base
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Emit/impl.bend as Em
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/shared/label.bend as Lb
import ../../../Targets/Wasm/Link/proofs/num_rows.bend as Ro
import ../../../Targets/Wasm/shared/bytes.bend as By
import ./one_facts.bend as Fa
import ../../../Shared/tree.bend as Tr
import ../../../Shared/proofs/nums.bend as Nu

def Bs() -> Data:
  List<&2, Word(8n)>

# Rows
# ----

def fns.row(t: Nm.Trie<Ob.Place>, p: Ob.Place, +s: Nt.Side, +u: Nat, +l: Lk.Linked, +m: Lk.Linked, +q: Fa.Twins(l, m)) -> {Ob.Fns.at(Ob.Place.at(Tr.Tree<U32>, p, Lk.Table.fns(t, Hm.Homes.side(Lk.Member, s, Lk.Linked.members(l))), Tr.Tree.none{}), u) == Ob.Fns.at(Ob.Place.at(Tr.Tree<U32>, p, Lk.Table.fns(t, Hm.Homes.side(Lk.Member, s, Lk.Linked.members(m))), Tr.Tree.none{}), u) : U32}:
  match t p:
    case Nm.Trie.empty{} Ob.Place.here{}:
      {==}
    case Nm.Trie.empty{} Ob.Place.lo{_}:
      {==}
    case Nm.Trie.empty{} Ob.Place.hi{_}:
      {==}
    case Nm.Trie.node{+h, +k, _, _, _} Ob.Place.here{}:
      Fa.twins.num(l, m, q, s, h, k, u)
    case Nm.Trie.node{_, _, _, +lo, _} Ob.Place.lo{+p1}:
      fns.row(lo, p1, s, u, l, m, q)
    case Nm.Trie.node{_, _, _, _, +hi} Ob.Place.hi{+p1}:
      fns.row(hi, p1, s, u, l, m, q)

def label.is(+h: U32, +k: Fa.Name(), +l: Lk.Linked, +m: Lk.Linked, +q: Fa.Twins(l, m)) -> {Lb.Label.number(h, k, Lk.Linked.labels(l)) == Lb.Label.number(h, k, Lk.Linked.labels(m)) : U32}:
  +c = Lb.Label.cell(h)
  %Fa.twins.at(l, m, q, c) : {Lb.Label.index.if(Lb.Uses.is_first(Lb.Labels.at(Lk.Linked.labels(l), c), k), U32.or(4194304, c), u => Lb.Label.index(Lb.Labels.others(Lk.Linked.labels(l)), k, 0)) == Lb.Label.index.if(Lb.Uses.is_first(_, k), U32.or(4194304, c), u => Lb.Label.index(Lb.Labels.others(Lk.Linked.labels(m)), k, 0)) : U32}
  %Fa.twins.others(l, m, q) : {Lb.Label.index.if(Lb.Uses.is_first(Lb.Labels.at(Lk.Linked.labels(l), c), k), U32.or(4194304, c), u => Lb.Label.index(Lb.Labels.others(Lk.Linked.labels(l)), k, 0)) == Lb.Label.index.if(Lb.Uses.is_first(Lb.Labels.at(Lk.Linked.labels(l), c), k), U32.or(4194304, c), u => Lb.Label.index(_, k, 0)) : U32}
  {==}

def kind.row(t: Nm.Trie<Ob.Place>, p: Ob.Place, +l: Lk.Linked, +m: Lk.Linked, +q: Fa.Twins(l, m)) -> {Ob.Place.at(U32, p, Lk.Table.kinds(t, Lk.Linked.labels(l)), 0) == Ob.Place.at(U32, p, Lk.Table.kinds(t, Lk.Linked.labels(m)), 0) : U32}:
  match t p:
    case Nm.Trie.empty{} Ob.Place.here{}:
      {==}
    case Nm.Trie.empty{} Ob.Place.lo{_}:
      {==}
    case Nm.Trie.empty{} Ob.Place.hi{_}:
      {==}
    case Nm.Trie.node{+h, +k, _, _, _} Ob.Place.here{}:
      label.is(h, k, l, m, q)
    case Nm.Trie.node{_, _, _, +lo, _} Ob.Place.lo{+p1}:
      kind.row(lo, p1, l, m, q)
    case Nm.Trie.node{_, _, _, _, +hi} Ob.Place.hi{+p1}:
      kind.row(hi, p1, l, m, q)

# the table of the object o for the side s, and that of its labels
def Table(s: Nt.Side, o: Ob.Obj) -> Nm.Trie<Ob.Place>:
  match s o:
    case Nt.Side.call{} Ob.Obj{_, _, _, Ob.Tables{_, t, _, _}}:
      t
    case Nt.Side.value{} Ob.Obj{_, _, _, Ob.Tables{_, _, t, _}}:
      t
    case Nt.Side.tree{} Ob.Obj{_, _, _, Ob.Tables{_, _, _, t}}:
      t

def rows.fn(s: Nt.Side, o: Ob.Obj, l: Lk.Linked, +p: Ob.Place, +u: Nat) -> {Ob.Rows.fn(s, p, u, Lk.Linked.rows(o, l)) == Ob.Fns.at(Ob.Place.at(Tr.Tree<U32>, p, Lk.Table.fns(Table(s, o), Hm.Homes.side(Lk.Member, s, Lk.Linked.members(l))), Tr.Tree.none{}), u) : U32}:
  match s o l:
    case Nt.Side.call{} Ob.Obj{_, _, _, Ob.Tables{_, _, _, _}} Lk.Linked{_, Hm.Homes{_, _, _}, _, _, _}:
      {==}
    case Nt.Side.value{} Ob.Obj{_, _, _, Ob.Tables{_, _, _, _}} Lk.Linked{_, Hm.Homes{_, _, _}, _, _, _}:
      {==}
    case Nt.Side.tree{} Ob.Obj{_, _, _, Ob.Tables{_, _, _, _}} Lk.Linked{_, Hm.Homes{_, _, _}, _, _, _}:
      {==}

def rows.kind(o: Ob.Obj, l: Lk.Linked, +p: Ob.Place) -> {Ob.Rows.kind(p, Lk.Linked.rows(o, l)) == Ob.Place.at(U32, p, Lk.Table.kinds(Lk.Obj.labels(o), Lk.Linked.labels(l)), 0) : U32}:
  match o l:
    case Ob.Obj{_, _, _, Ob.Tables{_, _, _, _}} Lk.Linked{_, Hm.Homes{_, _, _}, _, _, _}:
      {==}

# FACT: the numbers for an object are the same
def fn.is(+o: Ob.Obj, +s: Nt.Side, +p: Ob.Place, +u: Nat, +l: Lk.Linked, +m: Lk.Linked, +q: Fa.Twins(l, m)) -> {Ob.Rows.fn(s, p, u, Lk.Linked.rows(o, l)) == Ob.Rows.fn(s, p, u, Lk.Linked.rows(o, m)) : U32}:
  Equal.trans(U32, Ob.Rows.fn(s, p, u, Lk.Linked.rows(o, l)), Ob.Fns.at(Ob.Place.at(Tr.Tree<U32>, p, Lk.Table.fns(Table(s, o), Hm.Homes.side(Lk.Member, s, Lk.Linked.members(l))), Tr.Tree.none{}), u), Ob.Rows.fn(s, p, u, Lk.Linked.rows(o, m)), rows.fn(s, o, l, p, u),
    Equal.trans(U32, Ob.Fns.at(Ob.Place.at(Tr.Tree<U32>, p, Lk.Table.fns(Table(s, o), Hm.Homes.side(Lk.Member, s, Lk.Linked.members(l))), Tr.Tree.none{}), u), Ob.Fns.at(Ob.Place.at(Tr.Tree<U32>, p, Lk.Table.fns(Table(s, o), Hm.Homes.side(Lk.Member, s, Lk.Linked.members(m))), Tr.Tree.none{}), u), Ob.Rows.fn(s, p, u, Lk.Linked.rows(o, m)), fns.row(Table(s, o), p, s, u, l, m, q), Equal.sym(U32, Ob.Rows.fn(s, p, u, Lk.Linked.rows(o, m)), Ob.Fns.at(Ob.Place.at(Tr.Tree<U32>, p, Lk.Table.fns(Table(s, o), Hm.Homes.side(Lk.Member, s, Lk.Linked.members(m))), Tr.Tree.none{}), u), rows.fn(s, o, m, p, u))))

def kind.is(+o: Ob.Obj, +p: Ob.Place, +l: Lk.Linked, +m: Lk.Linked, +q: Fa.Twins(l, m)) -> {Ob.Rows.kind(p, Lk.Linked.rows(o, l)) == Ob.Rows.kind(p, Lk.Linked.rows(o, m)) : U32}:
  Equal.trans(U32, Ob.Rows.kind(p, Lk.Linked.rows(o, l)), Ob.Place.at(U32, p, Lk.Table.kinds(Lk.Obj.labels(o), Lk.Linked.labels(l)), 0), Ob.Rows.kind(p, Lk.Linked.rows(o, m)), rows.kind(o, l, p),
    Equal.trans(U32, Ob.Place.at(U32, p, Lk.Table.kinds(Lk.Obj.labels(o), Lk.Linked.labels(l)), 0), Ob.Place.at(U32, p, Lk.Table.kinds(Lk.Obj.labels(o), Lk.Linked.labels(m)), 0), Ob.Rows.kind(p, Lk.Linked.rows(o, m)), kind.row(Lk.Obj.labels(o), p, l, m, q), Equal.sym(U32, Ob.Rows.kind(p, Lk.Linked.rows(o, m)), Ob.Place.at(U32, p, Lk.Table.kinds(Lk.Obj.labels(o), Lk.Linked.labels(m)), 0), rows.kind(o, m, p))))

# Code
# ----

def parts.is(ps: List<&2, Ob.Part>, +o: Ob.Obj, +l: Lk.Linked, +m: Lk.Linked, +q: Fa.Twins(l, m), +r: Bs()) -> {Ob.Parts.bytes(ps, Lk.Linked.rows(o, l), r) == Ob.Parts.bytes(ps, Lk.Linked.rows(o, m), r) : Bs()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Ob.Part.byte{+b}, +rest}:
      parts.is(rest, o, l, m, q, By.Put(b, r))
    case Con{Ob.Part.two{+y}, +rest}:
      parts.is(rest, o, l, m, q, By.Put(y, By.Put(U32.shrn(y, 8n), r)))
    case Con{Ob.Part.three{+y}, +rest}:
      parts.is(rest, o, l, m, q, By.Put(y, By.Put(U32.shrn(y, 8n), By.Put(U32.shrn(y, Nu.n16()), r))))
    case Con{Ob.Part.half{+y0, +y1, +y2, +y3}, +rest}:
      parts.is(rest, o, l, m, q, Ob.Four(y3, Ob.Four(y2, Ob.Four(y1, Ob.Four(y0, r)))))
    case Con{Ob.Part.pair{+y0, +y1}, +rest}:
      parts.is(rest, o, l, m, q, Ob.Four(y1, Ob.Four(y0, r)))
    case Con{Ob.Part.four{+w}, +rest}:
      parts.is(rest, o, l, m, q, Ob.Four(w, r))
    case Con{Ob.Part.eight{+a, +b, +c, +d, +e, +f, +g, +h}, +rest}:
      parts.is(rest, o, l, m, q, Ob.Four(h, Ob.Four(g, Ob.Four(f, Ob.Four(e, Ob.Four(d, Ob.Four(c, Ob.Four(b, Ob.Four(a, r)))))))))
    case Con{Ob.Part.fn{+s, +p, +u}, +rest}:
      Equal.trans(Bs(), Ob.Parts.bytes(rest, Lk.Linked.rows(o, l), Ob.Leb4(Ob.Rows.fn(s, p, u, Lk.Linked.rows(o, l)), r)), Ob.Parts.bytes(rest, Lk.Linked.rows(o, m), Ob.Leb4(Ob.Rows.fn(s, p, u, Lk.Linked.rows(o, l)), r)), Ob.Parts.bytes(rest, Lk.Linked.rows(o, m), Ob.Leb4(Ob.Rows.fn(s, p, u, Lk.Linked.rows(o, m)), r)), parts.is(rest, o, l, m, q, Ob.Leb4(Ob.Rows.fn(s, p, u, Lk.Linked.rows(o, l)), r)),
        Equal.cong(U32, Bs(), n => Ob.Parts.bytes(rest, Lk.Linked.rows(o, m), Ob.Leb4(n, r)), Ob.Rows.fn(s, p, u, Lk.Linked.rows(o, l)), Ob.Rows.fn(s, p, u, Lk.Linked.rows(o, m)), fn.is(o, s, p, u, l, m, q)))
    case Con{Ob.Part.kind{+p}, +rest}:
      Equal.trans(Bs(), Ob.Parts.bytes(rest, Lk.Linked.rows(o, l), Ob.Leb4(Ob.Rows.kind(p, Lk.Linked.rows(o, l)), r)), Ob.Parts.bytes(rest, Lk.Linked.rows(o, m), Ob.Leb4(Ob.Rows.kind(p, Lk.Linked.rows(o, l)), r)), Ob.Parts.bytes(rest, Lk.Linked.rows(o, m), Ob.Leb4(Ob.Rows.kind(p, Lk.Linked.rows(o, m)), r)), parts.is(rest, o, l, m, q, Ob.Leb4(Ob.Rows.kind(p, Lk.Linked.rows(o, l)), r)),
        Equal.cong(U32, Bs(), n => Ob.Parts.bytes(rest, Lk.Linked.rows(o, m), Ob.Leb4(n, r)), Ob.Rows.kind(p, Lk.Linked.rows(o, l)), Ob.Rows.kind(p, Lk.Linked.rows(o, m)), kind.is(o, p, l, m, q)))
    case Con{Ob.Part.fn_low{+s, +p, +u}, +rest}:
      Equal.trans(Bs(), Ob.Parts.bytes(rest, Lk.Linked.rows(o, l), Ob.Low4(Ob.Rows.fn(s, p, u, Lk.Linked.rows(o, l)), r)), Ob.Parts.bytes(rest, Lk.Linked.rows(o, m), Ob.Low4(Ob.Rows.fn(s, p, u, Lk.Linked.rows(o, l)), r)), Ob.Parts.bytes(rest, Lk.Linked.rows(o, m), Ob.Low4(Ob.Rows.fn(s, p, u, Lk.Linked.rows(o, m)), r)), parts.is(rest, o, l, m, q, Ob.Low4(Ob.Rows.fn(s, p, u, Lk.Linked.rows(o, l)), r)),
        Equal.cong(U32, Bs(), n => Ob.Parts.bytes(rest, Lk.Linked.rows(o, m), Ob.Low4(n, r)), Ob.Rows.fn(s, p, u, Lk.Linked.rows(o, l)), Ob.Rows.fn(s, p, u, Lk.Linked.rows(o, m)), fn.is(o, s, p, u, l, m, q)))
    case Con{Ob.Part.kind_low{+p}, +rest}:
      Equal.trans(Bs(), Ob.Parts.bytes(rest, Lk.Linked.rows(o, l), Ob.Low4(Ob.Rows.kind(p, Lk.Linked.rows(o, l)), r)), Ob.Parts.bytes(rest, Lk.Linked.rows(o, m), Ob.Low4(Ob.Rows.kind(p, Lk.Linked.rows(o, l)), r)), Ob.Parts.bytes(rest, Lk.Linked.rows(o, m), Ob.Low4(Ob.Rows.kind(p, Lk.Linked.rows(o, m)), r)), parts.is(rest, o, l, m, q, Ob.Low4(Ob.Rows.kind(p, Lk.Linked.rows(o, l)), r)),
        Equal.cong(U32, Bs(), n => Ob.Parts.bytes(rest, Lk.Linked.rows(o, m), Ob.Low4(n, r)), Ob.Rows.kind(p, Lk.Linked.rows(o, l)), Ob.Rows.kind(p, Lk.Linked.rows(o, m)), kind.is(o, p, l, m, q)))
    case Con{Ob.Part.ctor{+p, +f, +lo}, +rest}:
      Equal.trans(Bs(), Ob.Parts.bytes(rest, Lk.Linked.rows(o, l), Ob.Ctor.bytes(Em.Hi(Ob.Rows.kind(p, Lk.Linked.rows(o, l)), f), lo, r)), Ob.Parts.bytes(rest, Lk.Linked.rows(o, m), Ob.Ctor.bytes(Em.Hi(Ob.Rows.kind(p, Lk.Linked.rows(o, l)), f), lo, r)), Ob.Parts.bytes(rest, Lk.Linked.rows(o, m), Ob.Ctor.bytes(Em.Hi(Ob.Rows.kind(p, Lk.Linked.rows(o, m)), f), lo, r)), parts.is(rest, o, l, m, q, Ob.Ctor.bytes(Em.Hi(Ob.Rows.kind(p, Lk.Linked.rows(o, l)), f), lo, r)),
        Equal.cong(U32, Bs(), n => Ob.Parts.bytes(rest, Lk.Linked.rows(o, m), Ob.Ctor.bytes(Em.Hi(n, f), lo, r)), Ob.Rows.kind(p, Lk.Linked.rows(o, l)), Ob.Rows.kind(p, Lk.Linked.rows(o, m)), kind.is(o, p, l, m, q)))

# FACT: the bytes of a body are the same
def body.is(b: Ob.Body, +o: Ob.Obj, +l: Lk.Linked, +m: Lk.Linked, +q: Fa.Twins(l, m), +r: Bs()) -> {Ob.Body.bytes(b, Lk.Linked.rows(o, l), r) == Ob.Body.bytes(b, Lk.Linked.rows(o, m), r) : Bs()}:
  match b:
    case Ob.Body{_, +size, +ps}:
      Equal.cong(Bs(), Bs(), x => By.Uleb.nat(size, x), Ob.Parts.bytes(ps, Lk.Linked.rows(o, l), r), Ob.Parts.bytes(ps, Lk.Linked.rows(o, m), r), parts.is(ps, o, l, m, q, r))

# the object of the home h; a: its hash
def Its(h: Nt.Home, +a: U32, +l: Lk.Linked) -> Ob.Obj:
  match h:
    case Nt.Home.def{+s, +k}:
      Maybe.default(&2, Ob.Obj, Lk.Member.obj(Fa.Find(l, s, a, k)), Lk.Linked.runtime(l))
    case Nt.Home.rt{}:
      Lk.Linked.runtime(l)

def its.rows(h: Nt.Home, +a: U32, +l: Lk.Linked) -> {Lk.Homes.row(h, a, Lk.Homes.rows(Lk.Linked.members(l), l), Lk.Linked.rows(Lk.Linked.runtime(l), l)) == Lk.Linked.rows(Its(h, a, l), l) : Ob.Rows}:
  match h:
    case Nt.Home.rt{}:
      {==}
    case Nt.Home.def{+s, +k}:
      +t = Hm.Homes.side(Lk.Member, s, Lk.Linked.members(l))
      +rt = Lk.Linked.runtime(l)
      +o = Lk.Member.obj(Fa.Find(l, s, a, k))
      %Equal.sym(Nm.Trie<Ob.Rows>, Hm.Homes.side(Ob.Rows, s, Lk.Homes.rows(Lk.Linked.members(l), l)), Lk.Trie.rows(t, l), Ro.side(s, Lk.Linked.members(l), l)) :
        {Maybe.default(&2, Ob.Rows, Nm.Trie.find(Ob.Rows, _, a, a, k), Lk.Linked.rows(rt, l)) == Lk.Linked.rows(Maybe.default(&2, Ob.Obj, o, rt), l) : Ob.Rows}
      %Equal.sym(Maybe<&2, Ob.Rows>, Nm.Trie.find(Ob.Rows, Lk.Trie.rows(t, l), a, a, k), Ro.Found(o, l), Ro.trie(t, l, a, a, k)) :
        {Maybe.default(&2, Ob.Rows, _, Lk.Linked.rows(rt, l)) == Lk.Linked.rows(Maybe.default(&2, Ob.Obj, o, rt), l) : Ob.Rows}
      Ro.found.or(o, l, rt)

def its.is(h: Nt.Home, +a: U32, +l: Lk.Linked, +m: Lk.Linked, +q: Fa.Twins(l, m), +er: {Lk.Linked.runtime(l) == Lk.Linked.runtime(m) : Ob.Obj}) -> {Its(h, a, l) == Its(h, a, m) : Ob.Obj}:
  match h:
    case Nt.Home.rt{}:
      er
    case Nt.Home.def{+s, +k}:
      %er : {Maybe.default(&2, Ob.Obj, Lk.Member.obj(Fa.Find(l, s, a, k)), Lk.Linked.runtime(l)) == Maybe.default(&2, Ob.Obj, Lk.Member.obj(Fa.Find(m, s, a, k)), _) : Ob.Obj}
      %Fa.twins.obj(l, m, q, s, a, k) : {Maybe.default(&2, Ob.Obj, Lk.Member.obj(Fa.Find(l, s, a, k)), Lk.Linked.runtime(l)) == Maybe.default(&2, Ob.Obj, _, Lk.Linked.runtime(l)) : Ob.Obj}
      {==}

# FACT: the code of the slots ss
def code.is(ss: List<&2, Lk.Slot>, +l: Lk.Linked, +m: Lk.Linked, +q: Fa.Twins(l, m), +er: {Lk.Linked.runtime(l) == Lk.Linked.runtime(m) : Ob.Obj}, +r: Bs()) -> {Lk.Slots.code(ss, Lk.Homes.rows(Lk.Linked.members(l), l), Lk.Linked.rows(Lk.Linked.runtime(l), l), r) == Lk.Slots.code(ss, Lk.Homes.rows(Lk.Linked.members(m), m), Lk.Linked.rows(Lk.Linked.runtime(m), m), r) : Bs()}:
  match ss:
    case Nil{}:
      {==}
    case Con{Lk.Slot.free{}, +rest}:
      Equal.cong(Bs(), Bs(), x => Ob.Body.bytes(Ob.Body.filler(), Lk.Rows.none(), x), Lk.Slots.code(rest, Lk.Homes.rows(Lk.Linked.members(l), l), Lk.Linked.rows(Lk.Linked.runtime(l), l), r), Lk.Slots.code(rest, Lk.Homes.rows(Lk.Linked.members(m), m), Lk.Linked.rows(Lk.Linked.runtime(m), m), r), code.is(rest, l, m, q, er, r))
    case Con{Lk.Slot.fn{Lk.Func{_, +h, _, +a, _, _, _, +b}}, +rest}:
      %code.is(rest, l, m, q, er, r) : {Ob.Body.bytes(b, Lk.Homes.row(h, a, Lk.Homes.rows(Lk.Linked.members(l), l), Lk.Linked.rows(Lk.Linked.runtime(l), l)), Lk.Slots.code(rest, Lk.Homes.rows(Lk.Linked.members(l), l), Lk.Linked.rows(Lk.Linked.runtime(l), l), r)) == Ob.Body.bytes(b, Lk.Homes.row(h, a, Lk.Homes.rows(Lk.Linked.members(m), m), Lk.Linked.rows(Lk.Linked.runtime(m), m)), _) : Bs()}
      +x = Lk.Slots.code(rest, Lk.Homes.rows(Lk.Linked.members(l), l), Lk.Linked.rows(Lk.Linked.runtime(l), l), r)
      %Equal.sym(Ob.Rows, Lk.Homes.row(h, a, Lk.Homes.rows(Lk.Linked.members(l), l), Lk.Linked.rows(Lk.Linked.runtime(l), l)), Lk.Linked.rows(Its(h, a, l), l), its.rows(h, a, l)) : {Ob.Body.bytes(b, _, x) == Ob.Body.bytes(b, Lk.Homes.row(h, a, Lk.Homes.rows(Lk.Linked.members(m), m), Lk.Linked.rows(Lk.Linked.runtime(m), m)), x) : Bs()}
      %Equal.sym(Ob.Rows, Lk.Homes.row(h, a, Lk.Homes.rows(Lk.Linked.members(m), m), Lk.Linked.rows(Lk.Linked.runtime(m), m)), Lk.Linked.rows(Its(h, a, m), m), its.rows(h, a, m)) : {Ob.Body.bytes(b, Lk.Linked.rows(Its(h, a, l), l), x) == Ob.Body.bytes(b, _, x) : Bs()}
      %its.is(h, a, l, m, q, er) : {Ob.Body.bytes(b, Lk.Linked.rows(Its(h, a, l), l), x) == Ob.Body.bytes(b, Lk.Linked.rows(_, m), x) : Bs()}
      body.is(b, Its(h, a, l), l, m, q, x)

# FACT: the code of the parts ps
def codes.is(ps: List<&2, Lk.Part>, +l: Lk.Linked, +m: Lk.Linked, +q: Fa.Twins(l, m), +er: {Lk.Linked.runtime(l) == Lk.Linked.runtime(m) : Ob.Obj}, +r: Bs()) -> {Lk.Parts.code(ps, Lk.Homes.rows(Lk.Linked.members(l), l), Lk.Linked.rows(Lk.Linked.runtime(l), l), r) == Lk.Parts.code(ps, Lk.Homes.rows(Lk.Linked.members(m), m), Lk.Linked.rows(Lk.Linked.runtime(m), m), r) : Bs()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Lk.Part{_, _, +ss}, +rest}:
      %codes.is(rest, l, m, q, er, r) : {Lk.Slots.code(ss, Lk.Homes.rows(Lk.Linked.members(l), l), Lk.Linked.rows(Lk.Linked.runtime(l), l), Lk.Parts.code(rest, Lk.Homes.rows(Lk.Linked.members(l), l), Lk.Linked.rows(Lk.Linked.runtime(l), l), r)) == Lk.Slots.code(ss, Lk.Homes.rows(Lk.Linked.members(m), m), Lk.Linked.rows(Lk.Linked.runtime(m), m), _) : Bs()}
      code.is(ss, l, m, q, er, Lk.Parts.code(rest, Lk.Homes.rows(Lk.Linked.members(l), l), Lk.Linked.rows(Lk.Linked.runtime(l), l), r))

# Names
# -----

# the number of the first function of a name, written as Short.digits writes it: the kernel in
# Lean compares the digits of two numbers as they are written, or goes through all of them
def first.is(+l: Lk.Linked, +m: Lk.Linked, +q: Fa.Twins(l, m), +s: Nt.Side, +a: U32, +k: Fa.Name()) ->
  {Ob.Fns.at(Lk.Member.fns(Nm.Trie.find(Lk.Member, Hm.Homes.side(Lk.Member, s, Lk.Linked.members(l)), a, a, k)), 0n) == Ob.Fns.at(Lk.Member.fns(Nm.Trie.find(Lk.Member, Hm.Homes.side(Lk.Member, s, Lk.Linked.members(m)), a, a, k)), 0n) : U32}:
  Fa.twins.num(l, m, q, s, a, k, 0n)

def digits.is(h: Nt.Home, u: Nat, +a: U32, +l: Lk.Linked, +m: Lk.Linked, +q: Fa.Twins(l, m)) -> {Lk.Short.digits(h, u, a, Lk.Linked.members(l)) == Lk.Short.digits(h, u, a, Lk.Linked.members(m)) : Maybe<&2, List<&2, U32>>}:
  match h u:
    case Nt.Home.rt{} _:
      {==}
    case Nt.Home.def{_, _} 0n:
      {==}
    case Nt.Home.def{+s, +k} 1n+_:
      %first.is(l, m, q, s, a, k) : {Some{Lk.Bits.digits(Nu.n32(), Ob.Fns.at(Lk.Member.fns(Nm.Trie.find(Lk.Member, Hm.Homes.side(Lk.Member, s, Lk.Linked.members(l)), a, a, k)), 0n))} == Some{Lk.Bits.digits(Nu.n32(), _)} : Maybe<&2, List<&2, U32>>}
      {==}

def short.is(ss: List<&2, Lk.Slot>, +i: U32, +l: Lk.Linked, +m: Lk.Linked, +q: Fa.Twins(l, m), +r: Bs()) -> {Lk.Slots.short(ss, i, Lk.Linked.members(l), r) == Lk.Slots.short(ss, i, Lk.Linked.members(m), r) : Bs()}:
  match ss:
    case Nil{}:
      {==}
    case Con{Lk.Slot.free{}, +rest}:
      short.is(rest, U32.inc(i), l, m, q, r)
    case Con{Lk.Slot.fn{Lk.Func{_, +h, +u, +a, +ds, +n, _, _}}, +rest}:
      %short.is(rest, U32.inc(i), l, m, q, r) : {By.Uleb(i, Lk.Short.name(Lk.Short.digits(h, u, a, Lk.Linked.members(l)), h, ds, n, Lk.Slots.short(rest, U32.inc(i), Lk.Linked.members(l), r))) == By.Uleb(i, Lk.Short.name(Lk.Short.digits(h, u, a, Lk.Linked.members(m)), h, ds, n, _)) : Bs()}
      %digits.is(h, u, a, l, m, q) : {By.Uleb(i, Lk.Short.name(Lk.Short.digits(h, u, a, Lk.Linked.members(l)), h, ds, n, Lk.Slots.short(rest, U32.inc(i), Lk.Linked.members(l), r))) == By.Uleb(i, Lk.Short.name(_, h, ds, n, Lk.Slots.short(rest, U32.inc(i), Lk.Linked.members(l), r))) : Bs()}
      {==}

def size.is(ss: List<&2, Lk.Slot>, +i: U32, +l: Lk.Linked, +m: Lk.Linked, +q: Fa.Twins(l, m)) -> {Lk.Slots.short.size(ss, i, Lk.Linked.members(l)) == Lk.Slots.short.size(ss, i, Lk.Linked.members(m)) : Nat}:
  match ss:
    case Nil{}:
      {==}
    case Con{Lk.Slot.free{}, +rest}:
      size.is(rest, U32.inc(i), l, m, q)
    case Con{Lk.Slot.fn{Lk.Func{_, +h, +u, +a, _, +n, _, _}}, +rest}:
      %size.is(rest, U32.inc(i), l, m, q) : {Nat.add(Nat.add(Lk.Uleb.room(i), Lk.Short.size(Lk.Short.digits(h, u, a, Lk.Linked.members(l)), n)), Lk.Slots.short.size(rest, U32.inc(i), Lk.Linked.members(l))) == Nat.add(Nat.add(Lk.Uleb.room(i), Lk.Short.size(Lk.Short.digits(h, u, a, Lk.Linked.members(m)), n)), _) : Nat}
      %digits.is(h, u, a, l, m, q) : {Nat.add(Nat.add(Lk.Uleb.room(i), Lk.Short.size(Lk.Short.digits(h, u, a, Lk.Linked.members(l)), n)), Lk.Slots.short.size(rest, U32.inc(i), Lk.Linked.members(l))) == Nat.add(Nat.add(Lk.Uleb.room(i), Lk.Short.size(_, n)), Lk.Slots.short.size(rest, U32.inc(i), Lk.Linked.members(l))) : Nat}
      {==}

# FACT: the short names of the parts ps
def names.is(ps: List<&2, Lk.Part>, +l: Lk.Linked, +m: Lk.Linked, +q: Fa.Twins(l, m), +r: Bs()) -> {Lk.Parts.names(ps, Lk.Naming.short{Lk.Linked.members(l)}, r) == Lk.Parts.names(ps, Lk.Naming.short{Lk.Linked.members(m)}, r) : Bs()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Lk.Part{_, +i, +ss}, +rest}:
      %names.is(rest, l, m, q, r) : {Lk.Slots.short(ss, i, Lk.Linked.members(l), Lk.Parts.names(rest, Lk.Naming.short{Lk.Linked.members(l)}, r)) == Lk.Slots.short(ss, i, Lk.Linked.members(m), _) : Bs()}
      short.is(ss, i, l, m, q, Lk.Parts.names(rest, Lk.Naming.short{Lk.Linked.members(l)}, r))

def sizes.is(ps: List<&2, Lk.Part>, +l: Lk.Linked, +m: Lk.Linked, +q: Fa.Twins(l, m)) -> {Lk.Parts.short.size(ps, Lk.Linked.members(l)) == Lk.Parts.short.size(ps, Lk.Linked.members(m)) : Nat}:
  match ps:
    case Nil{}:
      {==}
    case Con{Lk.Part{_, +i, +ss}, +rest}:
      %sizes.is(rest, l, m, q) : {Nat.add(Lk.Slots.short.size(ss, i, Lk.Linked.members(l)), Lk.Parts.short.size(rest, Lk.Linked.members(l))) == Nat.add(Lk.Slots.short.size(ss, i, Lk.Linked.members(m)), _) : Nat}
      Equal.cong(Nat, Nat, x => Nat.add(x, Lk.Parts.short.size(rest, Lk.Linked.members(l))), Lk.Slots.short.size(ss, i, Lk.Linked.members(l)), Lk.Slots.short.size(ss, i, Lk.Linked.members(m)), size.is(ss, i, l, m, q))

# FACT: the names of the parts ps, full or short
def naming.is(full: Bool, +ps: List<&2, Lk.Part>, +l: Lk.Linked, +m: Lk.Linked, +q: Fa.Twins(l, m)) -> {Lk.Parts.names(ps, Lk.Naming.if(full, Lk.Linked.members(l)), Nil{}) == Lk.Parts.names(ps, Lk.Naming.if(full, Lk.Linked.members(m)), Nil{}) : Bs()}:
  match full:
    case True{}:
      {==}
    case False{}:
      names.is(ps, l, m, q, Nil{})
