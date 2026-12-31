# roles: the numbers of the names of a program
# ============================================

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Names/impl.bend as Nn
import ../../../../Compiler/Names/proof.bend as Np
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Na
import ../../../Pair/body.bend as B
import ../../label.bend as Lb
import ../../proofs/label_cells.bend as La
import ../../proofs/label_names.bend as O
import ../../proofs/label_laws.bend as Ll
import ../names.bend as Nm
import ./names_spec.bend as S

# In use
# ------

# all of ks are in use after the operations os
def Used(ks: List<&2, Nm.Name()>, +os: La.Ops()) -> Data:
  match ks:
    case Nil{}:
      Unit
    case Con{+k, rest}:
      Gc.And(Ll.Pos(La.Count(os, k)), Used(rest, os))

# and all names of the table t
def In(t: Nn.Trie<Unit>, +os: La.Ops()) -> Data:
  match t:
    case Nn.Trie.empty{}:
      Unit
    case Nn.Trie.node{_, +k, _, lo, hi}:
      Gc.And(Ll.Pos(La.Count(os, k)), Gc.And(In(lo, os), In(hi, os)))

# more names change nothing
def pos.more(+t: Nn.Trie<Unit>, +os: La.Ops(), +k: Nm.Name(), h: Ll.Pos(La.Count(os, k))) -> Ll.Pos(La.Count(La.More(Unit, t, os), k)):
  %Equal.sym(Nat, La.Count(La.More(Unit, t, os), k), Nat.add(La.Nodes(Unit, t, k), La.Count(os, k)), La.count.more(Unit, t, os, k)) : Ll.Pos(_)
  Ll.pos.r(La.Nodes(Unit, t, k), La.Count(os, k), h)

def in.more(u: Nn.Trie<Unit>, +t: Nn.Trie<Unit>, +os: La.Ops(), h: In(u, os)) -> In(u, La.More(Unit, t, os)):
  match u h:
    case Nn.Trie.empty{} _:
      Unit{}
    case Nn.Trie.node{_, +k, _, +lo, +hi} Tuple{h0, Tuple{h1, h2}}:
      (pos.more(t, os, k, h0), (in.more(lo, t, os, h1), in.more(hi, t, os, h2)))

def pos.new(+k: Nm.Name(), +os: La.Ops()) -> Ll.Pos(La.Count(Con{La.Op.more{k}, os}, k)):
  %Equal.sym(Cmp, Lb.Name.cmp(k, k), EQ{}, O.name.refl(k)) : Ll.Pos(La.Pick(_, 1n+La.Count(os, k), La.Count(os, k)))
  {==}

def in.all(t: Nn.Trie<Unit>, +os: La.Ops()) -> In(t, La.More(Unit, t, os)):
  match t:
    case Nn.Trie.empty{}:
      Unit{}
    case Nn.Trie.node{_, +k, _, +lo, +hi}:
      +o1 = {Con{La.Op.more{k}, os} : La.Ops()}
      +o2 = La.More(Unit, lo, o1)
      (pos.more(hi, o2, k, pos.more(lo, o1, k, pos.new(k, os))), (in.more(lo, hi, o2, in.all(lo, o1)), in.all(hi, o2)))

def names.used(t: Nn.Trie<Unit>, +os: La.Ops(), +r: List<&2, Nm.Name()>, i: In(t, os), h: Used(r, os)) -> Used(Nm.Keys.names(t, r), os):
  match t i:
    case Nn.Trie.empty{} _:
      h
    case Nn.Trie.node{_, +k, Some{_}, +lo, +hi} Tuple{h0, Tuple{h1, h2}}:
      (h0, names.used(lo, os, Nm.Keys.names(hi, r), h1, names.used(hi, os, r, h2, h)))
    case Nn.Trie.node{_, +k, None{}, +lo, +hi} Tuple{h0, Tuple{h1, h2}}:
      names.used(lo, os, Nm.Keys.names(hi, r), h1, names.used(hi, os, r, h2, h))

# The names that one can find
# ---------------------------

def Names.with(os: La.Ops(), gs: Lb.Labels, ks: List<&2, Nm.Name()>, us: List<&2, Nt.Fn>) -> Nm.Names:
  Nm.Names{La.Run(os), gs, ks, us}

def Find(ks: List<&2, Nm.Name()>, +ns: Nm.Names, +n: U32) -> Maybe<&2, Nm.Name()>:
  B.Labels.find(S.Labels.of(ks, ns), n)

def Names.has(ks: List<&2, Nm.Name()>, +k: Nm.Name()) -> Bool:
  match ks:
    case Nil{}:
      False{}
    case Con{j, rest}:
      Bool.or(Sd.Name.is_eq(j, k), Names.has(rest, k))

# k is one of ks
def Has(+ks: List<&2, Nm.Name()>, +k: Nm.Name()) -> Data:
  {Names.has(ks, k) == True{} : Bool}

def All.has(js: List<&2, Nm.Name()>, +ks: List<&2, Nm.Name()>) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{+k, rest}:
      Gc.And(Has(ks, k), All.has(rest, ks))

def has.more(js: List<&2, Nm.Name()>, +j: Nm.Name(), +ks: List<&2, Nm.Name()>, h: All.has(js, ks)) -> All.has(js, Con{j, ks}):
  match js h:
    case Nil{} _:
      Unit{}
    case Con{+k, +rest} Tuple{h0, h1}:
      ((%Equal.sym(Bool, Names.has(ks, k), True{}, h0) : {Bool.or(Sd.Name.is_eq(j, k), _) == True{} : Bool}; K.or.t(Sd.Name.is_eq(j, k))), has.more(rest, j, ks, h1))

def has.all(ks: List<&2, Nm.Name()>) -> All.has(ks, ks):
  match ks:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      ((%Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Np.name.refl(k)) : {Bool.or(_, Names.has(rest, k)) == True{} : Bool}; {==}), has.more(rest, k, rest, has.all(rest)))

def eq.same(+a: U32, +b: U32, h: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  %Na.from.to(a) : {_ == b : U32}
  %Na.from.to(b) : {U32.from_nat(U32.to_nat(a)) == _ : U32}
  Equal.cong(Nat, U32, n => U32.from_nat(n), U32.to_nat(a), U32.to_nat(b), K.eq.nat(U32.to_nat(a), U32.to_nat(b), (%Na.eq.to(a, b) : {_ == True{} : Bool}; h)))

def eq.refl(+a: U32) -> {U32.is_eq(a, a) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(a, a), Nat.is_eq(U32.to_nat(a), U32.to_nat(a)), Na.eq.to(a, a)) : {_ == True{} : Bool}
  K.eq.refl(U32.to_nat(a))

# j comes first, and then the names whose number the reader gives as r
def find.if(b: Bool, c: Bool, +os: La.Ops(), +few: Ll.Few(La.Run(os)), +j: Nm.Name(), +k: Nm.Name(), pj: Ll.Pos(La.Count(os, j)), pk: Ll.Pos(La.Count(os, k)), -r: Maybe<&2, Nm.Name()>, +h: Bool,
  eb: {U32.is_eq(Ll.Num(os, j), Ll.Num(os, k)) == b : Bool}, ec: {Sd.Name.is_eq(j, k) == c : Bool}, has: {Bool.or(c, h) == True{} : Bool}, ih: {h == True{} : Bool} -> {r == Some{k} : Maybe<&2, Nm.Name()>}) ->
  {Bool.pick(Maybe<&2, Nm.Name()>, b, Some{j}, r) == Some{k} : Maybe<&2, Nm.Name()>}:
  match b c:
    case True{} _:
      Equal.cong(Nm.Name(), Maybe<&2, Nm.Name()>, x => Some{x}, j, k, Ll.number.two(os, j, k, few, pj, pk, eq.same(Ll.Num(os, j), Ll.Num(os, k), eb)))
    case False{} True{}:
      K.ft({r == Some{k} : Maybe<&2, Nm.Name()>}, Equal.trans(Bool, True{}, U32.is_eq(Ll.Num(os, j), Ll.Num(os, k)), False{},
        Equal.sym(Bool, U32.is_eq(Ll.Num(os, j), Ll.Num(os, k)), True{}, (%Equal.sym(Nm.Name(), j, k, Np.name.eq(j, k, ec)) : {U32.is_eq(Ll.Num(os, _), Ll.Num(os, k)) == True{} : Bool}; eq.refl(Ll.Num(os, k)))), eb))
    case False{} False{}:
      ih(has)

def find.is(ks: List<&2, Nm.Name()>, +os: La.Ops(), +few: Ll.Few(La.Run(os)), +gs: Lb.Labels, +all: List<&2, Nm.Name()>, +us: List<&2, Nt.Fn>, +k: Nm.Name(), +pk: Ll.Pos(La.Count(os, k)), used: Used(ks, os), has: Has(ks, k)) ->
  {Find(ks, Names.with(os, gs, all, us), Ll.Num(os, k)) == Some{k} : Maybe<&2, Nm.Name()>}:
  match ks used:
    case Nil{} _:
      K.ff({None{} == Some{k} : Maybe<&2, Nm.Name()>}, has)
    case Con{+j, +rest} Tuple{pj, more}:
      find.if(U32.is_eq(Ll.Num(os, j), Ll.Num(os, k)), Sd.Name.is_eq(j, k), os, few, j, k, pj, pk, Find(rest, Names.with(os, gs, all, us), Ll.Num(os, k)), Names.has(rest, k), {==}, {==}, has,
        h => find.is(rest, os, few, gs, all, us, k, pk, more, h))

def apart(js: List<&2, Nm.Name()>, +os: La.Ops(), +few: Ll.Few(La.Run(os)), +gs: Lb.Labels, +ks: List<&2, Nm.Name()>, +us: List<&2, Nt.Fn>, +used: Used(ks, os), uj: Used(js, os), hj: All.has(js, ks)) ->
  S.Labels.apart(js, S.Labels.of(ks, Names.with(os, gs, ks, us)), Names.with(os, gs, ks, us)):
  match js uj hj:
    case Nil{} _ _:
      Unit{}
    case Con{+k, +rest} Tuple{+pk, u} Tuple{h, more}:
      (find.is(ks, os, few, gs, ks, us, k, pk, used, h), (Ll.number.flat(os, k, few), apart(rest, os, few, gs, ks, us, used, u, more)))

def fine.of(+t: Nn.Trie<Unit>, +gs: Lb.Labels, +us: List<&2, Nt.Fn>, few: Ll.Few(Lb.Labels.more(Unit, t, Lb.Labels.none()))) -> S.Names.fine(Nm.Names{Lb.Labels.more(Unit, t, Lb.Labels.none()), gs, Nm.Keys.names(t, Nil{}), us}):
  +os = La.More(Unit, t, Nil{})
  +ks = Nm.Keys.names(t, Nil{})
  +e = {La.run.more(Unit, t, Nil{}) : {La.Run(os) == Lb.Labels.more(Unit, t, Lb.Labels.none()) : Lb.Labels}}
  +used = names.used(t, os, Nil{}, in.all(t, Nil{}), Unit{})
  %e : S.Names.fine(Nm.Names{_, gs, ks, us})
  apart(ks, os, (%Equal.sym(Lb.Labels, La.Run(os), Lb.Labels.more(Unit, t, Lb.Labels.none()), e) : Ll.Few(_); few), gs, ks, us, used, used, has.all(ks))

def seen(n: Nm.Seen, few: S.Names.few(Nm.Names.of(n))) -> S.Names.fine(Nm.Names.of(n)):
  match n:
    case Nm.Seen{+ls, +gs, +fs}:
      fine.of(ls, Lb.Labels.more(Unit, gs, Lb.Labels.none()), fs, few)

def S.names.fine(p, few):
  seen(Nm.Seen.blocks(Fs.Prog.blocks(p), Nm.Seen{Nm.Keys.all(Nm.Labels.known(), Nn.Trie.empty{}), Nn.Trie.empty{}, Nil{}}), few)
