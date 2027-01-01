# Link: few labels are not the first with their bits
# ==================================================
#
# A program with n uses of labels has at most n (n - 1) / 2 labels that share the bits of
# their number with another one: a crude bound, enough for the runtime alone.

import Base
import ../../../../Shared/proofs/kit.bend as Kt
import ../../../../Compiler/Names/impl.bend as Nm
import ../../Object/impl.bend as Ob
import ../../Link/impl.bend as Lk
import ../../../shared/label.bend as Lb
import ../../../shared/proofs/label_cells.bend as La
import ../../../../Compiler/Build/proofs/kit.bend as K
import ./status_code.bend as Sc
import ./status_most.bend as Sm

def Len(-A: Data, xs: List<&2, A>) -> Nat:
  List.length(&2, A, xs)

# Sorted lists
# ------------

def set.if(-A: Data, c: Cmp, +x: A, +y: A, +rest: List<&2, A>, +more: List<&2, A>, h: {Nat.is_le(Len(A, more), 1n+Len(A, rest)) == True{} : Bool}) -> {Nat.is_le(Len(A, Lb.Sorted.set.if(A, c, x, y, rest, u => more)), 1n+(1n+Len(A, rest))) == True{} : Bool}:
  match c:
    case LT{}:
      Kt.le.refl(1n+(1n+Len(A, rest)))
    case EQ{}:
      Kt.le.succ(1n+Len(A, rest), 1n+Len(A, rest), Kt.le.refl(1n+Len(A, rest)))
    case GT{}:
      h

def set.len(~A: Data, ~cmp: A -> A -> Cmp, xs: List<&2, A>, +x: A) -> {Nat.is_le(Len(A, Lb.Sorted.set(~A, ~cmp, xs, x)), 1n+Len(A, xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      set.if(A, cmp(x, y), x, y, rest, Lb.Sorted.set(~A, ~cmp, rest, x), set.len(~A, ~cmp, rest, x))

def cut.if(-A: Data, c: Cmp, +y: A, +rest: List<&2, A>, +more: List<&2, A>, h: {Nat.is_le(Len(A, more), Len(A, rest)) == True{} : Bool}) -> {Nat.is_le(Len(A, Lb.Sorted.cut.if(A, c, y, rest, u => more)), 1n+Len(A, rest)) == True{} : Bool}:
  match c:
    case LT{}:
      Kt.le.refl(1n+Len(A, rest))
    case EQ{}:
      Kt.le.succ(Len(A, rest), Len(A, rest), Kt.le.refl(Len(A, rest)))
    case GT{}:
      h

def cut.len(~A: Data, ~cmp: A -> A -> Cmp, xs: List<&2, A>, +x: A) -> {Nat.is_le(Len(A, Lb.Sorted.cut(~A, ~cmp, xs, x)), Len(A, xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      cut.if(A, cmp(x, y), y, rest, Lb.Sorted.cut(~A, ~cmp, rest, x), cut.len(~A, ~cmp, rest, x))

def sets.len(js: La.Names(), +ks: La.Names()) -> {Nat.is_le(Len(La.Name(), Lb.Names.sets(js, ks)), Nat.add(Len(La.Name(), js), Len(La.Name(), ks))) == True{} : Bool}:
  match js:
    case Nil{}:
      Kt.le.refl(Len(La.Name(), ks))
    case Con{+j, +rest}:
      Kt.le.trans(Len(La.Name(), Lb.Sorted.set(~La.Name(), ~Lb.Name.cmp, Lb.Names.sets(rest, ks), j)), 1n+Len(La.Name(), Lb.Names.sets(rest, ks)), 1n+Nat.add(Len(La.Name(), rest), Len(La.Name(), ks)),
        set.len(~La.Name(), ~Lb.Name.cmp, Lb.Names.sets(rest, ks), j), sets.len(rest, ks))

def cuts.len(js: La.Names(), +ks: La.Names()) -> {Nat.is_le(Len(La.Name(), Lb.Names.cuts(js, ks)), Len(La.Name(), ks)) == True{} : Bool}:
  match js:
    case Nil{}:
      Kt.le.refl(Len(La.Name(), ks))
    case Con{+j, +rest}:
      Kt.le.trans(Len(La.Name(), Lb.Sorted.cut(~La.Name(), ~Lb.Name.cmp, Lb.Names.cuts(rest, ks), j)), Len(La.Name(), Lb.Names.cuts(rest, ks)), Len(La.Name(), ks), cut.len(~La.Name(), ~Lb.Name.cmp, Lb.Names.cuts(rest, ks), j), cuts.len(rest, ks))

# Uses
# ----

def names.len(us: La.Uses()) -> {Len(La.Name(), Lb.Uses.names(us)) == Len(Lb.Use, us) : Nat}:
  match us:
    case Nil{}:
      {==}
    case Con{Lb.Use{_, _}, +rest}:
      Equal.cong(Nat, Nat, x => 1n+x, Len(La.Name(), Lb.Uses.names(rest)), Len(Lb.Use, rest), names.len(rest))

# those after the first one
def rest.len(us: La.Uses(), +n: Nat, h: {Nat.is_le(Len(Lb.Use, us), 1n+n) == True{} : Bool}) -> {Nat.is_le(Len(La.Name(), Lb.Uses.rest(us)), n) == True{} : Bool}:
  match us:
    case Nil{}:
      Kt.le.of_zero(n)
    case Con{_, +rest}:
      %Equal.sym(Nat, Len(La.Name(), Lb.Uses.names(rest)), Len(Lb.Use, rest), names.len(rest)) : {Nat.is_le(_, n) == True{} : Bool}
      h

def less.len(u: Maybe<&2, Lb.Use>, +us: La.Uses(), +k: La.Name()) -> {Nat.is_le(Len(Lb.Use, Lb.Uses.less.if(u, us, k)), 1n+Len(Lb.Use, us)) == True{} : Bool}:
  match u:
    case Some{Lb.Use{_, 1n+(1n++c)}}:
      set.len(~Lb.Use, ~Lb.Use.cmp, us, Lb.Use{k, 1n+c})
    case Some{Lb.Use{_, 1n+0n}}:
      Kt.le.succ(Len(Lb.Use, Lb.Sorted.cut(~Lb.Use, ~Lb.Use.cmp, us, Lb.Use{k, 0n})), Len(Lb.Use, us), cut.len(~Lb.Use, ~Lb.Use.cmp, us, Lb.Use{k, 0n}))
    case Some{Lb.Use{_, 0n}}:
      Kt.le.succ(Len(Lb.Use, Lb.Sorted.cut(~Lb.Use, ~Lb.Use.cmp, us, Lb.Use{k, 0n})), Len(Lb.Use, us), cut.len(~Lb.Use, ~Lb.Use.cmp, us, Lb.Use{k, 0n}))
    case None{}:
      Kt.le.succ(Len(Lb.Use, Lb.Sorted.cut(~Lb.Use, ~Lb.Use.cmp, us, Lb.Use{k, 0n})), Len(Lb.Use, us), cut.len(~Lb.Use, ~Lb.Use.cmp, us, Lb.Use{k, 0n}))

def new.len(o: La.Op, +us: La.Uses()) -> {Nat.is_le(Len(Lb.Use, La.New(o, us)), 1n+Len(Lb.Use, us)) == True{} : Bool}:
  match o:
    case La.Op.more{+k}:
      set.len(~Lb.Use, ~Lb.Use.cmp, us, Lb.Use.more(Lb.Sorted.find(~Lb.Use, ~Lb.Use.cmp, us, Lb.Use{k, 0n}), k))
    case La.Op.less{+k}:
      less.len(Lb.Sorted.find(~Lb.Use, ~Lb.Use.cmp, us, Lb.Use{k, 0n}), us, k)

# Labels
# ------

def near.len(b: Bool, +o: La.Op, +us: La.Uses(), +n: Nat, h: {Nat.is_le(Len(Lb.Use, us), n) == True{} : Bool}) -> {Nat.is_le(Len(Lb.Use, La.At(b, o, us)), 1n+n) == True{} : Bool}:
  match b:
    case True{}:
      Kt.le.trans(Len(Lb.Use, La.New(o, us)), 1n+Len(Lb.Use, us), 1n+n, new.len(o, us), h)
    case False{}:
      Kt.le.succ(Len(Lb.Use, us), n, h)

# n operations give at most n labels with the bits c
def at.len(os: La.Ops(), +c: U32) -> {Nat.is_le(Len(Lb.Use, Lb.Labels.at(La.Run(os), c)), Len(La.Op, os)) == True{} : Bool}:
  match os:
    case Nil{}:
      {==}
    case Con{+o, +rest}:
      %Equal.sym(La.Uses(), Lb.Labels.at(La.Do(o, La.Run(rest)), c), La.At(La.Near(o, c), o, Lb.Labels.at(La.Run(rest), c)), La.at.do(o, La.Run(rest), c)) : {Nat.is_le(Len(Lb.Use, _), 1n+Len(La.Op, rest)) == True{} : Bool}
      near.len(La.Near(o, c), o, Lb.Labels.at(La.Run(rest), c), Len(La.Op, rest), at.len(rest, c))

# 0 + 1 + .. + (n - 1)
def Tri(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n++p:
      Nat.add(p, Tri(p))

def tri.mono(a: Nat, b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(Tri(a), Tri(b)) == True{} : Bool}:
  match a b:
    case 0n +d:
      Kt.le.of_zero(Tri(d))
    case 1n++p 0n:
      K.ff({Nat.is_le(Tri(1n+p), 0n) == True{} : Bool}, h)
    case 1n++p 1n++q:
      Sm.le.two(p, q, Tri(p), Tri(q), h, tri.mono(p, q, h))

# FACT: how many labels are not the first with their bits
def others.len(os: La.Ops()) -> {Nat.is_le(Len(La.Name(), Lb.Labels.others(La.Run(os))), Tri(Len(La.Op, os))) == True{} : Bool}:
  match os:
    case Nil{}:
      {==}
    case Con{+o, +rest}:
      +ls = La.Run(rest)
      +us = Lb.Labels.at(ls, La.Cell(La.Op.name(o)))
      +n = Len(La.Op, rest)
      %Equal.sym(La.Names(), Lb.Labels.others(La.Do(o, ls)), La.Rest(o, ls), La.others.do(o, ls)) : {Nat.is_le(Len(La.Name(), _), Nat.add(n, Tri(n))) == True{} : Bool}
      Kt.le.trans(Len(La.Name(), La.Rest(o, ls)), Nat.add(Len(La.Name(), Lb.Uses.rest(La.New(o, us))), Len(La.Name(), Lb.Names.cuts(Lb.Uses.rest(us), Lb.Labels.others(ls)))), Nat.add(n, Tri(n)),
        sets.len(Lb.Uses.rest(La.New(o, us)), Lb.Names.cuts(Lb.Uses.rest(us), Lb.Labels.others(ls))),
        Sm.le.two(Len(La.Name(), Lb.Uses.rest(La.New(o, us))), n, Len(La.Name(), Lb.Names.cuts(Lb.Uses.rest(us), Lb.Labels.others(ls))), Tri(n),
          rest.len(La.New(o, us), n, Kt.le.trans(Len(Lb.Use, La.New(o, us)), 1n+Len(Lb.Use, us), 1n+n, new.len(o, us), at.len(rest, La.Cell(La.Op.name(o))))),
          Kt.le.trans(Len(La.Name(), Lb.Names.cuts(Lb.Uses.rest(us), Lb.Labels.others(ls))), Len(La.Name(), Lb.Labels.others(ls)), Tri(n), cuts.len(Lb.Uses.rest(us), Lb.Labels.others(ls)), others.len(rest))))

# one operation for each name of a table
def ops.len(t: Nm.Trie<Ob.Place>, +r: La.Ops()) -> {Len(La.Op, La.More(Ob.Place, t, r)) == Nat.add(Sc.Trie.count(Ob.Place, t), Len(La.Op, r)) : Nat}:
  match t:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{_, +k, _, +lo, +hi}:
      +a = Sc.Trie.count(Ob.Place, lo)
      +b = Sc.Trie.count(Ob.Place, hi)
      +c = Len(La.Op, r)
      Equal.trans(Nat, Len(La.Op, La.More(Ob.Place, hi, La.More(Ob.Place, lo, Con{La.Op.more{k}, r}))), Nat.add(b, Len(La.Op, La.More(Ob.Place, lo, Con{La.Op.more{k}, r}))), 1n+Nat.add(Nat.add(a, b), c), ops.len(hi, La.More(Ob.Place, lo, Con{La.Op.more{k}, r})),
        (%Equal.sym(Nat, Len(La.Op, La.More(Ob.Place, lo, Con{La.Op.more{k}, r})), Nat.add(a, 1n+c), ops.len(lo, Con{La.Op.more{k}, r})) : {Nat.add(b, _) == 1n+Nat.add(Nat.add(a, b), c) : Nat};
         Equal.trans(Nat, Nat.add(b, Nat.add(a, 1n+c)), Nat.add(Nat.add(a, b), 1n+c), 1n+Nat.add(Nat.add(a, b), c), Sc.swap(a, b, 1n+c), Kt.add.succ(Nat.add(a, b), c))))

# FACT: the same for the labels of one table with at most n names
def table.others(+t: Nm.Trie<Ob.Place>, +n: Nat, h: {Nat.is_le(Sc.Trie.count(Ob.Place, t), n) == True{} : Bool}) -> {Nat.is_le(Len(La.Name(), Lb.Labels.others(Lb.Labels.more(Ob.Place, t, Lb.Labels.none()))), Tri(n)) == True{} : Bool}:
  %La.run.more(Ob.Place, t, Nil{}) : {Nat.is_le(Len(La.Name(), Lb.Labels.others(_)), Tri(n)) == True{} : Bool}
  Kt.le.trans(Len(La.Name(), Lb.Labels.others(La.Run(La.More(Ob.Place, t, Nil{})))), Tri(Len(La.Op, La.More(Ob.Place, t, Nil{}))), Tri(n), others.len(La.More(Ob.Place, t, Nil{})),
    tri.mono(Len(La.Op, La.More(Ob.Place, t, Nil{})), n, (%Equal.sym(Nat, Len(La.Op, La.More(Ob.Place, t, Nil{})), Nat.add(Sc.Trie.count(Ob.Place, t), 0n), ops.len(t, Nil{})) : {Nat.is_le(_, n) == True{} : Bool};
      %Equal.sym(Nat, Nat.add(Sc.Trie.count(Ob.Place, t), 0n), Sc.Trie.count(Ob.Place, t), Kt.add.zero(Sc.Trie.count(Ob.Place, t))) : {Nat.is_le(_, n) == True{} : Bool}; h)))
