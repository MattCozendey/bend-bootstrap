# Link: few labels are not the first with their bits
# ==================================================
#
# A program with n uses of labels has at most n (n - 1) / 2 labels that share the bits of
# their number with another one: a crude bound, enough for the runtime alone.

import Base
import ../../../../Shared/proofs/kit.bend as Kt
import ../../../Names/impl.bend as Nm
import ../../Object/impl.bend as Ob
import ../../Link/impl.bend as Lk
import ../../Link/proofs/num_labels.bend as La
import ./status_code.bend as Sc
import ./status_most.bend as Sm
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/arith.bend as A1

def set.len(~A: Data, ~cmp: A -> A -> Cmp, xs: List<&2, A>, +x: A) -> Kt.Yes(Nat.is_le(Kt.len(A, Lk.Sorted.set(~A, ~cmp, xs, x)), 1n+Kt.len(A, xs))):
  match xs:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      By.cmp(cmp(x, y), c => {Nat.is_le(Kt.len(A, Lk.Sorted.set.if(A, c, x, y, rest, u => Lk.Sorted.set(~A, ~cmp, rest, x))), 1n+(1n+Kt.len(A, rest))) == True{} : Bool}, Kt.le.refl(1n+(1n+Kt.len(A, rest))), Kt.le.succ(1n+Kt.len(A, rest), 1n+Kt.len(A, rest), Kt.le.refl(1n+Kt.len(A, rest))), set.len(~A, ~cmp, rest, x))

def cut.len(~A: Data, ~cmp: A -> A -> Cmp, xs: List<&2, A>, +x: A) -> Kt.Yes(Nat.is_le(Kt.len(A, Lk.Sorted.cut(~A, ~cmp, xs, x)), Kt.len(A, xs))):
  match xs:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      By.cmp(cmp(x, y), c => {Nat.is_le(Kt.len(A, Lk.Sorted.cut.if(A, c, y, rest, u => Lk.Sorted.cut(~A, ~cmp, rest, x))), 1n+Kt.len(A, rest)) == True{} : Bool}, Kt.le.refl(1n+Kt.len(A, rest)), Kt.le.succ(Kt.len(A, rest), Kt.len(A, rest), Kt.le.refl(Kt.len(A, rest))), cut.len(~A, ~cmp, rest, x))

def sets.len(js: La.Names(), +ks: La.Names()) -> Kt.Yes(Nat.is_le(Kt.len(La.Name(), Lk.Names.sets(js, ks)), Nat.add(Kt.len(La.Name(), js), Kt.len(La.Name(), ks)))):
  match js:
    case Nil{}:
      Kt.le.refl(Kt.len(La.Name(), ks))
    case Con{+j, +rest}:
      +t1 = Lk.Names.sets(rest, ks)
      Kt.le.trans(Kt.len(La.Name(), Lk.Sorted.set(~La.Name(), ~Lk.Name.cmp, t1, j)), 1n+Kt.len(La.Name(), t1), 1n+Nat.add(Kt.len(La.Name(), rest), Kt.len(La.Name(), ks)),
        set.len(~La.Name(), ~Lk.Name.cmp, t1, j), sets.len(rest, ks))

def cuts.len(js: La.Names(), +ks: La.Names()) -> Kt.Yes(Nat.is_le(Kt.len(La.Name(), Lk.Names.cuts(js, ks)), Kt.len(La.Name(), ks))):
  match js:
    case Nil{}:
      Kt.le.refl(Kt.len(La.Name(), ks))
    case Con{+j, +rest}:
      +t1 = Lk.Names.cuts(rest, ks)
      Kt.le.trans(Kt.len(La.Name(), Lk.Sorted.cut(~La.Name(), ~Lk.Name.cmp, t1, j)), Kt.len(La.Name(), t1), Kt.len(La.Name(), ks), cut.len(~La.Name(), ~Lk.Name.cmp, t1, j), cuts.len(rest, ks))

# Uses
# ----

def names.len(us: La.Uses()) -> {Kt.len(La.Name(), Lk.Uses.names(us)) == Kt.len(Lk.Use, us) : Nat}:
  match us:
    case Nil{}:
      {==}
    case Con{Lk.Use{_, _}, +rest}:
      %names.len(rest) : {1n+Kt.len(La.Name(), Lk.Uses.names(rest)) == 1n+_ : Nat}
      {==}

def new.len(o: La.Op, +us: La.Uses()) -> Kt.Yes(Nat.is_le(Kt.len(Lk.Use, La.New(o, us)), 1n+Kt.len(Lk.Use, us))):
  match o:
    case La.Op.more{+k}:
      set.len(~Lk.Use, ~Lk.Use.cmp, us, Lk.Use.more(Lk.Sorted.find(~Lk.Use, ~Lk.Use.cmp, us, Lk.Use{k, 0n}), k))
    case La.Op.less{+k}:
      +t1 = Kt.le.succ(Kt.len(Lk.Use, Lk.Sorted.cut(~Lk.Use, ~Lk.Use.cmp, us, Lk.Use{k, 0n})), Kt.len(Lk.Use, us), cut.len(~Lk.Use, ~Lk.Use.cmp, us, Lk.Use{k, 0n}))
      {\{Some: \{Lk.Use: _ => \{Succ: \{Succ: c => set.len(~Lk.Use, ~Lk.Use.cmp, us, Lk.Use{k, 1n+c}); \{Zero: t1; \{}}}; \{Zero: t1; \{}}}; \{}}; \{None: t1; \{}}} : @u2: Maybe<&2, Lk.Use> -> Kt.Yes(Nat.is_le(Kt.len(Lk.Use, Lk.Uses.less.if(u2, us, k)), 1n+Kt.len(Lk.Use, us)))}(Lk.Sorted.find(~Lk.Use, ~Lk.Use.cmp, us, Lk.Use{k, 0n}))

# n operations give at most n labels with the bits c
def at.len(os: La.Ops(), +c: U32) -> Kt.Yes(Nat.is_le(Kt.len(Lk.Use, Lk.Labels.at(La.Run(os), c)), Kt.len(La.Op, os))):
  match os:
    case Nil{}:
      {==}
    case Con{+o, +rest}:
      +t1 = Lk.Labels.at(La.Run(rest), c)
      %Equal.sym(La.Uses(), Lk.Labels.at(La.Do(o, La.Run(rest)), c), La.At(La.Near(o, c), o, t1), La.at.do(o, La.Run(rest), c)) : Kt.Yes(Nat.is_le(Kt.len(Lk.Use, _), 1n+Kt.len(La.Op, rest)))
      By.bool(La.Near(o, c), b => Kt.Yes(Nat.is_le(Kt.len(Lk.Use, La.At(b, o, t1)), 1n+Kt.len(La.Op, rest))), Kt.le.trans(Kt.len(Lk.Use, La.New(o, t1)), 1n+Kt.len(Lk.Use, t1), 1n+Kt.len(La.Op, rest), new.len(o, t1), at.len(rest, c)), Kt.le.succ(Kt.len(Lk.Use, t1), Kt.len(La.Op, rest), at.len(rest, c)))

# 0 + 1 + .. + (n - 1)
def Tri(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n++p:
      Nat.add(p, Tri(p))

def tri.mono(a: Nat, b: Nat, +h: Kt.Yes(Nat.is_le(a, b))) -> Kt.Yes(Nat.is_le(Tri(a), Tri(b))):
  match a b:
    case 0n +d:
      Kt.le.of_zero(Tri(d))
    case 1n++p 0n:
      Kt.ff(Kt.Yes(Nat.is_le(Tri(1n+p), 0n)), h)
    case 1n++p 1n++q:
      Kt.both.le(p, Tri(p), q, Tri(q), h, tri.mono(p, q, h))

# FACT: how many labels are not the first with their bits
def others.len(os: La.Ops()) -> Kt.Yes(Nat.is_le(Kt.len(La.Name(), Lk.Labels.others(La.Run(os))), Tri(Kt.len(La.Op, os)))):
  match os:
    case Nil{}:
      {==}
    case Con{+o, +rest}:
      +ls = La.Run(rest)
      +us = La.at.Cell(ls, o)
      +t2 = Lk.Uses.rest(La.New(o, us))
      +t1 = Lk.Names.cuts(Lk.Uses.rest(us), Lk.Labels.others(ls))
      +n = Kt.len(La.Op, rest)
      %Equal.sym(La.Names(), Lk.Labels.others(La.Do(o, ls)), La.Rest(o, ls), La.others.do(o, ls)) : Kt.Yes(Nat.is_le(Kt.len(La.Name(), _), Nat.add(n, Tri(n))))
      Kt.le.trans(Kt.len(La.Name(), La.Rest(o, ls)), Nat.add(Kt.len(La.Name(), t2), Kt.len(La.Name(), t1)), Nat.add(n, Tri(n)),
        sets.len(t2, t1),
        Kt.both.le(Kt.len(La.Name(), t2), Kt.len(La.Name(), t1), n, Tri(n), {\{Nil: h2 => Kt.le.of_zero(n); \{Con: _ => +rest2 => h2 => (%Equal.sym(Nat, Kt.len(La.Name(), Lk.Uses.names(rest2)), Kt.len(Lk.Use, rest2), names.len(rest2)) : Kt.Yes(Nat.is_le(_, n)); h2); \{}}} : @us2: La.Uses() -> @h2: Kt.Yes(Nat.is_le(Kt.len(Lk.Use, us2), 1n+n)) -> Kt.Yes(Nat.is_le(Kt.len(La.Name(), Lk.Uses.rest(us2)), n))}(La.New(o, us), Kt.le.trans(Kt.len(Lk.Use, La.New(o, us)), 1n+Kt.len(Lk.Use, us), 1n+n, new.len(o, us), at.len(rest, La.Cell(La.Op.name(o))))), Kt.le.trans(Kt.len(La.Name(), t1), Kt.len(La.Name(), Lk.Labels.others(ls)), Tri(n), cuts.len(Lk.Uses.rest(us), Lk.Labels.others(ls)), others.len(rest))))

# one operation for each name of a table
def ops.len(t: Nm.Trie<Ob.Place>, +r: La.Ops()) -> {Kt.len(La.Op, La.More(t, r)) == Nat.add(Sc.Trie.count(Ob.Place, t), Kt.len(La.Op, r)) : Nat}:
  match t:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{_, +k, _, +lo, +hi}:
      +t1 = La.More(lo, Con{La.Op.more{k}, r})
      +a = Sc.Trie.count(Ob.Place, lo)
      +b = Sc.Trie.count(Ob.Place, hi)
      +c = Kt.len(La.Op, r)
      -t2 = Nat.add(Nat.add(a, b), c)
      Equal.trans(Nat, Kt.len(La.Op, La.More(hi, t1)), Nat.add(b, Kt.len(La.Op, t1)), 1n+t2, ops.len(hi, t1),
        (%Equal.sym(Nat, Kt.len(La.Op, t1), Nat.add(a, 1n+c), ops.len(lo, Con{La.Op.more{k}, r})) : {Nat.add(b, _) == 1n+t2 : Nat};
         (%A1.add.turn(a, b, 1n+c) : {_ == 1n+t2 : Nat}; Kt.add.succ(Nat.add(a, b), c))))
