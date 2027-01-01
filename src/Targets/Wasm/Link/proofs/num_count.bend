# Link: how many functions a program has
# ======================================

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../../../Shared/proofs/kit.bend as K
import ../impl.bend as Lk
import ../../../shared/label.bend as Lb
import ../numbers.bend as Nb
import ../../../shared/proofs/home_order.bend as O
import ../../../shared/proofs/label_sorted.bend as S
import ../../../shared/proofs/registry.bend as G
import ./num_edit.bend as E
import ./num_state.bend as St
import ../../../../Shared/proofs/order.bend as Ord
import ../../../shared/parts.bend as Pt
import ../../../shared/backend.bend as Be
import ../../../shared/homes.bend as Hm
import ../../../shared/proofs/turns.bend as Tu

def three(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(Nat.add(c, b), a) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(a, b), c), Nat.add(c, Nat.add(a, b)), Nat.add(Nat.add(c, b), a), K.add.comm(Nat.add(a, b), c),
    Equal.trans(Nat, Nat.add(c, Nat.add(a, b)), Nat.add(c, Nat.add(b, a)), Nat.add(Nat.add(c, b), a), Equal.cong(Nat, Nat, n => Nat.add(c, n), Nat.add(a, b), Nat.add(b, a), K.add.comm(a, b)),
      Equal.sym(Nat, Nat.add(Nat.add(c, b), a), Nat.add(c, Nat.add(b, a)), K.add.assoc(c, b, a))))

# a home more, in place of the one that was there
def set.count.if(c: Cmp, +h: Nt.Home, +q: Ob.Obj, +i: Nt.Home, +o: Ob.Obj, +rest: G.Reg(Ob.Obj), +more: G.Reg(Ob.Obj), ih: {Nat.add(St.Count(more), Lk.Maybe.count(G.Get(Ob.Obj, rest, h))) == Nat.add(St.Count(rest), Lk.Obj.count(q)) : Nat}) ->
  {Nat.add(St.Count(Lb.Sorted.set.if(Nb.Part, c, Pt.Part{h, q}, Pt.Part{i, o}, rest, u => more)), Lk.Maybe.count(G.Its(Ob.Obj, Lb.Sorted.find.if(Nb.Part, c, Pt.Part{i, o}, u => G.Find(Ob.Obj, rest, h))))) ==
    Nat.add(Nat.add(Lk.Obj.count(o), St.Count(rest)), Lk.Obj.count(q)) : Nat}:
  match c:
    case LT{}:
      Equal.trans(Nat, Nat.add(Nat.add(Lk.Obj.count(q), Nat.add(Lk.Obj.count(o), St.Count(rest))), 0n), Nat.add(Lk.Obj.count(q), Nat.add(Lk.Obj.count(o), St.Count(rest))), Nat.add(Nat.add(Lk.Obj.count(o), St.Count(rest)), Lk.Obj.count(q)),
        K.add.zero(Nat.add(Lk.Obj.count(q), Nat.add(Lk.Obj.count(o), St.Count(rest)))), K.add.comm(Lk.Obj.count(q), Nat.add(Lk.Obj.count(o), St.Count(rest))))
    case EQ{}:
      three(Lk.Obj.count(q), St.Count(rest), Lk.Obj.count(o))
    case GT{}:
      Equal.trans(Nat, Nat.add(Nat.add(Lk.Obj.count(o), St.Count(more)), Lk.Maybe.count(G.Get(Ob.Obj, rest, h))), Nat.add(Lk.Obj.count(o), Nat.add(St.Count(more), Lk.Maybe.count(G.Get(Ob.Obj, rest, h)))), Nat.add(Nat.add(Lk.Obj.count(o), St.Count(rest)), Lk.Obj.count(q)),
        K.add.assoc(Lk.Obj.count(o), St.Count(more), Lk.Maybe.count(G.Get(Ob.Obj, rest, h))),
        Equal.trans(Nat, Nat.add(Lk.Obj.count(o), Nat.add(St.Count(more), Lk.Maybe.count(G.Get(Ob.Obj, rest, h)))), Nat.add(Lk.Obj.count(o), Nat.add(St.Count(rest), Lk.Obj.count(q))), Nat.add(Nat.add(Lk.Obj.count(o), St.Count(rest)), Lk.Obj.count(q)),
          Equal.cong(Nat, Nat, n => Nat.add(Lk.Obj.count(o), n), Nat.add(St.Count(more), Lk.Maybe.count(G.Get(Ob.Obj, rest, h))), Nat.add(St.Count(rest), Lk.Obj.count(q)), ih),
          Equal.sym(Nat, Nat.add(Nat.add(Lk.Obj.count(o), St.Count(rest)), Lk.Obj.count(q)), Nat.add(Lk.Obj.count(o), Nat.add(St.Count(rest), Lk.Obj.count(q))), K.add.assoc(Lk.Obj.count(o), St.Count(rest), Lk.Obj.count(q)))))

def set.count(g: G.Reg(Ob.Obj), +h: Nt.Home, +q: Ob.Obj) -> {Nat.add(St.Count(G.Reg.set(Ob.Obj, g, h, q)), Lk.Maybe.count(G.Get(Ob.Obj, g, h))) == Nat.add(St.Count(g), Lk.Obj.count(q)) : Nat}:
  match g:
    case Nil{}:
      Equal.trans(Nat, Nat.add(Nat.add(Lk.Obj.count(q), 0n), 0n), Nat.add(Lk.Obj.count(q), 0n), Lk.Obj.count(q), K.add.zero(Nat.add(Lk.Obj.count(q), 0n)), K.add.zero(Lk.Obj.count(q)))
    case Con{Pt.Part{+i, +o}, +rest}:
      set.count.if(Hm.Home.cmp(h, i), h, q, i, o, rest, G.Reg.set(Ob.Obj, rest, h, q), set.count(rest, h, q))

def cut.count.if(c: Cmp, +h: Nt.Home, +i: Nt.Home, +o: Ob.Obj, +rest: G.Reg(Ob.Obj), +more: G.Reg(Ob.Obj), ih: {Nat.add(St.Count(more), Lk.Maybe.count(G.Get(Ob.Obj, rest, h))) == St.Count(rest) : Nat}) ->
  {Nat.add(St.Count(Lb.Sorted.cut.if(Nb.Part, c, Pt.Part{i, o}, rest, u => more)), Lk.Maybe.count(G.Its(Ob.Obj, Lb.Sorted.find.if(Nb.Part, c, Pt.Part{i, o}, u => G.Find(Ob.Obj, rest, h))))) == Nat.add(Lk.Obj.count(o), St.Count(rest)) : Nat}:
  match c:
    case LT{}:
      K.add.zero(Nat.add(Lk.Obj.count(o), St.Count(rest)))
    case EQ{}:
      K.add.comm(St.Count(rest), Lk.Obj.count(o))
    case GT{}:
      Equal.trans(Nat, Nat.add(Nat.add(Lk.Obj.count(o), St.Count(more)), Lk.Maybe.count(G.Get(Ob.Obj, rest, h))), Nat.add(Lk.Obj.count(o), Nat.add(St.Count(more), Lk.Maybe.count(G.Get(Ob.Obj, rest, h)))), Nat.add(Lk.Obj.count(o), St.Count(rest)),
        K.add.assoc(Lk.Obj.count(o), St.Count(more), Lk.Maybe.count(G.Get(Ob.Obj, rest, h))),
        Equal.cong(Nat, Nat, n => Nat.add(Lk.Obj.count(o), n), Nat.add(St.Count(more), Lk.Maybe.count(G.Get(Ob.Obj, rest, h))), St.Count(rest), ih))

def cut.count(g: G.Reg(Ob.Obj), +h: Nt.Home) -> {Nat.add(St.Count(G.Reg.cut(Ob.Obj, g, h)), Lk.Maybe.count(G.Get(Ob.Obj, g, h))) == St.Count(g) : Nat}:
  match g:
    case Nil{}:
      {==}
    case Con{Pt.Part{+i, +o}, +rest}:
      cut.count.if(Hm.Home.cmp(h, i), h, i, o, rest, G.Reg.cut(Ob.Obj, rest, h), cut.count(rest, h))

# FACT: how many functions there are after one edit
def put.count(p: Maybe<&2, Ob.Obj>, +g: G.Reg(Ob.Obj), +h: Nt.Home) -> {Nat.add(St.Count(G.Reg.put(Ob.Obj, g, h, p)), Lk.Maybe.count(G.Get(Ob.Obj, g, h))) == Nat.add(St.Count(g), Lk.Maybe.count(p)) : Nat}:
  match p:
    case Some{+q}:
      set.count(g, h, q)
    case None{}:
      Equal.trans(Nat, Nat.add(St.Count(G.Reg.cut(Ob.Obj, g, h)), Lk.Maybe.count(G.Get(Ob.Obj, g, h))), St.Count(g), Nat.add(St.Count(g), 0n), cut.count(g, h), Equal.sym(Nat, Nat.add(St.Count(g), 0n), St.Count(g), K.add.zero(St.Count(g))))

def sub.eq(+a: Nat, +b: Nat, +c: Nat, e: {Nat.add(a, b) == c : Nat}) -> {Nat.sub(c, b) == a : Nat}:
  %e : {Nat.sub(_, b) == a : Nat}
  %K.add.comm(b, a) : {Nat.sub(_, b) == a : Nat}
  K.sub.add(b, a)

# Edits of a program that has one edit less to go
# -----------------------------------------------

def flip.not(c: Cmp, e: {Cmp.is_eq(c) == False{} : Bool}) -> {Cmp.is_eq(Ord.flip(c)) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      e
    case GT{}:
      {==}

def eq.flip(+h: Nt.Home, +i: Nt.Home, e: {Cmp.is_eq(Hm.Home.cmp(h, i)) == False{} : Bool}) -> {Cmp.is_eq(Hm.Home.cmp(i, h)) == False{} : Bool}:
  %Equal.sym(Cmp, Hm.Home.cmp(i, h), Ord.flip(Hm.Home.cmp(h, i)), O.home.flip(h, i)) : {Cmp.is_eq(_) == False{} : Bool}
  flip.not(Hm.Home.cmp(h, i), e)

# FACT: the other edits are still edits of the program
def fair.put(es: List<&2, Be.Edit<Ob.Obj>>, +g: G.Reg(Ob.Obj), +h: Nt.Home, +p: Maybe<&2, Ob.Obj>, +gi: G.Is(Ob.Obj, g), f: Tu.Fair(Ob.Obj, es, g), +q: {Tu.Edited(Ob.Obj, es, h) == None{} : Maybe<&2, Be.Edit<Ob.Obj>>}) -> Tu.Fair(Ob.Obj, es, G.Reg.put(Ob.Obj, g, h, p)):
  match es:
    case Nil{}:
      Unit{}
    case Con{Be.Edit{+i, +o, +r}, +rest}:
      (d, f1) = f
      (old, f2) = f1
      (once, more) = f2
      +ne = eq.flip(h, i, Tu.none.l(Ob.Obj, Cmp.is_eq(Hm.Home.cmp(h, i)), Be.Edit{i, o, r}, Tu.Edited(Ob.Obj, rest, h), q))
      (d, (Equal.trans(Maybe<&2, Ob.Obj>, G.Get(Ob.Obj, G.Reg.put(Ob.Obj, g, h, p), i), S.At(Ob.Obj, Hm.Home.cmp(i, h), p, G.Get(Ob.Obj, g, i)), o, G.get.put(Ob.Obj, p, g, h, i, gi),
             Equal.trans(Maybe<&2, Ob.Obj>, S.At(Ob.Obj, Hm.Home.cmp(i, h), p, G.Get(Ob.Obj, g, i)), G.Get(Ob.Obj, g, i), o, G.at.no(Ob.Obj, Hm.Home.cmp(i, h), p, G.Get(Ob.Obj, g, i), ne), old)),
           (once, fair.put(rest, g, h, p, gi, more, Tu.none.r(Ob.Obj, Cmp.is_eq(Hm.Home.cmp(h, i)), Be.Edit{i, o, r}, Tu.Edited(Ob.Obj, rest, h), q)))))

# FACT: how many functions there are after some edits
def edits.count(es: List<&2, Be.Edit<Ob.Obj>>, +g: G.Reg(Ob.Obj), +n: Nat, +gi: G.Is(Ob.Obj, g), f: Tu.Fair(Ob.Obj, es, g), en: {n == St.Count(g) : Nat}) -> {Lk.Edits.count(es, n) == St.Count(G.Reg.edits(Ob.Obj, es, g)) : Nat}:
  match es:
    case Nil{}:
      en
    case Con{Be.Edit{+h, +o, +p}, +rest}:
      (_, f1) = f
      (old, f2) = f1
      (once, more) = f2
      edits.count(rest, G.Reg.put(Ob.Obj, g, h, p), Nat.sub(Nat.add(n, Lk.Maybe.count(p)), Lk.Maybe.count(o)), G.put.is(Ob.Obj, p, g, h, gi), fair.put(rest, g, h, p, gi, more, once),
        sub.eq(St.Count(G.Reg.put(Ob.Obj, g, h, p)), Lk.Maybe.count(o), Nat.add(n, Lk.Maybe.count(p)),
          (%old : {Nat.add(St.Count(G.Reg.put(Ob.Obj, g, h, p)), Lk.Maybe.count(_)) == Nat.add(n, Lk.Maybe.count(p)) : Nat};
           %Equal.sym(Nat, n, St.Count(g), en) : {Nat.add(St.Count(G.Reg.put(Ob.Obj, g, h, p)), Lk.Maybe.count(G.Get(Ob.Obj, g, h))) == Nat.add(_, Lk.Maybe.count(p)) : Nat};
           put.count(p, g, h))))
