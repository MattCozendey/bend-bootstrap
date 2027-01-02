# Link: how many functions a program has
# ======================================

import Base
import ../../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../../../Shared/proofs/kit.bend as K
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ./num_order.bend as O
import ./num_sorted.bend as S
import ./num_reg.bend as G
import ./num_edit.bend as E
import ./num_state.bend as St
import ../../../../Shared/proofs/order.bend as Ord
import ../../../../Shared/proofs/split.bend as By

def three(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(Nat.add(c, b), a) : Nat}:
  %Equal.sym(Nat, Nat.add(Nat.add(c, b), a), Nat.add(c, Nat.add(b, a)), K.add.assoc(c, b, a)) : {Nat.add(Nat.add(a, b), c) == _ : Nat}
  %K.add.comm(a, b) : {Nat.add(Nat.add(a, b), c) == Nat.add(c, _) : Nat}
  K.add.comm(Nat.add(a, b), c)

def set.count(g: G.Reg(), +h: Nt.Home, +q: Ob.Obj) -> {Nat.add(St.Count(G.Reg.set(g, h, q)), Lk.Maybe.count(G.Get(g, h))) == Nat.add(St.Count(g), Lk.Obj.count(q)) : Nat}:
  match g:
    case Nil{}:
      %K.add.zero(Lk.Obj.count(q)) : {Nat.add(Nat.add(Lk.Obj.count(q), 0n), 0n) == _ : Nat}
      K.add.zero(Nat.add(Lk.Obj.count(q), 0n))
    case Con{Nb.Part{+i, +o}, +rest}:
      -t2 = Nat.add(St.add.Count(o, rest), Lk.Obj.count(q))
      -t1 = Nat.add(Nat.add(Lk.Obj.count(o), St.Count(G.Reg.set(rest, h, q))), Lk.Maybe.count(G.Get(rest, h)))
      By.cmp(Lk.Home.cmp(h, i), c => {Nat.add(St.Count(Lk.Sorted.set.if(Nb.Part, c, Nb.Part{h, q}, Nb.Part{i, o}, rest, u => G.Reg.set(rest, h, q))), Lk.Maybe.count(G.Its(Lk.Sorted.find.if(Nb.Part, c, Nb.Part{i, o}, u => Lk.Sorted.find(~Nb.Part, ~G.cmp, rest, G.Key(h)))))) == t2 : Nat}, (%K.add.comm(Lk.Obj.count(q), St.add.Count(o, rest)) : {Nat.add(Nat.add(Lk.Obj.count(q), St.add.Count(o, rest)), 0n) == _ : Nat}; K.add.zero(Nat.add(Lk.Obj.count(q), St.add.Count(o, rest)))), three(Lk.Obj.count(q), St.Count(rest), Lk.Obj.count(o)), (%Equal.sym(Nat, t2, Nat.add(Lk.Obj.count(o), Nat.add(St.Count(rest), Lk.Obj.count(q))), K.add.assoc(Lk.Obj.count(o), St.Count(rest), Lk.Obj.count(q))) : {t1 == _ : Nat}; %set.count(rest, h, q) : {t1 == Nat.add(Lk.Obj.count(o), _) : Nat}; K.add.assoc(Lk.Obj.count(o), St.Count(G.Reg.set(rest, h, q)), Lk.Maybe.count(G.Get(rest, h)))))

def cut.count(g: G.Reg(), +h: Nt.Home) -> {Nat.add(St.Count(G.Reg.cut(g, h)), Lk.Maybe.count(G.Get(g, h))) == St.Count(g) : Nat}:
  match g:
    case Nil{}:
      {==}
    case Con{Nb.Part{+i, +o}, +rest}:
      By.cmp(Lk.Home.cmp(h, i), c => {Nat.add(St.Count(Lk.Sorted.cut.if(Nb.Part, c, Nb.Part{i, o}, rest, u => G.Reg.cut(rest, h))), Lk.Maybe.count(G.Its(Lk.Sorted.find.if(Nb.Part, c, Nb.Part{i, o}, u => Lk.Sorted.find(~Nb.Part, ~G.cmp, rest, G.Key(h)))))) == St.add.Count(o, rest) : Nat}, K.add.zero(St.add.Count(o, rest)), K.add.comm(St.Count(rest), Lk.Obj.count(o)), (%cut.count(rest, h) : {Nat.add(Nat.add(Lk.Obj.count(o), St.Count(G.Reg.cut(rest, h))), Lk.Maybe.count(G.Get(rest, h))) == Nat.add(Lk.Obj.count(o), _) : Nat}; K.add.assoc(Lk.Obj.count(o), St.Count(G.Reg.cut(rest, h)), Lk.Maybe.count(G.Get(rest, h)))))

def sub.eq(+a: Nat, +b: Nat, +c: Nat, e: {Nat.add(a, b) == c : Nat}) -> {Nat.sub(c, b) == a : Nat}:
  %e : {Nat.sub(_, b) == a : Nat}
  %K.add.comm(b, a) : {Nat.sub(_, b) == a : Nat}
  K.sub.add(b, a)

# FACT: the other edits are still edits of the program
def fair.put(es: List<&2, Lk.Edit>, +g: G.Reg(), +h: Nt.Home, +p: G.Obj(), +gi: G.Is(g), f: E.Fair(es, g), +q: {E.Edited(es, h) == None{} : E.Edit()}) -> E.Fair(es, G.Reg.put(g, h, p)):
  match es:
    case Nil{}:
      Unit{}
    case Con{Lk.Edit{+i, +o, +r}, +rest}:
      (d, f1) = f
      (old, f2) = f1
      (once, more) = f2
      -t1 = S.At(Ob.Obj, Lk.Home.cmp(i, h), p, G.Get(g, i))
      +ne = {(%Equal.sym(Cmp, Lk.Home.cmp(i, h), Ord.flip(Lk.Home.cmp(h, i)), O.home.flip(h, i)) : K.No(Cmp.is_eq(_)); By.cmp(Lk.Home.cmp(h, i), c => @e2: K.No(Cmp.is_eq(c)) -> K.No(Cmp.is_eq(Ord.flip(c))), e2 => {==}, e2 => e2, e2 => {==})(E.none.l(Cmp.is_eq(Lk.Home.cmp(h, i)), Lk.Edit{i, o, r}, E.Edited(rest, h), q))) : K.No(Cmp.is_eq(Lk.Home.cmp(i, h)))}
      (d, (Equal.trans(G.Obj(), G.Get(G.Reg.put(g, h, p), i), t1, o, G.get.put(p, g, h, i, gi),
             (%old : {t1 == _ : G.Obj()}; E.at.no(Ob.Obj, Lk.Home.cmp(i, h), p, G.Get(g, i), ne))),
           (once, fair.put(rest, g, h, p, gi, more, E.none.r(Cmp.is_eq(Lk.Home.cmp(h, i)), Lk.Edit{i, o, r}, E.Edited(rest, h), q)))))

# FACT: how many functions there are after some edits
def edits.count(es: List<&2, Lk.Edit>, +g: G.Reg(), +n: Nat, +gi: G.Is(g), f: E.Fair(es, g), en: {n == St.Count(g) : Nat}) -> {Lk.Edits.count(es, n) == St.Count(G.Reg.edits(es, g)) : Nat}:
  match es:
    case Nil{}:
      en
    case Con{Lk.Edit{+h, +o, +p}, +rest}:
      (_, f1) = f
      (old, f2) = f1
      (once, more) = f2
      +t1 = G.Reg.put(g, h, p)
      edits.count(rest, t1, Nat.sub(Nat.add(n, Lk.Maybe.count(p)), Lk.Maybe.count(o)), G.put.is(p, g, h, gi), fair.put(rest, g, h, p, gi, more, once),
        sub.eq(St.Count(t1), Lk.Maybe.count(o), Nat.add(n, Lk.Maybe.count(p)),
          (%old : {Nat.add(St.Count(t1), Lk.Maybe.count(_)) == Nat.add(n, Lk.Maybe.count(p)) : Nat};
           %Equal.sym(Nat, n, St.Count(g), en) : {Nat.add(St.Count(t1), Lk.Maybe.count(G.Get(g, h))) == Nat.add(_, Lk.Maybe.count(p)) : Nat};
           {\{Some: q => set.count(g, h, q); \{None: Equal.trans(Nat, Nat.add(St.Count(G.Reg.cut(g, h)), Lk.Maybe.count(G.Get(g, h))), St.Count(g), Nat.add(St.Count(g), 0n), cut.count(g, h), Equal.sym(Nat, Nat.add(St.Count(g), 0n), St.Count(g), K.add.zero(St.Count(g)))); \{}}} : @p2: G.Obj() -> {Nat.add(St.Count(G.Reg.put(g, h, p2)), Lk.Maybe.count(G.Get(g, h))) == Nat.add(St.Count(g), Lk.Maybe.count(p2)) : Nat}}(p))))
