# selection: what a read or write of an array gives is a term
# ==========================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../../Shared/shared.bend as Sd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
import ./walk_val.bend as W
import ./walk_flow.bend as Wf
import ./walk_wrong.bend as Wr
import ./join_env.bend as E
import ./join_walk.bend as Wk
import ./terms.bend as Te

def at.Yes(-x: Fl.Val, q: {None{} == Some{x} : E.Mv()}) -> K.Yes(Fl.Val.is_term(x)):
  E.none.at(K.Yes(Fl.Val.is_term(x)), x, q)

def pick(c: Bool, +a: E.Mv(), +b: E.Mv(), +x: Fl.Val, q: {Fl.Pick.val(c, a, b) == Some{x} : E.Mv()}, f: {a == Some{x} : E.Mv()} -> K.Yes(Fl.Val.is_term(x)), g: {b == Some{x} : E.Mv()} -> K.Yes(Fl.Val.is_term(x))) -> K.Yes(Fl.Val.is_term(x)):
  match c:
    case True{}:
      f(q)
    case False{}:
      g(q)

# LAW: an element is a term
def look(v: Fl.Val, +n: Nat, +i: Nat, +x: Fl.Val, +q: {Fl.Val.look(v, n, i) == Some{x} : E.Mv()}) -> K.Yes(Fl.Val.is_term(x)):
  match v:
    case Fl.Val.ctor{+k, Fl.Val.con{+e, Fl.Val.nil{}}}:
      Wk.three({k == Sl.Name.leaf() : List<&2, Word(8n)>}, K.Yes(Fl.Val.is_data(e)), {e == x : Fl.Val}, K.Yes(Fl.Val.is_term(x)), Wk.leaf.is(k, e, n, i, x, q), ek => de => ex => (%ex : K.Yes(Fl.Val.is_term(_)); {\{Fl.Val.lab: _ => d2 => {==}; \{Fl.Val.rfl: d2 => {==}; \{Fl.Val.tup: _ => _ => _ => d2 => {==}; \{Fl.Val.ctor: _ => _ => d2 => {==}; \{Fl.Val.nat: _ => d2 => {==}; \{Fl.Val.u32: _ => d2 => {==}; \{Fl.Val.word: _ => _ => d2 => {==}; \{Fl.Val.opq: d2 => {==}; \{Fl.Val.fun: _ => _ => d2 => {==}; \{Fl.Val.exp: _ => _ => d2 => {==}; \{Fl.Val.nil: d2 => d2; \{Fl.Val.con: _ => _ => d2 => d2; \{Fl.Val.odd: _ => d2 => d2; \{}}}}}}}}}}}}}} : @v2: Fl.Val -> @d2: K.Yes(Fl.Val.is_data(v2)) -> K.Yes(Fl.Val.is_term(v2))}(e, de)))
    case Fl.Val.ctor{+k, Fl.Val.con{+a, Fl.Val.con{+b, Fl.Val.nil{}}}}:
      +t2 = Fl.Val.look(b, Nt.Nat.half(n), Nat.sub(i, Nt.Nat.half(n)))
      +t1 = Fl.Pick.val(Nat.is_lt(i, Nt.Nat.half(n)), Fl.Val.look(a, Nt.Nat.half(n), i), t2)
      pick(Nat.is_lt(i, Nt.Nat.half(n)), Fl.Val.look(a, Nt.Nat.half(n), i), t2, x, K.p2.snd({k == Sl.Name.node() : List<&2, Word(8n)>}, {t1 == Some{x} : E.Mv()}, Wk.node.is(k, t1, n, x, q)),
        p => look(a, Nt.Nat.half(n), i, x, p), p => look(b, Nt.Nat.half(n), Nat.sub(i, Nt.Nat.half(n)), x, p))
    case Fl.Val.lab{_}:
      at.Yes(x, q)
    case Fl.Val.rfl{}:
      at.Yes(x, q)
    case Fl.Val.opq{}:
      at.Yes(x, q)
    case Fl.Val.tup{_, _, _}:
      at.Yes(x, q)
    case Fl.Val.nat{_}:
      at.Yes(x, q)
    case Fl.Val.u32{_}:
      at.Yes(x, q)
    case Fl.Val.word{_, _}:
      at.Yes(x, q)
    case Fl.Val.odd{_}:
      at.Yes(x, q)
    case Fl.Val.fun{_, _}:
      at.Yes(x, q)
    case Fl.Val.exp{_, _}:
      at.Yes(x, q)
    case Fl.Val.nil{}:
      at.Yes(x, q)
    case Fl.Val.con{_, _}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.lab{_}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.rfl{}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.opq{}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.tup{_, _, _}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.ctor{_, _}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.nat{_}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.u32{_}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.word{_, _}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.odd{_}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.fun{_, _}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.exp{_, _}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.nil{}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.con{_, Fl.Val.lab{_}}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.con{_, Fl.Val.rfl{}}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.con{_, Fl.Val.opq{}}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.con{_, Fl.Val.tup{_, _, _}}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.con{_, Fl.Val.ctor{_, _}}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.con{_, Fl.Val.nat{_}}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.con{_, Fl.Val.u32{_}}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.con{_, Fl.Val.word{_, _}}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.con{_, Fl.Val.odd{_}}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.con{_, Fl.Val.fun{_, _}}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.con{_, Fl.Val.exp{_, _}}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.con{_, Fl.Val.con{_, Fl.Val.lab{_}}}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.con{_, Fl.Val.con{_, Fl.Val.rfl{}}}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.con{_, Fl.Val.con{_, Fl.Val.opq{}}}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.con{_, Fl.Val.con{_, Fl.Val.tup{_, _, _}}}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.con{_, Fl.Val.con{_, Fl.Val.ctor{_, _}}}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.con{_, Fl.Val.con{_, Fl.Val.nat{_}}}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.con{_, Fl.Val.con{_, Fl.Val.u32{_}}}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.con{_, Fl.Val.con{_, Fl.Val.word{_, _}}}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.con{_, Fl.Val.con{_, Fl.Val.odd{_}}}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.con{_, Fl.Val.con{_, Fl.Val.fun{_, _}}}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.con{_, Fl.Val.con{_, Fl.Val.exp{_, _}}}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.con{_, Fl.Val.con{_, Fl.Val.con{_, _}}}}:
      at.Yes(x, q)

def right(m: E.Mv(), +a: Fl.Val, +x: Fl.Val, q: {Maybe.map(&2, Fl.Val, Fl.Val, b1 => Fl.Node.val(a, b1), m) == Some{x} : E.Mv()}) -> K.Yes(Fl.Val.is_term(x)):
  match m:
    case Some{+y}:
      %K.some.inj(Fl.Val, Fl.Node.val(a, y), x, q) : K.Yes(Fl.Val.is_term(_))
      {==}
    case None{}:
      at.Yes(x, q)

# LAW: an array with a new element is a term
def write(v: Fl.Val, +n: Nat, +i: Nat, +w: Fl.Val, +x: Fl.Val, +q: {Fl.Val.write(v, n, i, w) == Some{x} : E.Mv()}) -> K.Yes(Fl.Val.is_term(x)):
  match v:
    case Fl.Val.ctor{+k, Fl.Val.con{+e, Fl.Val.nil{}}}:
      %Wk.leaf.put(k, e, n, i, w, x, q) : K.Yes(Fl.Val.is_term(_))
      {==}
    case Fl.Val.ctor{+k, Fl.Val.con{+a, Fl.Val.con{+b, Fl.Val.nil{}}}}:
      +t1 = Fl.Val.write(b, Nt.Nat.half(n), Nat.sub(i, Nt.Nat.half(n)), w)
      pick(Nat.is_lt(i, Nt.Nat.half(n)), Maybe.map(&2, Fl.Val, Fl.Val, a1 => Fl.Node.val(a1, b), Fl.Val.write(a, Nt.Nat.half(n), i, w)), Maybe.map(&2, Fl.Val, Fl.Val, b1 => Fl.Node.val(a, b1), t1), x,
        K.p2.snd({k == Sl.Name.node() : List<&2, Word(8n)>}, {Te.val.half(i, n, b, a, w) == Some{x} : E.Mv()}, Wk.node.is(k, Te.val.half(i, n, b, a, w), n, x, q)), p => {\{Some: y => q2 => (%K.some.inj(Fl.Val, Fl.Node.val(y, b), x, q2) : K.Yes(Fl.Val.is_term(_)); {==}); \{None: q2 => at.Yes(x, q2); \{}}} : @m2: E.Mv() -> @q2: {Maybe.map(&2, Fl.Val, Fl.Val, a12 => Fl.Node.val(a12, b), m2) == Some{x} : E.Mv()} -> K.Yes(Fl.Val.is_term(x))}(Fl.Val.write(a, Nt.Nat.half(n), i, w), p), p => right(t1, a, x, p))
    case Fl.Val.lab{_}:
      at.Yes(x, q)
    case Fl.Val.rfl{}:
      at.Yes(x, q)
    case Fl.Val.opq{}:
      at.Yes(x, q)
    case Fl.Val.tup{_, _, _}:
      at.Yes(x, q)
    case Fl.Val.nat{_}:
      at.Yes(x, q)
    case Fl.Val.u32{_}:
      at.Yes(x, q)
    case Fl.Val.word{_, _}:
      at.Yes(x, q)
    case Fl.Val.odd{_}:
      at.Yes(x, q)
    case Fl.Val.fun{_, _}:
      at.Yes(x, q)
    case Fl.Val.exp{_, _}:
      at.Yes(x, q)
    case Fl.Val.nil{}:
      at.Yes(x, q)
    case Fl.Val.con{_, _}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.lab{_}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.rfl{}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.opq{}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.tup{_, _, _}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.ctor{_, _}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.nat{_}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.u32{_}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.word{_, _}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.odd{_}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.fun{_, _}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.exp{_, _}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.nil{}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.con{_, Fl.Val.lab{_}}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.con{_, Fl.Val.rfl{}}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.con{_, Fl.Val.opq{}}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.con{_, Fl.Val.tup{_, _, _}}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.con{_, Fl.Val.ctor{_, _}}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.con{_, Fl.Val.nat{_}}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.con{_, Fl.Val.u32{_}}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.con{_, Fl.Val.word{_, _}}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.con{_, Fl.Val.odd{_}}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.con{_, Fl.Val.fun{_, _}}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.con{_, Fl.Val.exp{_, _}}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.con{_, Fl.Val.con{_, Fl.Val.lab{_}}}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.con{_, Fl.Val.con{_, Fl.Val.rfl{}}}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.con{_, Fl.Val.con{_, Fl.Val.opq{}}}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.con{_, Fl.Val.con{_, Fl.Val.tup{_, _, _}}}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.con{_, Fl.Val.con{_, Fl.Val.ctor{_, _}}}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.con{_, Fl.Val.con{_, Fl.Val.nat{_}}}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.con{_, Fl.Val.con{_, Fl.Val.u32{_}}}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.con{_, Fl.Val.con{_, Fl.Val.word{_, _}}}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.con{_, Fl.Val.con{_, Fl.Val.odd{_}}}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.con{_, Fl.Val.con{_, Fl.Val.fun{_, _}}}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.con{_, Fl.Val.con{_, Fl.Val.exp{_, _}}}}:
      at.Yes(x, q)
    case Fl.Val.ctor{_, Fl.Val.con{_, Fl.Val.con{_, Fl.Val.con{_, _}}}}:
      at.Yes(x, q)
