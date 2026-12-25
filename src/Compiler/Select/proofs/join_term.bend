# selection: what a read or write of an array gives is a term
# ==========================================================

import Base
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/numop.bend as Q
import ../../shared/wasm/sums.bend as U
import ../../shared/wasm/host.bend as Ho
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../../Shared/shared.bend as Sd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_lin.bend as L
import ./walk_val.bend as W
import ./walk_flow.bend as Wf
import ./walk_wrong.bend as Wr
import ./join_env.bend as E

import ./join_walk.bend as Wk

def pick(c: Bool, +a: E.Mv(), +b: E.Mv(), +x: Fl.Val, q: {Fl.Pick.val(c, a, b) == Some{x} : E.Mv()}, f: {a == Some{x} : E.Mv()} -> E.T(Fl.Val.is_term(x)), g: {b == Some{x} : E.Mv()} -> E.T(Fl.Val.is_term(x))) -> E.T(Fl.Val.is_term(x)):
  match c:
    case True{}:
      f(q)
    case False{}:
      g(q)

def data.term(v: Fl.Val, d: E.T(Fl.Val.is_data(v))) -> E.T(Fl.Val.is_term(v)):
  match v:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      d
    case Fl.Val.con{_, _}:
      d
    case Fl.Val.odd{_}:
      d

def one(+e: Fl.Val, +x: Fl.Val, d: E.T(Fl.Val.is_data(e)), q: {e == x : Fl.Val}) -> E.T(Fl.Val.is_term(x)):
  %q : E.T(Fl.Val.is_term(_))
  data.term(e, d)

# LAW: an element is a term
def look(v: Fl.Val, +n: Nat, +i: Nat, +x: Fl.Val, +q: {Fl.Val.look(v, n, i) == Some{x} : E.Mv()}) -> E.T(Fl.Val.is_term(x)):
  match v:
    case Fl.Val.ctor{+k, Fl.Val.con{+e, Fl.Val.nil{}}}:
      Wk.three({k == Sl.Name.leaf() : List<&2, Word(8n)>}, W.T(Fl.Val.is_data(e)), {e == x : Fl.Val}, E.T(Fl.Val.is_term(x)), Wk.leaf.is(k, e, n, i, x, q), ek => de => ex => one(e, x, de, ex))
    case Fl.Val.ctor{+k, Fl.Val.con{+a, Fl.Val.con{+b, Fl.Val.nil{}}}}:
      pick(Nat.is_lt(i, Nt.Nat.half(n)), Fl.Val.look(a, Nt.Nat.half(n), i), Fl.Val.look(b, Nt.Nat.half(n), Nat.sub(i, Nt.Nat.half(n))), x, K.p2.snd({k == Sl.Name.node() : List<&2, Word(8n)>}, {Fl.Pick.val(Nat.is_lt(i, Nt.Nat.half(n)), Fl.Val.look(a, Nt.Nat.half(n), i), Fl.Val.look(b, Nt.Nat.half(n), Nat.sub(i, Nt.Nat.half(n)))) == Some{x} : E.Mv()}, Wk.node.is(k, Fl.Pick.val(Nat.is_lt(i, Nt.Nat.half(n)), Fl.Val.look(a, Nt.Nat.half(n), i), Fl.Val.look(b, Nt.Nat.half(n), Nat.sub(i, Nt.Nat.half(n)))), n, x, q)),
        p => look(a, Nt.Nat.half(n), i, x, p), p => look(b, Nt.Nat.half(n), Nat.sub(i, Nt.Nat.half(n)), x, p))
    case Fl.Val.lab{+a1}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.rfl{}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.opq{}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.tup{+a1, +a2, +a3}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.nat{+a1}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.u32{+a1}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.word{+a1, +a2}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.odd{+a1}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.fun{+a1, +a2}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.exp{+a1, +a2}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.nil{}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.con{+a1, +a2}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.lab{+a1}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.rfl{}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.opq{}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.tup{+a1, +a2, +a3}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.ctor{+a1, +a2}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.nat{+a1}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.u32{+a1}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.word{+a1, +a2}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.odd{+a1}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.fun{+a1, +a2}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.exp{+a1, +a2}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.nil{}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.lab{+a1}}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.rfl{}}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.opq{}}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.tup{+a1, +a2, +a3}}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.ctor{+a1, +a2}}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.nat{+a1}}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.u32{+a1}}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.word{+a1, +a2}}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.odd{+a1}}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.fun{+a1, +a2}}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.exp{+a1, +a2}}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.lab{+a1}}}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.rfl{}}}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.opq{}}}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.tup{+a1, +a2, +a3}}}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.ctor{+a1, +a2}}}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.nat{+a1}}}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.u32{+a1}}}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.word{+a1, +a2}}}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.odd{+a1}}}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.fun{+a1, +a2}}}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.exp{+a1, +a2}}}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.con{+a1, +a2}}}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)

def left(m: E.Mv(), +b: Fl.Val, +x: Fl.Val, q: {Maybe.map(&2, Fl.Val, Fl.Val, a1 => Fl.Node.val(a1, b), m) == Some{x} : E.Mv()}) -> E.T(Fl.Val.is_term(x)):
  match m:
    case Some{+y}:
      %K.some.inj(Fl.Val, Fl.Node.val(y, b), x, q) : E.T(Fl.Val.is_term(_))
      {==}
    case None{}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)

def right(m: E.Mv(), +a: Fl.Val, +x: Fl.Val, q: {Maybe.map(&2, Fl.Val, Fl.Val, b1 => Fl.Node.val(a, b1), m) == Some{x} : E.Mv()}) -> E.T(Fl.Val.is_term(x)):
  match m:
    case Some{+y}:
      %K.some.inj(Fl.Val, Fl.Node.val(a, y), x, q) : E.T(Fl.Val.is_term(_))
      {==}
    case None{}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)

# LAW: an array with a new element is a term
def write(v: Fl.Val, +n: Nat, +i: Nat, +w: Fl.Val, +x: Fl.Val, +q: {Fl.Val.write(v, n, i, w) == Some{x} : E.Mv()}) -> E.T(Fl.Val.is_term(x)):
  match v:
    case Fl.Val.ctor{+k, Fl.Val.con{+e, Fl.Val.nil{}}}:
      %Wk.leaf.put(k, e, n, i, w, x, q) : E.T(Fl.Val.is_term(_))
      {==}
    case Fl.Val.ctor{+k, Fl.Val.con{+a, Fl.Val.con{+b, Fl.Val.nil{}}}}:
      pick(Nat.is_lt(i, Nt.Nat.half(n)), Maybe.map(&2, Fl.Val, Fl.Val, a1 => Fl.Node.val(a1, b), Fl.Val.write(a, Nt.Nat.half(n), i, w)), Maybe.map(&2, Fl.Val, Fl.Val, b1 => Fl.Node.val(a, b1), Fl.Val.write(b, Nt.Nat.half(n), Nat.sub(i, Nt.Nat.half(n)), w)), x,
        K.p2.snd({k == Sl.Name.node() : List<&2, Word(8n)>}, {Fl.Pick.val(Nat.is_lt(i, Nt.Nat.half(n)), Maybe.map(&2, Fl.Val, Fl.Val, a1 => Fl.Node.val(a1, b), Fl.Val.write(a, Nt.Nat.half(n), i, w)), Maybe.map(&2, Fl.Val, Fl.Val, b1 => Fl.Node.val(a, b1), Fl.Val.write(b, Nt.Nat.half(n), Nat.sub(i, Nt.Nat.half(n)), w))) == Some{x} : E.Mv()}, Wk.node.is(k, Fl.Pick.val(Nat.is_lt(i, Nt.Nat.half(n)), Maybe.map(&2, Fl.Val, Fl.Val, a1 => Fl.Node.val(a1, b), Fl.Val.write(a, Nt.Nat.half(n), i, w)), Maybe.map(&2, Fl.Val, Fl.Val, b1 => Fl.Node.val(a, b1), Fl.Val.write(b, Nt.Nat.half(n), Nat.sub(i, Nt.Nat.half(n)), w))), n, x, q)), p => left(Fl.Val.write(a, Nt.Nat.half(n), i, w), b, x, p), p => right(Fl.Val.write(b, Nt.Nat.half(n), Nat.sub(i, Nt.Nat.half(n)), w), a, x, p))
    case Fl.Val.lab{+a1}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.rfl{}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.opq{}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.tup{+a1, +a2, +a3}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.nat{+a1}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.u32{+a1}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.word{+a1, +a2}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.odd{+a1}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.fun{+a1, +a2}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.exp{+a1, +a2}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.nil{}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.con{+a1, +a2}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.lab{+a1}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.rfl{}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.opq{}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.tup{+a1, +a2, +a3}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.ctor{+a1, +a2}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.nat{+a1}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.u32{+a1}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.word{+a1, +a2}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.odd{+a1}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.fun{+a1, +a2}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.exp{+a1, +a2}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.nil{}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.lab{+a1}}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.rfl{}}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.opq{}}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.tup{+a1, +a2, +a3}}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.ctor{+a1, +a2}}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.nat{+a1}}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.u32{+a1}}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.word{+a1, +a2}}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.odd{+a1}}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.fun{+a1, +a2}}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.exp{+a1, +a2}}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.lab{+a1}}}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.rfl{}}}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.opq{}}}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.tup{+a1, +a2, +a3}}}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.ctor{+a1, +a2}}}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.nat{+a1}}}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.u32{+a1}}}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.word{+a1, +a2}}}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.odd{+a1}}}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.fun{+a1, +a2}}}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.exp{+a1, +a2}}}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
    case Fl.Val.ctor{+k, Fl.Val.con{+b1, Fl.Val.con{+b2, Fl.Val.con{+a1, +a2}}}}:
      E.none.at(E.T(Fl.Val.is_term(x)), x, q)
