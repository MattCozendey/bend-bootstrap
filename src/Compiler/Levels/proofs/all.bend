# levels: a property P that all elements have
# ===========================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as Lv

def Tree.all(-A: Data, -P: A -> Data, t: Lv.Tree<A>) -> Data:
  match t:
    case Lv.Tree.tip{}:
      {True{} == True{} : Bool}
    case Lv.Tree.node{_, x, a, b}:
      K.P2(P(x), K.P2(Tree.all(A, P, a), Tree.all(A, P, b)))

def Trees.all(-A: Data, -P: A -> Data, ts: Lv.Trees<A>) -> Data:
  match ts:
    case Lv.Trees.nil{}:
      {True{} == True{} : Bool}
    case Lv.Trees.con{_, t, rest}:
      K.P2(Tree.all(A, P, t), Trees.all(A, P, rest))

def Levels.all(-A: Data, -P: A -> Data, l: Lv.Levels<A>) -> Data:
  match l:
    case Lv.Levels{_, ts}:
      Trees.all(A, P, ts)

def push.if(-A: Data, -P: A -> Data, same: Bool, +x: A, +w: Nat, +t: Lv.Tree<A>, +v: Nat, +u: Lv.Tree<A>, +rest: Lv.Trees<A>, h: P(x), i: Tree.all(A, P, t), j: Tree.all(A, P, u), k: Trees.all(A, P, rest)) ->
  Trees.all(A, P, Lv.Trees.push.if(A, same, x, w, t, v, u, rest)):
  match same:
    case True{}:
      ((h, (i, j)), k)
    case False{}:
      ((h, ({==}, {==})), (i, (j, k)))

def trees.push(-A: Data, -P: A -> Data, ts: Lv.Trees<A>, +x: A, h: P(x), a: Trees.all(A, P, ts)) -> Trees.all(A, P, Lv.Trees.push(A, ts, x)):
  match ts:
    case Lv.Trees.nil{}:
      ((h, ({==}, {==})), a)
    case Lv.Trees.con{_, _, Lv.Trees.nil{}}:
      ((h, ({==}, {==})), a)
    case Lv.Trees.con{+w, +t, Lv.Trees.con{+v, +u, +rest}}:
      (i, b) = a
      (j, k) = b
      push.if(A, P, Nat.is_eq(w, v), x, w, t, v, u, rest, h, i, j, k)

# a new element with the property
def push(-A: Data, -P: A -> Data, l: Lv.Levels<A>, +x: A, h: P(x), a: Levels.all(A, P, l)) -> Levels.all(A, P, Lv.Levels.push(A, l, x)):
  match l:
    case Lv.Levels{_, ts}:
      trees.push(A, P, ts, x, h, a)

def near.if(-A: Data, -P: A -> Data, near: Bool, -f: Unit -> A, -g: Unit -> A, a: P(f(Unit{})), b: P(g(Unit{}))) -> P(Lv.Near.if(A, near, f, g)):
  match near:
    case True{}:
      a
    case False{}:
      b

def tree.at(-A: Data, -P: A -> Data, t: Lv.Tree<A>, +i: Nat, +z: A, +hz: P(z), a: Tree.all(A, P, t)) -> P(Lv.Tree.at(A, t, i, z)):
  match t i:
    case Lv.Tree.tip{} _:
      hz
    case Lv.Tree.node{_, _, _, _} 0n:
      (hx, _) = a
      hx
    case Lv.Tree.node{+w, _, +b, +c} 1n+(+j):
      (_, bc) = a
      (hb, hc) = bc
      near.if(A, P, Nat.is_lt(j, w), u => Lv.Tree.at(A, b, j, z), u => Lv.Tree.at(A, c, Nat.sub(j, w), z), tree.at(A, P, b, j, z, hz, hb), tree.at(A, P, c, Nat.sub(j, w), z, hz, hc))

def trees.at(-A: Data, -P: A -> Data, ts: Lv.Trees<A>, +i: Nat, +z: A, +hz: P(z), a: Trees.all(A, P, ts)) -> P(Lv.Trees.at(A, ts, i, z)):
  match ts:
    case Lv.Trees.nil{}:
      hz
    case Lv.Trees.con{+w, +t, +rest}:
      (ht, hr) = a
      near.if(A, P, Nat.is_lt(i, w), u => Lv.Tree.at(A, t, i, z), u => Lv.Trees.at(A, rest, Nat.sub(i, w), z), tree.at(A, P, t, i, z, hz, ht), trees.at(A, P, rest, Nat.sub(i, w), z, hz, hr))

def at.of(-A: Data, -P: A -> Data, ts: Lv.Trees<A>, i: Nat, +z: A, hz: P(z), a: Trees.all(A, P, ts)) -> P(Lv.Levels.at.of(A, ts, i, z)):
  match i:
    case 0n:
      hz
    case 1n+(+j):
      trees.at(A, P, ts, j, z, hz, a)

# what is read has the property, when the value for a missing element has it
def at(-A: Data, -P: A -> Data, l: Lv.Levels<A>, +i: Nat, +z: A, hz: P(z), a: Levels.all(A, P, l)) -> P(Lv.Levels.at(A, l, i, z)):
  match l:
    case Lv.Levels{+n, ts}:
      at.of(A, P, ts, Nat.sub(n, i), z, hz, a)

def none(-A: Data, -P: A -> Data) -> Levels.all(A, P, Lv.Levels.none(A)):
  {==}
