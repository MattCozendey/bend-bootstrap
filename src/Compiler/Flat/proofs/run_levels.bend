# flat: the levels of a block as a list
# =====================================
#
# Flat keeps its levels in trees (../../Levels). They are the levels of specs.bend, pushed one
# after the other.

import Base
import ../../Code/impl.bend as Cd
import ../../Flow/impl.bend as Fl
import ../../Levels/impl.bend as Lv
import ../../Drive/proofs/tab_kit.bend as B
import ../../Drive/proofs/tab_nat.bend as W
import ../impl.bend as Fa
import ./specs.bend as Ps
import ./run_code.bend as C

# Numbers
# -------

def sub.zero(n: Nat) -> {Nat.sub(n, 0n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

# nothing is left of n below n + j
def sub.past(n: Nat, +j: Nat) -> {Nat.sub(n, Nat.add(n, j)) == 0n : Nat}:
  match n j:
    case 0n +j0:
      {==}
    case 1n+p +j0:
      sub.past(p, j0)

# what is left of 1 + n + m below n
def sub.more(n: Nat, +m: Nat) -> {Nat.sub(1n+Nat.add(n, m), n) == 1n+m : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      sub.more(p, m)

def no.lt(-G: Type, n: Nat, h: {Nat.is_lt(n, 0n) == True{} : Bool}) -> G:
  match n:
    case 0n:
      B.ff(G, h)
    case 1n+_:
      B.ff(G, h)

def lt.zero(n: Nat) -> {Nat.is_lt(n, 0n) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def lt.add(j: Nat, w: Nat, -v: Nat, h: {Nat.is_lt(j, w) == True{} : Bool}) -> {Nat.is_lt(j, Nat.add(w, v)) == True{} : Bool}:
  match j w:
    case +i 0n:
      no.lt({Nat.is_lt(i, v) == True{} : Bool}, i, h)
    case 0n 1n+_:
      {==}
    case 1n+i 1n+x:
      lt.add(i, x, v, h)

def ge.lt(j: Nat, w: Nat, +v: Nat, h: {Nat.is_lt(j, w) == False{} : Bool}) -> {Nat.is_lt(j, Nat.add(w, v)) == Nat.is_lt(Nat.sub(j, w), v) : Bool}:
  match j w:
    case +i 0n:
      %Equal.sym(Nat, Nat.sub(i, 0n), i, sub.zero(i)) : {Nat.is_lt(i, v) == Nat.is_lt(_, v) : Bool}
      {==}
    case 0n 1n+(+x):
      B.ft({True{} == Nat.is_lt(0n, v) : Bool}, h)
    case 1n+i 1n+x:
      ge.lt(i, x, v, h)

def ge.sub(j: Nat, w: Nat, +v: Nat, h: {Nat.is_lt(j, w) == False{} : Bool}) -> {Nat.sub(j, Nat.add(w, v)) == Nat.sub(Nat.sub(j, w), v) : Nat}:
  match j w:
    case +i 0n:
      %Equal.sym(Nat, Nat.sub(i, 0n), i, sub.zero(i)) : {Nat.sub(i, v) == Nat.sub(_, v) : Nat}
      {==}
    case 0n 1n+(+x):
      B.ft({0n == Nat.sub(0n, v) : Nat}, h)
    case 1n+i 1n+x:
      ge.sub(i, x, v, h)

# Trees
# -----

# two trees of the same size and the new element are one tree: seen from the last element,
# the old ones follow the new one
def joined.at(-A: Data, b: Bool, +w: Nat, +v: Nat, +t: Lv.Tree<A>, +u: Lv.Tree<A>, +rest: Lv.Trees<A>, +j: Nat, +z: A, +e: {Nat.is_lt(j, w) == b : Bool}) ->
  {Lv.Near.if(A, Nat.is_lt(j, Nat.add(w, v)), y => Lv.Near.if(A, b, y1 => Lv.Tree.at(A, t, j, z), y1 => Lv.Tree.at(A, u, Nat.sub(j, w), z)), y => Lv.Trees.at(A, rest, Nat.sub(j, Nat.add(w, v)), z)) ==
    Lv.Near.if(A, b, y => Lv.Tree.at(A, t, j, z), y => Lv.Trees.at(A, Lv.Trees.con{v, u, rest}, Nat.sub(j, w), z)) : A}:
  match b:
    case True{}:
      %Equal.sym(Bool, Nat.is_lt(j, Nat.add(w, v)), True{}, lt.add(j, w, v, e)) :
        {Lv.Near.if(A, _, y => Lv.Tree.at(A, t, j, z), y => Lv.Trees.at(A, rest, Nat.sub(j, Nat.add(w, v)), z)) == Lv.Tree.at(A, t, j, z) : A}
      {==}
    case False{}:
      %Equal.sym(Bool, Nat.is_lt(j, Nat.add(w, v)), Nat.is_lt(Nat.sub(j, w), v), ge.lt(j, w, v, e)) :
        {Lv.Near.if(A, _, y => Lv.Tree.at(A, u, Nat.sub(j, w), z), y => Lv.Trees.at(A, rest, Nat.sub(j, Nat.add(w, v)), z)) == Lv.Trees.at(A, Lv.Trees.con{v, u, rest}, Nat.sub(j, w), z) : A}
      %Equal.sym(Nat, Nat.sub(j, Nat.add(w, v)), Nat.sub(Nat.sub(j, w), v), ge.sub(j, w, v, e)) :
        {Lv.Near.if(A, Nat.is_lt(Nat.sub(j, w), v), y => Lv.Tree.at(A, u, Nat.sub(j, w), z), y => Lv.Trees.at(A, rest, _, z)) == Lv.Trees.at(A, Lv.Trees.con{v, u, rest}, Nat.sub(j, w), z) : A}
      {==}

def one.at(-A: Data, +x: A, +ts: Lv.Trees<A>, +j: Nat, +z: A) -> {Lv.Trees.at(A, Lv.Trees.con{1n, Lv.Tree.node{0n, x, Lv.Tree.tip{}, Lv.Tree.tip{}}, ts}, 1n+j, z) == Lv.Trees.at(A, ts, j, z) : A}:
  +one = {Lv.Tree.node{0n, x, Lv.Tree.tip{}, Lv.Tree.tip{}} : Lv.Tree<A>}
  %Equal.sym(Bool, Nat.is_lt(j, 0n), False{}, lt.zero(j)) : {Lv.Near.if(A, _, y => Lv.Tree.at(A, one, 1n+j, z), y => Lv.Trees.at(A, ts, Nat.sub(j, 0n), z)) == Lv.Trees.at(A, ts, j, z) : A}
  %Equal.sym(Nat, Nat.sub(j, 0n), j, sub.zero(j)) : {Lv.Trees.at(A, ts, _, z) == Lv.Trees.at(A, ts, j, z) : A}
  {==}

def push.if(-A: Data, b: Bool, +x: A, +w: Nat, +t: Lv.Tree<A>, +v: Nat, +u: Lv.Tree<A>, +rest: Lv.Trees<A>, +j: Nat, +z: A) ->
  {Lv.Trees.at(A, Lv.Trees.push.if(A, b, x, w, t, v, u, rest), 1n+j, z) == Lv.Trees.at(A, Lv.Trees.con{w, t, Lv.Trees.con{v, u, rest}}, j, z) : A}:
  match b:
    case True{}:
      joined.at(A, Nat.is_lt(j, w), w, v, t, u, rest, j, z, {==})
    case False{}:
      one.at(A, x, Lv.Trees.con{w, t, Lv.Trees.con{v, u, rest}}, j, z)

# the element that has 1 + j others after it had j before
def push.old(-A: Data, ts: Lv.Trees<A>, +x: A, +j: Nat, +z: A) -> {Lv.Trees.at(A, Lv.Trees.push(A, ts, x), 1n+j, z) == Lv.Trees.at(A, ts, j, z) : A}:
  match ts:
    case Lv.Trees.nil{}:
      one.at(A, x, Lv.Trees.nil{}, j, z)
    case Lv.Trees.con{+w, +t, Lv.Trees.nil{}}:
      one.at(A, x, Lv.Trees.con{w, t, Lv.Trees.nil{}}, j, z)
    case Lv.Trees.con{+w, +t, Lv.Trees.con{+v, +u, +rest}}:
      push.if(A, Nat.is_eq(w, v), x, w, t, v, u, rest, j, z)

def push.new.if(-A: Data, b: Bool, +x: A, -w: Nat, -t: Lv.Tree<A>, -v: Nat, -u: Lv.Tree<A>, -rest: Lv.Trees<A>, -z: A) -> {Lv.Trees.at(A, Lv.Trees.push.if(A, b, x, w, t, v, u, rest), 0n, z) == x : A}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def push.new(-A: Data, ts: Lv.Trees<A>, +x: A, -z: A) -> {Lv.Trees.at(A, Lv.Trees.push(A, ts, x), 0n, z) == x : A}:
  match ts:
    case Lv.Trees.nil{}:
      {==}
    case Lv.Trees.con{_, _, Lv.Trees.nil{}}:
      {==}
    case Lv.Trees.con{+w, t, Lv.Trees.con{+v, u, rest}}:
      push.new.if(A, Nat.is_eq(w, v), x, w, t, v, u, rest, z)

# Pushes
# ------

# l, then the elements xs
def pushes(-A: Data, xs: List<&2, A>, l: Lv.Levels<A>) -> Lv.Levels<A>:
  match xs:
    case Nil{}:
      l
    case Con{x, rest}:
      pushes(A, rest, Lv.Levels.push(A, l, x))

def pushes.app(-A: Data, xs: List<&2, A>, +ys: List<&2, A>, +l: Lv.Levels<A>) -> {pushes(A, List.append(&2, A, xs, ys), l) == pushes(A, ys, pushes(A, xs, l)) : Lv.Levels<A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, rest}:
      pushes.app(A, rest, ys, Lv.Levels.push(A, l, x))

# the element j of xs, or z
def get(-A: Data, xs: List<&2, A>, j: Nat, z: A) -> A:
  match xs j:
    case Nil{} _:
      z
    case Con{x, _} 0n:
      x
    case Con{_, rest} 1n+i:
      get(A, rest, i, z)

# after the pushes xs, l still has its old elements: the element i, with m others after it
def pushes.old(-A: Data, xs: List<&2, A>, +ts: Lv.Trees<A>, +i: Nat, +m: Nat, +z: A) ->
  {Lv.Levels.at(A, pushes(A, xs, Lv.Levels{1n+Nat.add(i, m), ts}), i, z) == Lv.Trees.at(A, ts, m, z) : A}:
  match xs:
    case Nil{}:
      %Equal.sym(Nat, Nat.sub(1n+Nat.add(i, m), i), 1n+m, sub.more(i, m)) : {Lv.Levels.at.of(A, ts, _, z) == Lv.Trees.at(A, ts, m, z) : A}
      {==}
    case Con{+x, +rest}:
      +ts2 = Lv.Trees.push(A, ts, x)
      Equal.trans(A, Lv.Levels.at(A, pushes(A, rest, Lv.Levels{2n+Nat.add(i, m), ts2}), i, z), Lv.Trees.at(A, ts2, 1n+m, z), Lv.Trees.at(A, ts, m, z),
        (%W.add.succ(i, m) : {Lv.Levels.at(A, pushes(A, rest, Lv.Levels{1n+_, ts2}), i, z) == Lv.Trees.at(A, ts2, 1n+m, z) : A}; pushes.old(A, rest, ts2, i, 1n+m, z)), push.old(A, ts, x, m, z))

# LEMMA: after the n elements of l come those of xs
def pushes.at(-A: Data, xs: List<&2, A>, +n: Nat, +ts: Lv.Trees<A>, j: Nat, +z: A) -> {Lv.Levels.at(A, pushes(A, xs, Lv.Levels{n, ts}), Nat.add(n, j), z) == get(A, xs, j, z) : A}:
  match xs j:
    case Nil{} +j0:
      %Equal.sym(Nat, Nat.sub(n, Nat.add(n, j0)), 0n, sub.past(n, j0)) : {Lv.Levels.at.of(A, ts, _, z) == z : A}
      {==}
    case Con{+x, +rest} 0n:
      +ts2 = Lv.Trees.push(A, ts, x)
      %Equal.sym(Nat, Nat.add(n, 0n), n, W.add.zero(n)) : {Lv.Levels.at(A, pushes(A, rest, Lv.Levels{1n+n, ts2}), _, z) == x : A}
      Equal.trans(A, Lv.Levels.at(A, pushes(A, rest, Lv.Levels{1n+n, ts2}), n, z), Lv.Trees.at(A, ts2, 0n, z), x,
        (%W.add.zero(n) : {Lv.Levels.at(A, pushes(A, rest, Lv.Levels{1n+_, ts2}), n, z) == Lv.Trees.at(A, ts2, 0n, z) : A}; pushes.old(A, rest, ts2, n, 0n, z)), push.new(A, ts, x, z))
    case Con{+x, rest} 1n+(+i):
      %Equal.sym(Nat, Nat.add(n, 1n+i), 1n+Nat.add(n, i), W.add.succ(n, i)) : {Lv.Levels.at(A, pushes(A, rest, Lv.Levels{1n+n, Lv.Trees.push(A, ts, x)}), _, z) == get(A, rest, i, z) : A}
      pushes.at(A, rest, 1n+n, Lv.Trees.push(A, ts, x), i, z)

# LEMMA: the element j of a list that was pushed from the start
def list.at(-A: Data, +xs: List<&2, A>, +j: Nat, +z: A) -> {Lv.Levels.at(A, pushes(A, xs, Lv.Levels.none(A)), j, z) == get(A, xs, j, z) : A}:
  pushes.at(A, xs, 0n, Lv.Trees.nil{}, j, z)
