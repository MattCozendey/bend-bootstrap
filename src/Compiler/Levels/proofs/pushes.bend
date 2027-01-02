# Levels: what a list of pushes gives
# ===================================

import Base
import ../impl.bend as Lv
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/split.bend as By

# Numbers
# -------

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

def no.lt(-G: Type, n: Nat, h: K.Yes(Nat.is_lt(n, 0n))) -> G:
  match n:
    case 0n:
      K.ff(G, h)
    case 1n+_:
      K.ff(G, h)

def lt.add(j: Nat, w: Nat, -v: Nat, h: K.Yes(Nat.is_lt(j, w))) -> K.Yes(Nat.is_lt(j, Nat.add(w, v))):
  match j w:
    case +i 0n:
      no.lt(K.Yes(Nat.is_lt(i, v)), i, h)
    case 0n 1n+_:
      {==}
    case 1n+i 1n+x:
      lt.add(i, x, v, h)

def ge.lt(j: Nat, w: Nat, +v: Nat, h: K.No(Nat.is_lt(j, w))) -> {Nat.is_lt(j, Nat.add(w, v)) == Nat.is_lt(Nat.sub(j, w), v) : Bool}:
  match j w:
    case +i 0n:
      %Equal.sym(Nat, Nat.sub(i, 0n), i, K.sub.zero(i)) : {Nat.is_lt(i, v) == Nat.is_lt(_, v) : Bool}
      {==}
    case 0n 1n+(_):
      K.ft({True{} == Nat.is_lt(0n, v) : Bool}, h)
    case 1n+i 1n+x:
      ge.lt(i, x, v, h)

def ge.sub(j: Nat, w: Nat, +v: Nat, h: K.No(Nat.is_lt(j, w))) -> {Nat.sub(j, Nat.add(w, v)) == Nat.sub(Nat.sub(j, w), v) : Nat}:
  match j w:
    case +i 0n:
      %Equal.sym(Nat, Nat.sub(i, 0n), i, K.sub.zero(i)) : {Nat.sub(i, v) == Nat.sub(_, v) : Nat}
      {==}
    case 0n 1n+(_):
      K.ft({0n == Nat.sub(0n, v) : Nat}, h)
    case 1n+i 1n+x:
      ge.sub(i, x, v, h)

def one.at(-A: Data, +x: A, +ts: Lv.Trees<A>, +j: Nat, +z: A) -> {Lv.Trees.at(A, Lv.Trees.con{1n, Lv.Tree.node{0n, x, Lv.Tree.tip{}, Lv.Tree.tip{}}, ts}, 1n+j, z) == Lv.Trees.at(A, ts, j, z) : A}:
  +one = {Lv.Tree.node{0n, x, Lv.Tree.tip{}, Lv.Tree.tip{}} : Lv.Tree<A>}
  %Equal.sym(Bool, Nat.is_lt(j, 0n), False{}, By.nat(j, n => K.No(Nat.is_lt(n, 0n)), {==}, _ => {==})) : {Lv.Near.if(A, _, y => Lv.Tree.at(A, one, 1n+j, z), y => Lv.Trees.at(A, ts, Nat.sub(j, 0n), z)) == Lv.Trees.at(A, ts, j, z) : A}
  %Equal.sym(Nat, Nat.sub(j, 0n), j, K.sub.zero(j)) : {Lv.Trees.at(A, ts, _, z) == Lv.Trees.at(A, ts, j, z) : A}
  {==}

def push.new(-A: Data, ts: Lv.Trees<A>, +x: A, -z: A) -> {Lv.Trees.at(A, Lv.Trees.push(A, ts, x), 0n, z) == x : A}:
  match ts:
    case Lv.Trees.nil{}:
      {==}
    case Lv.Trees.con{_, _, Lv.Trees.nil{}}:
      {==}
    case Lv.Trees.con{+w, t, Lv.Trees.con{+v, u, rest}}:
      By.bool(Nat.is_eq(w, v), b => {Lv.Trees.at(A, Lv.Trees.push.if(A, b, x, w, t, v, u, rest), 0n, z) == x : A}, {==}, {==})
# Pushes
# ------

def pushes.app(-A: Data, xs: List<&2, A>, +ys: List<&2, A>, +l: Lv.Levels<A>) -> {Lv.Levels.pushes(A, List.append(&2, A, xs, ys), l) == Lv.Levels.pushes(A, ys, Lv.Levels.pushes(A, xs, l)) : Lv.Levels<A>}:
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
  {Lv.Levels.at(A, Lv.Levels.pushes(A, xs, Lv.Levels{1n+Nat.add(i, m), ts}), i, z) == Lv.Trees.at(A, ts, m, z) : A}:
  match xs:
    case Nil{}:
      %Equal.sym(Nat, Nat.sub(1n+Nat.add(i, m), i), 1n+m, sub.more(i, m)) : {Lv.Levels.at.of(A, ts, _, z) == Lv.Trees.at(A, ts, m, z) : A}
      {==}
    case Con{+x, +rest}:
      +ts2 = Lv.Trees.push(A, ts, x)
      Equal.trans(A, Lv.Levels.at(A, Lv.Levels.pushes(A, rest, Lv.Levels{2n+Nat.add(i, m), ts2}), i, z), Lv.Trees.at(A, ts2, 1n+m, z), Lv.Trees.at(A, ts, m, z),
        (%K.add.succ(i, m) : {Lv.Levels.at(A, Lv.Levels.pushes(A, rest, Lv.Levels{1n+_, ts2}), i, z) == Lv.Trees.at(A, ts2, 1n+m, z) : A}; pushes.old(A, rest, ts2, i, 1n+m, z)), {\{Lv.Trees.nil: one.at(A, x, Lv.Trees.nil{}, m, z); \{Lv.Trees.con: +w => +t => (-t4 = Lv.Tree.at(A, t, m, z); \{Lv.Trees.nil: one.at(A, x, Lv.Trees.con{w, t, Lv.Trees.nil{}}, m, z); \{Lv.Trees.con: +v => +u => +rest2 => (-t5 = Nat.is_lt(m, Nat.add(w, v)); (-t3 = Lv.Tree.at(A, u, Nat.sub(m, w), z); (-t2 = Lv.Trees.at(A, rest2, Nat.sub(m, Nat.add(w, v)), z); (-t1 = Lv.Trees.at(A, Lv.Trees.con{v, u, rest2}, Nat.sub(m, w), z); By.bool(Nat.is_eq(w, v), b => {Lv.Trees.at(A, Lv.Trees.push.if(A, b, x, w, t, v, u, rest2), 1n+m, z) == Lv.Trees.at(A, Lv.Trees.con{w, t, Lv.Trees.con{v, u, rest2}}, m, z) : A}, By.bool.of(Nat.is_lt(m, w), b2 => {Lv.Near.if(A, t5, y => Lv.Near.if(A, b2, y1 => t4, y1 => t3), y => t2) == Lv.Near.if(A, b2, y => t4, y => t1) : A}, +e => (%Equal.sym(Bool, t5, True{}, lt.add(m, w, v, e)) : {Lv.Near.if(A, _, y => t4, y => t2) == t4 : A}; {==}), +e => (%Equal.sym(Bool, t5, Nat.is_lt(Nat.sub(m, w), v), ge.lt(m, w, v, e)) : {Lv.Near.if(A, _, y => t3, y => t2) == t1 : A}; %Equal.sym(Nat, Nat.sub(m, Nat.add(w, v)), Nat.sub(Nat.sub(m, w), v), ge.sub(m, w, v, e)) : {Lv.Near.if(A, Nat.is_lt(Nat.sub(m, w), v), y => t3, y => Lv.Trees.at(A, rest2, _, z)) == t1 : A}; {==})), one.at(A, x, Lv.Trees.con{w, t, Lv.Trees.con{v, u, rest2}}, m, z)))))); \{}}}); \{}}} : @ts3: Lv.Trees<A> -> {Lv.Trees.at(A, Lv.Trees.push(A, ts3, x), 1n+m, z) == Lv.Trees.at(A, ts3, m, z) : A}}(ts))

# LEMMA: after the n elements of l come those of xs
def pushes.at(-A: Data, xs: List<&2, A>, +n: Nat, +ts: Lv.Trees<A>, j: Nat, +z: A) -> {Lv.Levels.at(A, Lv.Levels.pushes(A, xs, Lv.Levels{n, ts}), Nat.add(n, j), z) == get(A, xs, j, z) : A}:
  match xs j:
    case Nil{} +j0:
      %Equal.sym(Nat, Nat.sub(n, Nat.add(n, j0)), 0n, sub.past(n, j0)) : {Lv.Levels.at.of(A, ts, _, z) == z : A}
      {==}
    case Con{+x, +rest} 0n:
      +ts2 = Lv.Trees.push(A, ts, x)
      -t1 = Lv.Levels.pushes(A, rest, Lv.Levels{1n+n, ts2})
      %Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : {Lv.Levels.at(A, t1, _, z) == x : A}
      %push.new(A, ts, x, z) : {Lv.Levels.at(A, t1, n, z) == _ : A}
      (%K.add.zero(n) : {Lv.Levels.at(A, Lv.Levels.pushes(A, rest, Lv.Levels{1n+_, ts2}), n, z) == Lv.Trees.at(A, ts2, 0n, z) : A}; pushes.old(A, rest, ts2, n, 0n, z))
    case Con{+x, rest} 1n+(+i):
      %Equal.sym(Nat, Nat.add(n, 1n+i), 1n+Nat.add(n, i), K.add.succ(n, i)) : {Lv.Levels.at(A, Lv.Levels.pushes(A, rest, Lv.Levels{1n+n, Lv.Trees.push(A, ts, x)}), _, z) == get(A, rest, i, z) : A}
      pushes.at(A, rest, 1n+n, Lv.Trees.push(A, ts, x), i, z)

# LEMMA: the element j of a list that was pushed from the start
def list.at(-A: Data, +xs: List<&2, A>, +j: Nat, +z: A) -> {Lv.Levels.at(A, Lv.Levels.pushes(A, xs, Lv.Levels.none(A)), j, z) == get(A, xs, j, z) : A}:
  pushes.at(A, xs, 0n, Lv.Trees.nil{}, j, z)

# As a list
# ---------

def push.list(-A: Data, l: Lv.Levels<A>, -x: A, -ss: List<&2, A>) -> {Lv.Levels.list(A, Lv.Levels.push(A, l, x), ss) == Lv.Levels.list(A, l, Con{x, ss}) : List<&2, A>}:
  match l:
    case Lv.Levels{_, Lv.Trees.nil{}}:
      {==}
    case Lv.Levels{_, Lv.Trees.con{_, _, Lv.Trees.nil{}}}:
      {==}
    case Lv.Levels{_, Lv.Trees.con{+w, t, Lv.Trees.con{+v, u, rest}}}:
      By.bool(Nat.is_eq(w, v), b => {Lv.Trees.list(A, Lv.Trees.push.if(A, b, x, w, t, v, u, rest), ss) == Lv.Trees.list(A, Lv.Trees.con{w, t, Lv.Trees.con{v, u, rest}}, Con{x, ss}) : List<&2, A>}, {==}, {==})
def pushes.list(-A: Data, xs: List<&2, A>, +l: Lv.Levels<A>, +ss: List<&2, A>) -> {Lv.Levels.list(A, Lv.Levels.pushes(A, xs, l), ss) == Lv.Levels.list(A, l, List.append(&2, A, xs, ss)) : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %push.list(A, l, x, List.append(&2, A, rest, ss)) : {Lv.Levels.list(A, Lv.Levels.pushes(A, rest, Lv.Levels.push(A, l, x)), ss) == _ : List<&2, A>}
      pushes.list(A, rest, Lv.Levels.push(A, l, x), ss)
