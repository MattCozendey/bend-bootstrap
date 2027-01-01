# A pack has all functions
# ========================
#
# The walk of a pack only moves the functions of the cache to the front, and takes them out there. So after any walk the
# functions are those of the cache, in some order.

import Base
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Np
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/homes.bend as Hm
import ../../../shared/proofs/turns.bend as Tu
import ../../Code/impl.bend as Cd
import ../relocate.bend as Rl
import ./order.bend as Od

def Trie() -> Data:
  Nm.Trie<Od.Fns()>

# the functions of an object that may be there
def Of(m: Maybe<&2, Od.Fns()>) -> Od.Fns():
  Maybe.default(&2, Od.Fns(), m, Nil{})

# One trie
# --------

def trie.order(t: Trie(), +xs: Od.Fns(), +ys: Od.Fns(), +h: Od.Ord(xs, ys)) -> Od.Ord(Rl.Objects.trie(t, xs), Rl.Objects.trie(t, ys)):
  match t:
    case Nm.Trie.empty{}:
      h
    case Nm.Trie.node{_, _, +o, +lo, +hi}:
      Od.app.l(Of(o), Rl.Objects.trie(lo, Rl.Objects.trie(hi, xs)), Rl.Objects.trie(lo, Rl.Objects.trie(hi, ys)),
        trie.order(lo, Rl.Objects.trie(hi, xs), Rl.Objects.trie(hi, ys), trie.order(hi, xs, ys, h)))

# as goes into a trie
def trie.past(t: Trie(), +as: Od.Fns(), +xs: Od.Fns()) -> Od.Ord(Od.Cat(as, Rl.Objects.trie(t, xs)), Rl.Objects.trie(t, Od.Cat(as, xs))):
  match t:
    case Nm.Trie.empty{}:
      Od.refl(Od.Cat(as, xs))
    case Nm.Trie.node{_, _, +o, +lo, +hi}:
      +a = Rl.Objects.trie(hi, xs)
      +b = Rl.Objects.trie(lo, a)
      +c = Rl.Objects.trie(lo, Rl.Objects.trie(hi, Od.Cat(as, xs)))
      Od.then(Od.Cat(as, Od.Cat(Of(o), b)), Od.Cat(Of(o), Od.Cat(as, b)), Od.Cat(Of(o), c), Od.past(as, Of(o), b),
        Od.app.l(Of(o), Od.Cat(as, b), c, Od.then(Od.Cat(as, b), Rl.Objects.trie(lo, Od.Cat(as, a)), c, trie.past(lo, as, a),
          trie.order(lo, Od.Cat(as, a), Rl.Objects.trie(hi, Od.Cat(as, xs)), trie.past(hi, as, xs)))))

# x: the functions of the old value, y: those of the new one
def Swapped(+x: Od.Fns(), +y: Od.Fns(), +new: Trie(), +old: Trie(), +r: Od.Fns()) -> Data:
  Od.Ord(Od.Cat(x, Rl.Objects.trie(new, r)), Od.Cat(y, Rl.Objects.trie(old, r)))

# what comes in front of both
def front(+u: Od.Fns(), +x: Od.Fns(), +y: Od.Fns(), +a: Od.Fns(), +b: Od.Fns(), h: Od.Ord(Od.Cat(x, a), Od.Cat(y, b))) -> Od.Ord(Od.Cat(x, Od.Cat(u, a)), Od.Cat(y, Od.Cat(u, b))):
  Od.then(Od.Cat(x, Od.Cat(u, a)), Od.Cat(u, Od.Cat(x, a)), Od.Cat(y, Od.Cat(u, b)), Od.past(x, u, a),
    Od.then(Od.Cat(u, Od.Cat(x, a)), Od.Cat(u, Od.Cat(y, b)), Od.Cat(y, Od.Cat(u, b)), Od.app.l(u, Od.Cat(x, a), Od.Cat(y, b), h), Od.past(u, y, b)))

def put.node(has: Bool, zero: Bool, +i: U32, +j: List<&2, Word(8n)>, +u: Maybe<&2, Od.Fns()>, +lo: Trie(), +hi: Trie(), +v: Maybe<&2, Od.Fns()>, +lo1: Trie(), +hi1: Trie(), +x: Maybe<&2, Od.Fns()>, +y: Maybe<&2, Od.Fns()>, +r: Od.Fns(),
  a: Swapped(Of(x), Of(v), lo1, lo, Rl.Objects.trie(hi, r)), b: Swapped(Of(y), Of(v), hi1, hi, r)) ->
  Swapped(Of(Nm.Find.if(Od.Fns(), has, zero, u, z => x, z => y)), Of(v),
    Nm.Put.if(Od.Fns(), has, zero, z => Nm.Trie.node{i, j, v, lo, hi}, z => Nm.Trie.node{i, j, u, lo1, hi}, z => Nm.Trie.node{i, j, u, lo, hi1}), Nm.Trie.node{i, j, u, lo, hi}, r):
  match has zero:
    case True{} _:
      Od.past(Of(u), Of(v), Rl.Objects.trie(lo, Rl.Objects.trie(hi, r)))
    case False{} True{}:
      front(Of(u), Of(x), Of(v), Rl.Objects.trie(lo1, Rl.Objects.trie(hi, r)), Rl.Objects.trie(lo, Rl.Objects.trie(hi, r)), a)
    case False{} False{}:
      +s = Rl.Objects.trie(hi, r)
      +t = Rl.Objects.trie(hi1, r)
      front(Of(u), Of(y), Of(v), Rl.Objects.trie(lo, t), Rl.Objects.trie(lo, s),
        Od.then(Od.Cat(Of(y), Rl.Objects.trie(lo, t)), Rl.Objects.trie(lo, Od.Cat(Of(y), t)), Od.Cat(Of(v), Rl.Objects.trie(lo, s)), trie.past(lo, Of(y), t),
          Od.then(Rl.Objects.trie(lo, Od.Cat(Of(y), t)), Rl.Objects.trie(lo, Od.Cat(Of(v), s)), Od.Cat(Of(v), Rl.Objects.trie(lo, s)), trie.order(lo, Od.Cat(Of(y), t), Od.Cat(Of(v), s), b),
            Od.sym(Od.Cat(Of(v), Rl.Objects.trie(lo, s)), Rl.Objects.trie(lo, Od.Cat(Of(v), s)), trie.past(lo, Of(v), s)))))

def put.order(t: Trie(), +b: U32, +h: U32, +k: List<&2, Word(8n)>, +v: Maybe<&2, Od.Fns()>, +r: Od.Fns()) -> Swapped(Of(Nm.Trie.find(Od.Fns(), t, b, h, k)), Of(v), Nm.Trie.put(Od.Fns(), t, b, h, k, v), t, r):
  match t:
    case Nm.Trie.empty{}:
      Od.refl(Od.Cat(Of(v), r))
    case Nm.Trie.node{+i, +j, +u, +lo, +hi}:
      +c = U32.shr(b)
      put.node(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), i, j, u, lo, hi, v, Nm.Trie.put(Od.Fns(), lo, c, h, k, v), Nm.Trie.put(Od.Fns(), hi, c, h, k, v), Nm.Trie.find(Od.Fns(), lo, c, h, k), Nm.Trie.find(Od.Fns(), hi, c, h, k), r,
        put.order(lo, c, h, k, v, Rl.Objects.trie(hi, r)), put.order(hi, c, h, k, v, r))

def set.order(+t: Trie(), +k: List<&2, Word(8n)>, +v: Maybe<&2, Od.Fns()>, +r: Od.Fns()) -> Swapped(Of(Nm.Trie.get(Od.Fns(), k, t)), Of(v), Nm.Trie.set(Od.Fns(), k, v, t), t, r):
  +h = Nm.Name.hash(k)
  %Equal.sym(Maybe<&2, Od.Fns()>, Nm.Trie.get(Od.Fns(), k, t), Nm.Trie.find(Od.Fns(), t, h, h, k), Np.get.find(Od.Fns(), k, t)) : Swapped(Of(_), Of(v), Nm.Trie.set(Od.Fns(), k, v, t), t, r)
  put.order(t, h, h, k, v, r)

# The cache
# ---------

# the change through a trie in front
def deeper(+t: Trie(), +x: Od.Fns(), +y: Od.Fns(), +a: Od.Fns(), +b: Od.Fns(), +h: Od.Ord(Od.Cat(x, a), Od.Cat(y, b))) -> Od.Ord(Od.Cat(x, Rl.Objects.trie(t, a)), Od.Cat(y, Rl.Objects.trie(t, b))):
  Od.then(Od.Cat(x, Rl.Objects.trie(t, a)), Rl.Objects.trie(t, Od.Cat(x, a)), Od.Cat(y, Rl.Objects.trie(t, b)), trie.past(t, x, a),
    Od.then(Rl.Objects.trie(t, Od.Cat(x, a)), Rl.Objects.trie(t, Od.Cat(y, b)), Od.Cat(y, Rl.Objects.trie(t, b)), trie.order(t, Od.Cat(x, a), Od.Cat(y, b), h),
      Od.sym(Od.Cat(y, Rl.Objects.trie(t, b)), Rl.Objects.trie(t, Od.Cat(y, b)), trie.past(t, y, b))))

# FACT: a change of one home changes only its functions
def homes.set(h: Nt.Home, hs: Rl.Objects(), +v: Maybe<&2, Od.Fns()>, +r: Od.Fns(), d: {Tu.Home.is_def(h) == True{} : Bool}) ->
  Od.Ord(Od.Cat(Of(Hm.Homes.get(Od.Fns(), h, hs)), Rl.Objects.all(Hm.Homes.set(Od.Fns(), h, v, hs), r)), Od.Cat(Of(v), Rl.Objects.all(hs, r))):
  match h hs:
    case Nt.Home.def{Nt.Side.call{}, +k} Hm.Homes{+cs, +vs, +ts}:
      set.order(cs, k, v, Rl.Objects.trie(vs, Rl.Objects.trie(ts, r)))
    case Nt.Home.def{Nt.Side.value{}, +k} Hm.Homes{+cs, +vs, +ts}:
      +s = Rl.Objects.trie(ts, r)
      deeper(cs, Of(Nm.Trie.get(Od.Fns(), k, vs)), Of(v), Rl.Objects.trie(Nm.Trie.set(Od.Fns(), k, v, vs), s), Rl.Objects.trie(vs, s), set.order(vs, k, v, s))
    case Nt.Home.def{Nt.Side.tree{}, +k} Hm.Homes{+cs, +vs, +ts}:
      +x = Of(Nm.Trie.get(Od.Fns(), k, ts))
      +a = Rl.Objects.trie(Nm.Trie.set(Od.Fns(), k, v, ts), r)
      +b = Rl.Objects.trie(ts, r)
      deeper(cs, x, Of(v), Rl.Objects.trie(vs, a), Rl.Objects.trie(vs, b), deeper(vs, x, Of(v), a, b, set.order(ts, k, v, r)))
    case Nt.Home.rt{} +hs0:
      K.ff(Od.Ord(Rl.Objects.all(hs0, r), Od.Cat(Of(v), Rl.Objects.all(hs0, r))), d)

def all.past(hs: Rl.Objects(), +as: Od.Fns(), +r: Od.Fns()) -> Od.Ord(Od.Cat(as, Rl.Objects.all(hs, r)), Rl.Objects.all(hs, Od.Cat(as, r))):
  match hs:
    case Hm.Homes{+cs, +vs, +ts}:
      +a = Rl.Objects.trie(ts, r)
      +b = Rl.Objects.trie(vs, a)
      +c = Rl.Objects.trie(ts, Od.Cat(as, r))
      Od.then(Od.Cat(as, Rl.Objects.trie(cs, b)), Rl.Objects.trie(cs, Od.Cat(as, b)), Rl.Objects.trie(cs, Rl.Objects.trie(vs, c)), trie.past(cs, as, b),
        trie.order(cs, Od.Cat(as, b), Rl.Objects.trie(vs, c), Od.then(Od.Cat(as, b), Rl.Objects.trie(vs, Od.Cat(as, a)), Rl.Objects.trie(vs, c), trie.past(vs, as, a),
          trie.order(vs, Od.Cat(as, a), c, trie.past(ts, as, r)))))

# The walk
# --------

def def.of(h: Nt.Home, +hs: Rl.Objects(), +os: Od.Fns(), +e: {Hm.Homes.get(Od.Fns(), h, hs) == Some{os} : Maybe<&2, Od.Fns()>}) -> {Tu.Home.is_def(h) == True{} : Bool}:
  match h:
    case Nt.Home.def{_, _}:
      {==}
    case Nt.Home.rt{}:
      K.none.some(Od.Fns(), {False{} == True{} : Bool}, os, e)

def take.order(o: Maybe<&2, Od.Fns()>, +h: Nt.Home, +ns: List<&2, Nt.Home>, +hs: Rl.Objects(), +bs: Od.Fns(), +e: {Hm.Homes.get(Od.Fns(), h, hs) == o : Maybe<&2, Od.Fns()>}) ->
  Od.Ord(Rl.Rest.all(Rl.Rest.take(o, h, Rl.Rest{ns, hs, bs})), Rl.Objects.all(hs, bs)):
  match o:
    case None{}:
      Od.refl(Rl.Objects.all(hs, bs))
    case Some{+os}:
      +hs1 = Hm.Homes.set(Od.Fns(), h, None{}, hs)
      Od.then(Rl.Objects.all(hs1, Od.Cat(os, bs)), Od.Cat(os, Rl.Objects.all(hs1, bs)), Rl.Objects.all(hs, bs),
        Od.sym(Od.Cat(os, Rl.Objects.all(hs1, bs)), Rl.Objects.all(hs1, Od.Cat(os, bs)), all.past(hs1, os, bs)),
        (%e : Od.Ord(Od.Cat(Of(_), Rl.Objects.all(hs1, bs)), Rl.Objects.all(hs, bs)); homes.set(h, hs, None{}, bs, def.of(h, hs, os, e))))

def round.order(js: List<&2, Nt.Home>, w: Rl.Rest) -> Od.Ord(Rl.Rest.all(Rl.Rest.round(js, w)), Rl.Rest.all(w)):
  match js w:
    case Nil{} +w0:
      Od.refl(Rl.Rest.all(w0))
    case Con{+h, +rest} Rl.Rest{+ns, +hs, +bs}:
      +o = Hm.Homes.get(Od.Fns(), h, hs)
      +w1 = Rl.Rest.take(o, h, Rl.Rest{ns, hs, bs})
      Od.then(Rl.Rest.all(Rl.Rest.round(rest, w1)), Rl.Rest.all(w1), Rl.Objects.all(hs, bs), round.order(rest, w1), take.order(o, h, ns, hs, bs, {==}))

def go.order(n: Nat, w: Rl.Rest) -> Od.Ord(Rl.Rest.all(Rl.Rest.go(n, w)), Rl.Rest.all(w)):
  match n w:
    case 0n +w0:
      Od.refl(Rl.Rest.all(w0))
    case 1n++m Rl.Rest{Nil{}, +hs, +bs}:
      Od.refl(Rl.Objects.all(hs, bs))
    case 1n++m Rl.Rest{Con{+h, +ns}, +hs, +bs}:
      +w1 = Rl.Rest.round(Con{h, ns}, Rl.Rest{Nil{}, hs, bs})
      Od.then(Rl.Rest.all(Rl.Rest.go(m, w1)), Rl.Rest.all(w1), Rl.Objects.all(hs, bs), go.order(m, w1), round.order(Con{h, ns}, Rl.Rest{Nil{}, hs, bs}))

# LAW: a pack has all functions of the cache
def pack.all(+hs: Rl.Objects(), +count: Nat, +r: Od.Fns()) -> Od.Ord(Rl.Objects.pack(hs, count, r), Rl.Objects.all(hs, r)):
  go.order(1n+count, Rl.Rest{Rl.Bodies.calls(r, Nil{}), hs, r})
