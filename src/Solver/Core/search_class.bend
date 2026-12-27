import Base
import ./store.bend as S
import ./search_kit.bend as K

# Classes
# =======
#
# Classes of terms that are equal, closed under calls (congruence closure). Each link of a class says why its two
# terms are equal, so a path of links gives a proof. Nothing here is trusted (search_kit.bend).
#
# A node is a term of its own number, from 1 on. Its 16 numbers:
#   0 term, 1 the node that stands for its class, 2 the next one of the class, in a ring,
#   3 the node that its link goes to, or 0, 4 why: 0 by evaluation, 1 their parts are equal, 2 by the proof e
#   5 e, 6 the type of the sides of e, 7 1 when e says that this term is the other one, 0 the other way round
#   8 how many nodes the class has, 9 4 times the kind and the quantity, 0 when it has no parts, 10 11 the nodes
#   of its parts (of a successor: how many, and the node), 12 a constructor of the class, or 0
#   13 the name of the def that it is a call of, or 0, 14 the mark of a path, 15 the parts of its last sweep
# 1, 8 and 12 hold for the node that stands for a class.

# a link of a path: the nodes, and why (4 to 7)
type Link is Data:
  Link{a: U32, b: U32, k: U32, e: U32, t: U32, w: U32}

type Links is Type:
  Links{q: K.Q, ls: List<&2, Link>}

# what is left to prove: that two nodes are equal, or each link of a path
type Todo is Data:
  Todo.nodes{a: U32, b: U32}
  Todo.path{ls: List<&2, Link>}

# Nodes
# -----

def At(x: U32, f: U32) -> U32:
  U32.add(U32.add(1024, U32.shln(x, 4n)), f)

def Node.get(q: K.Q, x: U32, f: U32) -> K.Q & U32:
  K.Q.get(q, At(x, f))

def Node.set(q: K.Q, x: U32, f: U32, v: U32) -> K.Q:
  K.Q.set(q, At(x, f), v)

def Node.term(q: K.Q, x: U32) -> K.Q & U32:
  Node.get(q, x, 0)

def Node.root(q: K.Q, x: U32) -> K.Q & U32:
  Node.get(q, x, 1)

def Slot.next(+i: U32) -> U32:
  U32.and(U32.inc(i), 4095)

def Slot.of(+t: U32) -> U32:
  +x = U32.mul(t, 2654435769)
  U32.shrn(x, 20n)

# the node of the term t, or 0
def Find.go(n: Nat, q: K.Q, +t: U32, +i: U32, +stamp: U32) -> K.Q & U32:
  match n:
    case 0n:
      (q, 0)
    case 1n++p:
      K.On(K.Q & U32, K.Q.get(q, U32.add(16385, U32.shl(i))), q => +v =>
      K.If(K.Q & U32, Bool.not(U32.is_eq(U32.shrn(v, 9n), stamp)), q,
        q => (q, 0),
        q => K.On(K.Q & U32, K.Q.get(q, U32.add(16384, U32.shl(i))), q => +u =>
        K.If(K.Q & U32, U32.is_eq(u, t), q,
          q => (q, U32.and(v, 511)),
          q => Find.go(p, q, t, Slot.next(i), stamp)))))

def Find(q: K.Q, +t: U32) -> K.Q & U32:
  K.On(K.Q & U32, K.Q.get(q, K.Reg.stamp()), q => +stamp =>
  Find.go(4096n, q, t, Slot.of(t), stamp))

def Keep.go(n: Nat, q: K.Q, +t: U32, +i: U32, +stamp: U32, +x: U32) -> K.Q:
  match n:
    case 0n:
      q
    case 1n++p:
      K.On(K.Q, K.Q.get(q, U32.add(16385, U32.shl(i))), q => +v =>
      K.If(K.Q, U32.is_eq(U32.shrn(v, 9n), stamp), q,
        q => Keep.go(p, q, t, Slot.next(i), stamp, x),
        q => K.Q.set(K.Q.set(q, U32.add(16384, U32.shl(i)), t), U32.add(16385, U32.shl(i)), U32.or(U32.shln(stamp, 9n), x))))

# Signatures
# ----------
#
# The signature of a class is a mask of the heads of its calls and of the labels of its tuples, a bit for each by a
# hash, so that a law whose side no node of the class can be is passed over with one look (Chain of search_way.bend)

def Sig.bit(+h: U32) -> U32:
  U32.shln(1, U32.to_nat(U32.shrn(U32.mul(h, 2654435769), 27n)))

# a mask that each class has
def Sig.any() -> U32:
  4294967295

# what the node x puts in the signature: a pair with no label puts all, and a node that no call or tuple can be one
# bit, so that each class has some
def Sig.own(q: K.Q, +x: U32) -> K.Q & U32:
  K.On(K.Q & U32, Node.get(q, x, 9), q => +key =>
  K.If(K.Q & U32, U32.is_eq(U32.shrn(key, 2n), 1), q,
    q => K.On(K.Q & U32, Node.get(q, x, 13), q => +h =>
    (q, Sig.bit(h))),
    q => K.On(K.Q & U32, Node.term(q, x), q => +t =>
    K.If(K.Q & U32, Bool.not(S.Ref.is(t, S.K.TUP())), q,
      q => (q, 1),
      q => K.Row(K.Q & U32, q, t, q => _ => +a => _ => _ =>
      (q, Bool.pick(U32, S.Ref.is(a, S.K.LAB()), Sig.bit(S.Ref.at(a)), Sig.any())))))))

# the signature of the ring from x on, until end, after s
def Sig.ring(n: Nat, q: K.Q, +x: U32, +end: U32, +s: U32) -> K.Q & U32:
  match n:
    case 0n:
      (q, Sig.any())
    case 1n++p:
      K.On(K.Q & U32, Sig.own(q, x), q => +o =>
      K.On(K.Q & U32, Node.get(q, x, 2), q => +y =>
      K.If(K.Q & U32, U32.is_eq(y, end), q,
        q => (q, U32.or(s, o)),
        q => Sig.ring(p, q, y, end, U32.or(s, o)))))

# the signature of the class of x; all bits when x is no node
def Sig.of(q: K.Q, +x: U32) -> K.Q & U32:
  K.If(K.Q & U32, K.is_none(x), q,
    q => (q, Sig.any()),
    q => Sig.ring(64n, q, x, x, 0))

# the signatures of the classes of the last three arguments of the calls of a class, the last one first, each for all
# the calls at once
type Args is Type:
  Args{q: K.Q, a: U32, b: U32, c: U32}

def Args.on(-R: Type, r: Args, k: K.Q -> U32 -> U32 -> U32 -> R) -> R:
  match r:
    case Args{q, a, b, c}:
      k(q, a, b, c)

# the node x, a call, adds the classes of its arguments to the signatures, from the last one on
def Args.call(n: Nat, q: K.Q, +x: U32, +i: U32, +a: U32, +b: U32, +c: U32) -> Args:
  match n:
    case 0n:
      Args{q, a, b, c}
    case 1n++p:
      K.On(Args, Node.get(q, x, 9), q => +key =>
      K.If(Args, Bool.not(U32.is_eq(U32.shrn(key, 2n), 1)), q,
        q => Args{q, a, b, c},
        q => K.On(Args, Node.get(q, x, 10), q => +f =>
        K.On(Args, Node.get(q, x, 11), q => +y =>
        K.On(Args, Sig.of(q, y), q => +s =>
        Args.call(p, q, f, U32.inc(i), Bool.pick(U32, U32.is_eq(i, 0), U32.or(a, s), a), Bool.pick(U32, U32.is_eq(i, 1), U32.or(b, s), b), Bool.pick(U32, U32.is_eq(i, 2), U32.or(c, s), c)))))))

# the signatures of the arguments of the calls of the ring from x on, until end
def Args.ring(n: Nat, q: K.Q, +x: U32, +end: U32, +a: U32, +b: U32, +c: U32) -> Args:
  match n:
    case 0n:
      Args{q, Sig.any(), Sig.any(), Sig.any()}
    case 1n++p:
      Args.on(Args, Args.call(3n, q, x, 0, a, b, c), q => +a => +b => +c =>
      K.On(Args, Node.get(q, x, 2), q => +y =>
      K.If(Args, U32.is_eq(y, end), q,
        q => Args{q, a, b, c},
        q => Args.ring(p, q, y, end, a, b, c))))

# the signatures of the arguments of the calls of the class of x; all of them when x is no node
def Args.of(q: K.Q, +x: U32) -> Args:
  K.If(Args, K.is_none(x), q,
    q => Args{q, Sig.any(), Sig.any(), Sig.any()},
    q => Args.ring(64n, q, x, x, 0, 0, 0))

# a new node
def Node.new(q: K.Q, +t: U32, +key: U32, +a: U32, +b: U32, +head: U32) -> K.Q & U32:
  K.On(K.Q & U32, K.Q.get(K.Q.tick(q), K.Reg.nodes()), q => +n =>
  K.On(K.Q & U32, K.Q.get(q, K.Reg.most()), q => +most =>
  K.If(K.Q & U32, U32.is_le(most, n), q,
    q => (q, 0),
    q => +x = U32.inc(n)
    K.On(K.Q & U32, K.Q.get(q, K.Reg.stamp()), q => +stamp =>
    +con = Bool.pick(U32, K.is_con(t), x, 0)
    q = Node.set(Node.set(Node.set(Node.set(q, x, 0, t), x, 1, x), x, 2, x), x, 3, 0)
    q = Node.set(Node.set(Node.set(Node.set(q, x, 8, 1), x, 9, key), x, 10, a), x, 11, b)
    q = Node.set(Node.set(Node.set(Node.set(q, x, 12, con), x, 13, head), x, 14, 0), x, 15, 0)
    (K.Q.set(K.Q.set(Keep.go(4096n, q, t, Slot.of(t), stamp, x), K.Reg.nodes(), x), K.Reg.dirty(), 1), x)))))

# a value of the book with no index in it, such as the literal of a word: one node, as its parts would fill the classes
def Is.constant(+t: U32) -> Bool:
  Bool.and(S.Ref.is_closed(t), U32.is_lt(t, 2147483648))

# the node of t, which is a new one when there is none. 0: there is no room
def Add(n: Nat, q: K.Q, +t: U32) -> K.Q & U32:
  match n:
    case 0n:
      (q, 0)
    case 1n++p:
      K.On(K.Q & U32, Find(q, t), q => +old =>
      K.If(K.Q & U32, K.is_some(old), q,
        q => (q, old),
        q => K.On(K.Q & U32, K.Q.get(q, K.Reg.nodes()), q => +n =>
        K.On(K.Q & U32, K.Q.get(q, K.Reg.most()), q => +most =>
        K.If(K.Q & U32, U32.is_le(most, n), q,
          q => (q, 0),
          q => K.If(K.Q & U32, K.is_call(t), q,
            q => K.Row(K.Q & U32, q, t, q => +u => +f => +x => _ =>
            K.On(K.Q & U32, Add(p, q, x), q => +b =>
            K.On(K.Q & U32, Add(p, q, f), q => +a =>
            K.On(K.Q & U32, Node.get(q, a, 13), q => +head =>
            K.If(K.Q & U32, Bool.or(K.is_none(a), K.is_none(b)), q,
              q => (q, 0),
              q => Node.new(q, t, U32.or(4, u), a, b, head)))))),
            q => K.If(K.Q & U32, Bool.and(S.Ref.is(t, S.K.TUP()), Bool.not(Is.constant(t))), q,
              q => K.Row(K.Q & U32, q, t, q => +u => +x => +y => _ =>
              K.On(K.Q & U32, Add(p, q, x), q => +a =>
              K.On(K.Q & U32, Add(p, q, y), q => +b =>
              K.If(K.Q & U32, Bool.or(K.is_none(a), K.is_none(b)), q,
                q => (q, 0),
                q => Node.new(q, t, U32.or(52, u), a, b, 0))))),
              q => K.If(K.Q & U32, S.Ref.is(t, S.K.SUC()), q,
                q => K.Row(K.Q & U32, q, t, q => _ => +k => +x => _ =>
                K.On(K.Q & U32, Add(p, q, x), q => +b =>
                K.If(K.Q & U32, K.is_none(b), q,
                  q => (q, 0),
                  q => Node.new(q, t, 56, k, b, 0)))),
                q => Node.new(q, t, 0, 0, 0, Bool.pick(U32, S.Ref.is(t, S.K.REF()), S.Ref.at(t), 0))))))))))

# Joining
# -------

# the links from x on turn round, and x gets the link to b
def Turn(n: Nat, q: K.Q, +x: U32, +b: U32, +k: U32, +e: U32, +t: U32, +w: U32) -> K.Q:
  match n:
    case 0n:
      q
    case 1n++p:
      K.On(K.Q, Node.get(q, x, 3), q => +b2 =>
      K.On(K.Q, Node.get(q, x, 4), q => +k2 =>
      K.On(K.Q, Node.get(q, x, 5), q => +e2 =>
      K.On(K.Q, Node.get(q, x, 6), q => +t2 =>
      K.On(K.Q, Node.get(q, x, 7), q => +w2 =>
      q = Node.set(Node.set(Node.set(Node.set(Node.set(q, x, 3, b), x, 4, k), x, 5, e), x, 6, t), x, 7, w)
      K.If(K.Q, K.is_none(b2), q,
        q => q,
        q => Turn(p, q, b2, x, k2, e2, t2, U32.sub(1, w2))))))))

# each node of the ring from x on until end gets the class r
def Name(n: Nat, q: K.Q, +x: U32, +end: U32, +r: U32) -> K.Q:
  match n:
    case 0n:
      q
    case 1n++p:
      K.On(K.Q, Node.get(q, x, 2), q => +y =>
      q = Node.set(q, x, 1, r)
      K.If(K.Q, U32.is_eq(y, end), q,
        q => q,
        q => Name(p, q, y, end, r)))

# the class of x goes into that of y
def Join.go(q: K.Q, +x: U32, +y: U32, +rx: U32, +ry: U32, +size: U32, +k: U32, +e: U32, +t: U32, +w: U32) -> K.Q:
  q = Name(1024n, Turn(1024n, q, x, y, k, e, t, w), x, x, ry)
  K.On(K.Q, Node.get(q, x, 2), q => +nx =>
  K.On(K.Q, Node.get(q, y, 2), q => +ny =>
  K.On(K.Q, Node.get(q, rx, 12), q => +cx =>
  K.On(K.Q, Node.get(q, ry, 12), q => +cy =>
  q = Node.set(Node.set(Node.set(q, x, 2, ny), y, 2, nx), ry, 8, size)
  K.Q.set(Node.set(q, ry, 12, Bool.pick(U32, K.is_none(cy), cx, cy)), K.Reg.dirty(), 1)))))

# x and y are equal, and why. 1 when that is new
def Join(q: K.Q, +x: U32, +y: U32, +k: U32, +e: U32, +t: U32) -> K.Q & U32:
  K.If(K.Q & U32, Bool.or(K.is_none(x), K.is_none(y)), q,
    q => (q, 0),
    q => K.On(K.Q & U32, Node.root(q, x), q => +rx =>
    K.On(K.Q & U32, Node.root(q, y), q => +ry =>
    K.If(K.Q & U32, U32.is_eq(rx, ry), q,
      q => (q, 0),
      q => K.On(K.Q & U32, Node.get(q, rx, 8), q => +nx =>
      K.On(K.Q & U32, Node.get(q, ry, 8), q => +ny =>
      K.If(K.Q & U32, U32.is_lt(ny, nx), q,
        q => (Join.go(q, y, x, ry, rx, U32.add(nx, ny), k, e, t, 0), 1),
        q => (Join.go(q, x, y, rx, ry, U32.add(nx, ny), k, e, t, 1), 1))))))))

def Same(q: K.Q, +x: U32, +y: U32) -> K.Q & U32:
  K.If(K.Q & U32, Bool.or(K.is_none(x), K.is_none(y)), q,
    q => (q, 0),
    q => K.On(K.Q & U32, Node.root(q, x), q => +rx =>
    K.On(K.Q & U32, Node.root(q, y), q => +ry =>
    (q, Bool.pick(U32, U32.is_eq(rx, ry), 1, 0)))))

# the node of t, with its normal form in its class
def Put(q: K.Q, +t: U32) -> K.Q & U32:
  K.On(K.Q & U32, Add(64n, q, t), q => +x =>
  K.On(K.Q & U32, K.Q.norm(q, t), q => +v =>
  K.On(K.Q & U32, Add(64n, q, v), q => +y =>
  K.On(K.Q & U32, Join(q, x, y, 0, 0, 0), q => _ =>
  (q, x)))))

# the node of t, with the normal form of t and of each call in it, down to n levels, in their classes: a law whose side
# is the body of a call that t has then matches t
def Put.deep(n: Nat, q: K.Q, +t: U32) -> K.Q & U32:
  match n:
    case 0n:
      Put(q, t)
    case 1n++p:
      K.If(K.Q & U32, Bool.not(Bool.or(K.is_call(t), S.Ref.is(t, S.K.TUP()))), q,
        q => Put(q, t),
        q => K.Row(K.Q & U32, q, t, q => _ => +a => +b => _ =>
        K.On(K.Q & U32, Put.deep(p, q, b), q => _ =>
        K.On(K.Q & U32, K.If(K.Q & U32, K.is_call(t), q, q => (q, 0), q => Put.deep(p, q, a)), q => _ =>
        Put(q, t)))))

# Closure
# -------

# a node of the parts key, which is x when there was none
def Call.go(n: Nat, q: K.Q, +key: U32, +i: U32, +stamp: U32, +x: U32) -> K.Q & U32:
  match n:
    case 0n:
      (q, x)
    case 1n++p:
      K.On(K.Q & U32, K.Q.get(q, U32.add(32769, U32.shl(i))), q => +v =>
      K.If(K.Q & U32, Bool.not(U32.is_eq(U32.shrn(v, 9n), stamp)), q,
        q => (K.Q.set(K.Q.set(q, U32.add(32768, U32.shl(i)), key), U32.add(32769, U32.shl(i)), U32.or(U32.shln(stamp, 9n), x)), x),
        q => K.On(K.Q & U32, K.Q.get(q, U32.add(32768, U32.shl(i))), q => +u =>
        K.If(K.Q & U32, U32.is_eq(u, key), q,
          q => (q, U32.and(v, 511)),
          q => Call.go(p, q, key, Slot.next(i), stamp, x)))))

# the nodes from x on
def Sweep(n: Nat, q: K.Q, +x: U32, +most: U32, +stamp: U32) -> K.Q:
  match n:
    case 0n:
      q
    case 1n++p:
      K.If(K.Q, U32.is_lt(most, x), q,
        q => q,
        q => K.On(K.Q, Node.get(q, x, 9), q => +key =>
        K.If(K.Q, K.is_none(key), q,
          q => Sweep(p, q, U32.inc(x), most, stamp),
          q => K.On(K.Q, Node.get(q, x, 10), q => +a =>
          K.On(K.Q, Node.get(q, x, 11), q => +b =>
          K.On(K.Q, Node.root(q, b), q => +rb =>
          K.On(K.Q, Node.root(q, Bool.pick(U32, U32.is_eq(key, 56), 0, a)), q => +ra =>
          K.If(K.Q, Bool.and(U32.is_eq(key, 56), U32.is_lt(511, a)), q,
            q => Sweep(p, q, U32.inc(x), most, stamp),
            q => +parts = U32.or(U32.shln(key, 18n), U32.or(U32.shln(Bool.pick(U32, U32.is_eq(key, 56), a, ra), 9n), rb))
            # a node whose parts are of the classes of its last sweep is in the finder of calls already
            K.On(K.Q, Node.get(q, x, 15), q => +had =>
            K.If(K.Q, U32.is_eq(had, parts), q,
              q => Sweep(p, q, U32.inc(x), most, stamp),
              q => K.On(K.Q, Call.go(4096n, K.Q.tick(Node.set(q, x, 15, parts)), parts, Slot.of(parts), stamp, x), q => +y =>
              K.On(K.Q, Join(q, x, y, 1, 0, 0), q => _ =>
              Sweep(p, q, U32.inc(x), most, stamp)))))))))))))

# calls whose parts are equal are equal
def Close.go(n: Nat, q: K.Q) -> K.Q:
  match n:
    case 0n:
      q
    case 1n++p:
      K.On(K.Q, K.Q.get(q, K.Reg.dirty()), q => +dirty =>
      K.If(K.Q, K.is_none(dirty), q,
        q => q,
        q => K.On(K.Q, K.Q.get(q, K.Reg.calls()), q => +calls =>
        K.On(K.Q, K.Q.get(q, K.Reg.nodes()), q => +most =>
        Close.go(p, Sweep(1024n, K.Q.set(q, K.Reg.dirty(), 0), 1, most, calls))))))

def Close(q: K.Q) -> K.Q:
  Close.go(64n, q)

# no nodes
def Clear(q: K.Q) -> K.Q:
  K.On(K.Q, K.Q.get(q, K.Reg.stamp()), q => +stamp =>
  K.On(K.Q, K.Q.get(q, K.Reg.calls()), q => +calls =>
  Node.set(Node.set(K.Q.set(K.Q.set(K.Q.set(K.Q.set(q, K.Reg.calls(), U32.inc(calls)), K.Reg.stamp(), U32.inc(stamp)), K.Reg.nodes(), 0), K.Reg.dirty(), 0), 0, 13, 0), 0, 1, 0)))

# Paths
# -----

def Links.on(-R: Type, r: Links, k: K.Q -> List<&2, Link> -> R) -> R:
  match r:
    case Links{q, ls}:
      k(q, ls)

def Up(n: Nat, q: K.Q, +x: U32, +mark: U32) -> K.Q:
  match n:
    case 0n:
      q
    case 1n++p:
      K.If(K.Q, K.is_none(x), q,
        q => q,
        q => K.On(K.Q, Node.get(q, x, 3), q => +y =>
        Up(p, Node.set(q, x, 14, mark), y, mark)))

def Link.of(q: K.Q, +x: U32, turned: Bool, +ls: List<&2, Link>) -> Links:
  K.On(Links, Node.get(q, x, 3), q => +y =>
  K.On(Links, Node.get(q, x, 4), q => +k =>
  K.On(Links, Node.get(q, x, 5), q => +e =>
  K.On(Links, Node.get(q, x, 6), q => +t =>
  K.On(Links, Node.get(q, x, 7), q => +w =>
  Links{q, Con{Bool.pick(Link, turned, Link{y, x, k, e, t, U32.sub(1, w)}, Link{x, y, k, e, t, w}), ls}})))))

# the path to y from the first node above it that has the mark; that node first
def Down(n: Nat, r: Links, +y: U32, +mark: U32) -> Links:
  match n r:
    case 0n r:
      r
    case 1n++p Links{q, +ls}:
      K.On(Links, Node.get(q, y, 14), q => +m =>
      K.On(Links, Node.get(q, y, 3), q => +z =>
      K.If(Links, Bool.or(U32.is_eq(m, mark), K.is_none(z)), q,
        q => Links{q, ls},
        q => Down(p, Link.of(q, y, True{}, ls), z, mark))))

# the links from x to the node top, the last one first
def Rise(n: Nat, r: Links, +x: U32, +top: U32) -> Links:
  match n r:
    case 0n r:
      r
    case 1n++p Links{q, +ls}:
      K.On(Links, Node.get(q, x, 3), q => +z =>
      K.If(Links, Bool.or(U32.is_eq(x, top), K.is_none(z)), q,
        q => Links{q, ls},
        q => Rise(p, Link.of(q, x, False{}, ls), z, top)))

# where a path to y begins
def Links.start(ls: List<&2, Link>, y: U32) -> U32:
  match ls:
    case Nil{}:
      y
    case Con{Link{a, _, _, _, _, _}, _}:
      a

def Back(ls: List<&2, Link>, ys: List<&2, Link>) -> List<&2, Link>:
  match ls:
    case Nil{}:
      ys
    case Con{l, rest}:
      Back(rest, Con{l, ys})

# the links from x to y, which are of one class
def Path(q: K.Q, +x: U32, +y: U32) -> Links:
  K.On(Links, K.Q.get(q, K.Reg.marks()), q => +c =>
  +mark = U32.inc(c)
  q = Up(1024n, K.Q.set(q, K.Reg.marks(), mark), x, mark)
  Links.on(Links, Down(1024n, Links{q, Nil{}}, y, mark), q => +down =>
  Links.on(Links, Rise(1024n, Links{q, Nil{}}, x, Links.start(down, y)), q => +up =>
  Links{q, Back(up, down)})))

# Proofs
# ------

# the place of a part, in a term around it
def HOLE() -> U32:
  S.Ref.free(16000000)

# {b == a : t} from e: {a == b : t}
def Turned(q: K.Q, +e: U32, +a: U32, +b: U32, +t: U32) -> K.Q & U32:
  K.On(K.Q & U32, K.Q.three(q, S.K.EQL(), S.Ref.var(1), a, t, 0), q => +p =>
  K.On(K.Q & U32, K.Q.rwt(q, e, p, S.RFL()), q => +r =>
  K.On(K.Q & U32, K.Q.eql(q, b, a, t), q => +y =>
  K.Q.ann(q, r, y))))

# f proves {c(b) == y : d}; the result proves {c(a) == y : d}
def Step(q: K.Q, l: Link, +c: U32, +y: U32, +d: U32, +f: U32) -> K.Q & U32:
  match l:
    case Link{a, b, _, +e, +t, w}:
      K.On(K.Q & U32, Node.term(q, a), q => +x =>
      K.On(K.Q & U32, Node.term(q, b), q => +z =>
      K.On(K.Q & U32, Bool.pick(K.Q -> K.Q & U32, U32.is_eq(w, 1), q => Turned(q, e, x, z, t), q => (q, e))(q), q => +e2 =>
      K.On(K.Q & U32, K.Q.swap(q, c, HOLE(), S.Ref.var(1)), q => +c1 =>
      K.On(K.Q & U32, K.Q.three(q, S.K.EQL(), c1, y, d, 0), q => +p =>
      K.Q.rwt(q, e2, p, f))))))

# f proves {c(b) == y : d}, for the last node b of todo; the result proves {c(a) == y : d} for its first node a
def Prove(n: Nat, q: K.Q, todo: Todo, +c: U32, +y: U32, +d: U32, +f: U32) -> K.Q & U32:
  match n todo:
    case 0n _:
      (q, f)
    case 1n++p Todo.nodes{+a, +b}:
      K.If(K.Q & U32, U32.is_eq(a, b), q,
        q => (q, f),
        q => Links.on(K.Q & U32, Path(q, a, b), q => +ls =>
        Prove(p, q, Todo.path{ls}, c, y, d, f)))
    case 1n++p Todo.path{Nil{}}:
      (q, f)
    case 1n++p Todo.path{Con{Link{+a, +b, +k, +e, +t, +w}, +rest}}:
      K.On(K.Q & U32, Prove(p, q, Todo.path{rest}, c, y, d, f), q => +g =>
      K.If(K.Q & U32, K.is_none(k), q,
        q => (q, g),
        q => K.If(K.Q & U32, U32.is_eq(k, 2), q,
          q => Step(q, Link{a, b, k, e, t, w}, c, y, d, g),
          q => K.On(K.Q & U32, Node.get(q, a, 9), q => +key =>
          K.On(K.Q & U32, Node.get(q, a, 10), q => +a1 =>
          K.On(K.Q & U32, Node.get(q, a, 11), q => +a2 =>
          K.On(K.Q & U32, Node.get(q, b, 10), q => +b1 =>
          K.On(K.Q & U32, Node.get(q, b, 11), q => +b2 =>
          +u = U32.and(key, 3)
          K.If(K.Q & U32, U32.is_eq(key, 56), q,
            q => K.On(K.Q & U32, K.Q.suc(q, a1, HOLE()), q => +z =>
            K.On(K.Q & U32, K.Q.swap(q, c, HOLE(), z), q => +c2 =>
            Prove(p, q, Todo.nodes{a2, b2}, c2, y, d, g))),
            q => K.On(K.Q & U32, Node.term(q, a2), q => +x2 =>
            K.On(K.Q & U32, Node.term(q, b1), q => +y1 =>
            K.On(K.Q & U32, Bool.pick(K.Q -> K.Q & U32, U32.is_lt(key, 8), q => K.Q.app(q, u, y1, HOLE()), q => K.Q.tup(q, u, y1, HOLE()))(q), q => +z2 =>
            K.On(K.Q & U32, K.Q.swap(q, c, HOLE(), z2), q => +c2 =>
            K.On(K.Q & U32, Prove(p, q, Todo.nodes{a2, b2}, c2, y, d, g), q => +h =>
            K.On(K.Q & U32, Bool.pick(K.Q -> K.Q & U32, U32.is_lt(key, 8), q => K.Q.app(q, u, HOLE(), x2), q => K.Q.tup(q, u, HOLE(), x2))(q), q => +z1 =>
            K.On(K.Q & U32, K.Q.swap(q, c, HOLE(), z1), q => +c1 =>
            Prove(p, q, Todo.nodes{a1, b1}, c1, y, d, h)))))))))))))))))

# a proof of {a == b : d} for two nodes of one class
def Equal(q: K.Q, +a: U32, +b: U32, +d: U32) -> K.Q & U32:
  K.On(K.Q & U32, Node.term(q, b), q => +y =>
  Prove(20000n, q, Todo.nodes{a, b}, HOLE(), y, d, S.RFL()))
