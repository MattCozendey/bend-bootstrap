import Base
import ../../Shared/bittree.bend as Bt
import ../../Shared/leaf.bend as Lf
import ../../Shared/queue.bend as Q
import ./place.bend as Pl

# The first component selects an owner's subtree. The second is relative
# to that owner, so reducing the number of running lanes never renames a root.
type Root is Data:
  Root{owner: U32, offset: U32}

# An owner publishes its own queue at a boundary. Running lanes never
# compete to remove the same entry from a common head.
def Inbox.of(t: Bt.BitTree<Q.Queue<Root>>, i: U32) -> Q.Queue<Root>:
  match i:
    case U32{w}:
      Bt.BitTree.get_or(~Q.Queue<Root>, ~(Q.Queue.empty(~Root)), 32n, w, t)

def Inbox.offer(+t: Bt.BitTree<Q.Queue<Root>>, +i: U32, r: Root) -> Bt.BitTree<Q.Queue<Root>>:
  Bt.BitTree.set32(Q.Queue<Root>, t, i, Q.Queue.push_back(~Root, r, Inbox.of(t, i)))

# Each dispatch pairs a donor i with (i + shift) modulo the number of
# active lanes. No two donors can claim the same idle lane. The host can
# rotate the shift between dispatches. Subtract first to avoid wrapping.
def Peer.to(valid: Bool, +i: U32, shift: U32, +cut: U32) -> Maybe<&2, U32>:
  match valid:
    case False{}:
      None{}
    case True{}:
      Some{Bool.pick(U32, U32.is_lt(i, cut), U32.add(i, shift), U32.sub(i, cut))}

def Peer.at(+width: U32, +shift: U32, +i: U32) -> Maybe<&2, U32>:
  Peer.to(U32.is_lt(i, width) && U32.is_lt(0, shift) && U32.is_lt(shift, width), i, shift, U32.sub(width, shift))

# Only the owner pops its queue. Its offer and remaining queue go to
# different slots of its own next descriptor. The peer reads that offer
# after the boundary, never while the owner is writing it.
type Grant is Data:
  Grant{to: Maybe<&2, Root>, rest: Q.Queue<Root>}

def Grant.give(p: Q.Pop<Root>) -> Grant:
  match p:
    case Q.Pop.none{}:
      Grant{None{}, Q.Queue.empty(~Root)}
    case Q.Pop.some{r, rest}:
      Grant{Some{r}, rest}

def Inbox.grant(free: Bool, q: Q.Queue<Root>) -> Grant:
  match free:
    case True{}:
      Grant.give(Q.Queue.pop_front(~Root, q))
    case False{}:
      Grant{None{}, q}

# Compute both child totals independently. Check each addition before
# using its sum as an address. A failed grant leaves the old layout live.
def Rooms.join(lo: Maybe<&2, Pl.Sums>, hi: Maybe<&2, Pl.Sums>) -> Maybe<&2, Pl.Sums>:
  match lo hi:
    case Some{+a} Some{+b}:
      Bool.pick(Maybe<&2, Pl.Sums>, U32.is_le(Pl.Sums.total(a), U32.sub(U32.not(0), Pl.Sums.total(b))),
        Some{Pl.Sums.join(a, b)}, None{})
    case _ _:
      None{}

def Rooms.sizes(t: Lf.Leaf<U32>) -> Maybe<&2, Pl.Sums>:
  match t:
    case Lf.Leaf.one{n}:
      Some{Pl.Sums.leaf{n}}
    case Lf.Leaf.two{a, b}:
      Rooms.join(Rooms.sizes(a), Rooms.sizes(b))

type Rooms is Data:
  Rooms{first: U32, sizes: Pl.Sums}

def Rooms.fit(+first: U32, +end: U32, sizes: Maybe<&2, Pl.Sums>) -> Maybe<&2, Rooms>:
  match sizes:
    case None{}:
      None{}
    case Some{+t}:
      Bool.pick(Maybe<&2, Rooms>, U32.is_le(first, end) && U32.is_le(Pl.Sums.total(t), U32.sub(end, first)),
        Some{Rooms{first, t}}, None{})

def Rooms.address(r: Rooms, root: Root) -> Maybe<&2, U32>:
  match r root:
    case Rooms{first, +t} Root{i, +offset}:
      +j = U32.to_nat(i)
      +lo = Pl.Sums.at(t, j)
      +hi = Pl.Sums.at(t, 1n+j)
      Bool.pick(Maybe<&2, U32>, U32.is_lt(offset, U32.sub(hi, lo)), Some{U32.add(first, U32.add(lo, offset))}, None{})
