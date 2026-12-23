import Base
import ../../Book/impl.bend as Bk
import ../impl.bend as S
import ./array.bend as Ar
import ./impl.bend as St
import ./intern.bend as In

# Books: open and edit
# ====================
#
# Part 3 of the store operations: Store.open and Store.edit with the types of Law.Keeps.
# - Slots (4-way persistent radix map on U32): O(log N) <= 16 steps for get/set/del.
# - Order (4-way MSB-first persistent radix trie on place): O(log N) <= 32 steps for
#   max/prev/set/del, keeping Order as the exact inverse of BookEntry.place.
# - Renumbering happens only when a place gap closes (at worst after ~16 consecutive inserts
#   at the exact same gap on a 20,000-def book), in one stack-safe in-order walk of Order
#   leaving >= 2 spacing everywhere (even at 2^31 defs).
# - All loops over a book's defs use O(1) host stack (tail-recursive or Loop.deep).

# Slots (4-way persistent radix map on U32)
# -----------------------------------------

def Slots.code.if(zero: Bool, k: U32) -> Nat:
  match zero:
    case True{}:
      0n
    case False{}:
      1n+U32.to_nat(U32.and(k, 3))

def Slots.code(+k: U32) -> Nat:
  Slots.code.if(U32.is_zero(k), k)

def Slots.get.go(-V: Data, m: St.Slots<V>, c: Nat, +r: U32) -> Maybe<&2, V>:
  match m c:
    case St.Slots.empty{} _:
      None{}
    case St.Slots.node{val, _, _, _, _} 0n:
      val
    case St.Slots.node{_, a, _, _, _} 1n:
      Slots.get.go(V, a, Slots.code(r), U32.shrn(r, 2n))
    case St.Slots.node{_, _, b, _, _} 2n:
      Slots.get.go(V, b, Slots.code(r), U32.shrn(r, 2n))
    case St.Slots.node{_, _, _, x, _} 3n:
      Slots.get.go(V, x, Slots.code(r), U32.shrn(r, 2n))
    case St.Slots.node{_, _, _, _, y} _:
      Slots.get.go(V, y, Slots.code(r), U32.shrn(r, 2n))

def Slots.get(-V: Data, m: St.Slots<V>, +k: U32) -> Maybe<&2, V>:
  Slots.get.go(V, m, Slots.code(k), U32.shrn(k, 2n))

def Slots.mk(
  -V: Data,
  val: Maybe<&2, V>,
  a: St.Slots<V>,
  b: St.Slots<V>,
  c: St.Slots<V>,
  d: St.Slots<V>
) -> St.Slots<V>:
  match val a b c d:
    case None{} St.Slots.empty{} St.Slots.empty{} St.Slots.empty{} St.Slots.empty{}:
      St.Slots.empty{}
    case v x y z w:
      St.Slots.node{v, x, y, z, w}

def Slots.set.go(
  -V: Data,
  steps: Nat,
  m: St.Slots<V>,
  c: Nat,
  +r: U32,
  v: Maybe<&2, V>
) -> St.Slots<V>:
  match steps m c:
    case 0n u _:
      u
    case 1n+_ St.Slots.empty{} 0n:
      Slots.mk(V, v, St.Slots.empty{}, St.Slots.empty{}, St.Slots.empty{}, St.Slots.empty{})
    case 1n+s St.Slots.empty{} 1n:
      Slots.mk(
        V,
        None{},
        Slots.set.go(V, s, St.Slots.empty{}, Slots.code(r), U32.shrn(r, 2n), v),
        St.Slots.empty{},
        St.Slots.empty{},
        St.Slots.empty{}
      )
    case 1n+s St.Slots.empty{} 2n:
      Slots.mk(
        V,
        None{},
        St.Slots.empty{},
        Slots.set.go(V, s, St.Slots.empty{}, Slots.code(r), U32.shrn(r, 2n), v),
        St.Slots.empty{},
        St.Slots.empty{}
      )
    case 1n+s St.Slots.empty{} 3n:
      Slots.mk(
        V,
        None{},
        St.Slots.empty{},
        St.Slots.empty{},
        Slots.set.go(V, s, St.Slots.empty{}, Slots.code(r), U32.shrn(r, 2n), v),
        St.Slots.empty{}
      )
    case 1n+s St.Slots.empty{} _:
      Slots.mk(
        V,
        None{},
        St.Slots.empty{},
        St.Slots.empty{},
        St.Slots.empty{},
        Slots.set.go(V, s, St.Slots.empty{}, Slots.code(r), U32.shrn(r, 2n), v)
      )
    case 1n+_ St.Slots.node{_, a, b, x, y} 0n:
      Slots.mk(V, v, a, b, x, y)
    case 1n+s St.Slots.node{w, a, b, x, y} 1n:
      Slots.mk(V, w, Slots.set.go(V, s, a, Slots.code(r), U32.shrn(r, 2n), v), b, x, y)
    case 1n+s St.Slots.node{w, a, b, x, y} 2n:
      Slots.mk(V, w, a, Slots.set.go(V, s, b, Slots.code(r), U32.shrn(r, 2n), v), x, y)
    case 1n+s St.Slots.node{w, a, b, x, y} 3n:
      Slots.mk(V, w, a, b, Slots.set.go(V, s, x, Slots.code(r), U32.shrn(r, 2n), v), y)
    case 1n+s St.Slots.node{w, a, b, x, y} _:
      Slots.mk(V, w, a, b, x, Slots.set.go(V, s, y, Slots.code(r), U32.shrn(r, 2n), v))

# set or clear key k in a 4-way radix map (17 steps covers all 16 two-bit chunks + root)
def Slots.set(-V: Data, m: St.Slots<V>, +k: U32, v: Maybe<&2, V>) -> St.Slots<V>:
  Slots.set.go(V, 17n, m, Slots.code(k), U32.shrn(k, 2n), v)

def Slots.put(-V: Data, m: St.Slots<V>, k: U32, v: V) -> St.Slots<V>:
  Slots.set(V, m, k, Some{v})

def Slots.del(-V: Data, m: St.Slots<V>, k: U32) -> St.Slots<V>:
  Slots.set(V, m, k, None{})

# Order (4-way MSB-first persistent radix trie on place: U32 -> name id)
# ----------------------------------------------------------------------

def Order.mk(a: St.Order, b: St.Order, c: St.Order, d: St.Order) -> St.Order:
  match a b c d:
    case St.Order.empty{} St.Order.empty{} St.Order.empty{} St.Order.empty{}:
      St.Order.empty{}
    case St.Order.leaf{p, n} St.Order.empty{} St.Order.empty{} St.Order.empty{}:
      St.Order.leaf{p, n}
    case St.Order.empty{} St.Order.leaf{p, n} St.Order.empty{} St.Order.empty{}:
      St.Order.leaf{p, n}
    case St.Order.empty{} St.Order.empty{} St.Order.leaf{p, n} St.Order.empty{}:
      St.Order.leaf{p, n}
    case St.Order.empty{} St.Order.empty{} St.Order.empty{} St.Order.leaf{p, n}:
      St.Order.leaf{p, n}
    case w x y z:
      St.Order.node{w, x, y, z}

# place one leaf into an empty node at its 2-bit tag
def Order.one(tag: Nat, leaf: St.Order) -> St.Order:
  match tag:
    case 0n:
      St.Order.node{leaf, St.Order.empty{}, St.Order.empty{}, St.Order.empty{}}
    case 1n:
      St.Order.node{St.Order.empty{}, leaf, St.Order.empty{}, St.Order.empty{}}
    case 2n:
      St.Order.node{St.Order.empty{}, St.Order.empty{}, leaf, St.Order.empty{}}
    case _:
      St.Order.node{St.Order.empty{}, St.Order.empty{}, St.Order.empty{}, leaf}

def Order.set.leaf(same: Bool, p: U32, nid: U32, split: Unit -> St.Order) -> St.Order:
  match same:
    case True{}:
      St.Order.leaf{p, nid}
    case False{}:
      split(Unit{})

def Order.set.branch(
  tag: Nat,
  a: St.Order,
  b: St.Order,
  c: St.Order,
  d: St.Order,
  go: St.Order -> St.Order
) -> St.Order:
  match tag:
    case 0n:
      St.Order.node{go(a), b, c, d}
    case 1n:
      St.Order.node{a, go(b), c, d}
    case 2n:
      St.Order.node{a, b, go(c), d}
    case _:
      St.Order.node{a, b, c, go(d)}

def Order.set.split.on(
  tag_p: Nat,
  p: U32,
  nid: U32,
  go: St.Order -> St.Order,
  one: St.Order
) -> St.Order:
  match one:
    case St.Order.node{a, b, c, d}:
      Order.set.branch(tag_p, a, b, c, d, go)
    case _:
      St.Order.leaf{p, nid}

def Order.set.split(
  tag_q: Nat,
  tag_p: Nat,
  q: U32,
  qn: U32,
  p: U32,
  nid: U32,
  go: St.Order -> St.Order
) -> St.Order:
  Order.set.split.on(tag_p, p, nid, go, Order.one(tag_q, St.Order.leaf{q, qn}))

def Order.set.go(steps: Nat, +used: Nat, o: St.Order, +p: U32, +nid: U32, +rem: U32) -> St.Order:
  match steps o:
    case 0n _:
      St.Order.leaf{p, nid}
    case 1n+_ St.Order.empty{}:
      St.Order.leaf{p, nid}
    case 1n+s St.Order.leaf{+q, qn}:
      Order.set.leaf(
        U32.is_eq(q, p),
        p,
        nid,
        u => Order.set.split(
          U32.to_nat(U32.shrn(U32.shln(q, used), 30n)),
          U32.to_nat(U32.shrn(rem, 30n)),
          q,
          qn,
          p,
          nid,
          child => Order.set.go(s, 2n+used, child, p, nid, U32.shln(rem, 2n))
        )
      )
    case 1n+s St.Order.node{a, b, c, d}:
      Order.set.branch(
        U32.to_nat(U32.shrn(rem, 30n)),
        a,
        b,
        c,
        d,
        child => Order.set.go(s, 2n+used, child, p, nid, U32.shln(rem, 2n))
      )

def Order.set(o: St.Order, +p: U32, nid: U32) -> St.Order:
  Order.set.go(16n, 0n, o, p, nid, p)

def Order.del.leaf(same: Bool, q: U32, qn: U32) -> St.Order:
  match same:
    case True{}:
      St.Order.empty{}
    case False{}:
      St.Order.leaf{q, qn}

def Order.del.go(o: St.Order, +p: U32, tag: Nat, +rem: U32) -> St.Order:
  match o tag:
    case St.Order.empty{} _:
      St.Order.empty{}
    case St.Order.leaf{+q, qn} _:
      Order.del.leaf(U32.is_eq(q, p), q, qn)
    case St.Order.node{a, b, c, d} 0n:
      Order.mk(Order.del.go(a, p, U32.to_nat(U32.shrn(rem, 30n)), U32.shln(rem, 2n)), b, c, d)
    case St.Order.node{a, b, c, d} 1n:
      Order.mk(a, Order.del.go(b, p, U32.to_nat(U32.shrn(rem, 30n)), U32.shln(rem, 2n)), c, d)
    case St.Order.node{a, b, c, d} 2n:
      Order.mk(a, b, Order.del.go(c, p, U32.to_nat(U32.shrn(rem, 30n)), U32.shln(rem, 2n)), d)
    case St.Order.node{a, b, c, d} _:
      Order.mk(a, b, c, Order.del.go(d, p, U32.to_nat(U32.shrn(rem, 30n)), U32.shln(rem, 2n)))

def Order.del(o: St.Order, +p: U32) -> St.Order:
  Order.del.go(o, p, U32.to_nat(U32.shrn(p, 30n)), U32.shln(p, 2n))

def Maybe.or_else(a: Maybe<&2, U32>, b: Unit -> Maybe<&2, U32>) -> Maybe<&2, U32>:
  match a:
    case Some{x}:
      Some{x}
    case None{}:
      b(Unit{})

# greatest place in o (at most 16 steps on pruned trees, sound on any Order tree)
def Order.max(o: St.Order) -> Maybe<&2, U32>:
  match o:
    case St.Order.empty{}:
      None{}
    case St.Order.leaf{p, _}:
      Some{p}
    case St.Order.node{a, b, c, d}:
      Maybe.or_else(
        Order.max(d),
        u => Maybe.or_else(Order.max(c), v => Maybe.or_else(Order.max(b), w => Order.max(a)))
      )

def Order.prev.leaf(lt: Bool, q: U32) -> Maybe<&2, U32>:
  match lt:
    case True{}:
      Some{q}
    case False{}:
      None{}

# greatest place strictly below target in o (at most 32 steps on pruned trees, sound on any Order)
def Order.prev.go(o: St.Order, +target: U32, tag: Nat, +rem: U32) -> Maybe<&2, U32>:
  match o tag:
    case St.Order.empty{} _:
      None{}
    case St.Order.leaf{+q, _} _:
      Order.prev.leaf(U32.is_lt(q, target), q)
    case St.Order.node{a, _, _, _} 0n:
      Order.prev.go(a, target, U32.to_nat(U32.shrn(rem, 30n)), U32.shln(rem, 2n))
    case St.Order.node{a, b, _, _} 1n:
      Maybe.or_else(
        Order.prev.go(b, target, U32.to_nat(U32.shrn(rem, 30n)), U32.shln(rem, 2n)),
        u => Order.max(a)
      )
    case St.Order.node{a, b, c, _} 2n:
      Maybe.or_else(
        Order.prev.go(c, target, U32.to_nat(U32.shrn(rem, 30n)), U32.shln(rem, 2n)),
        u => Maybe.or_else(Order.max(b), v => Order.max(a))
      )
    case St.Order.node{a, b, c, d} _:
      Maybe.or_else(
        Order.prev.go(d, target, U32.to_nat(U32.shrn(rem, 30n)), U32.shln(rem, 2n)),
        u => Maybe.or_else(Order.max(c), v => Maybe.or_else(Order.max(b), w => Order.max(a)))
      )

def Order.prev(o: St.Order, +target: U32) -> Maybe<&2, U32>:
  Order.prev.go(o, target, U32.to_nat(U32.shrn(target, 30n)), U32.shln(target, 2n))

# Place spacing and stack-safe renumbering
# ----------------------------------------

# spacing for n distinct defs: spreads n defs across 2^31 (leaving 2^31 room at end),
# clamping to at least 2 so even 2^31 - 1 defs keep a gap >= 2 everywhere (2..4294967294)
def Place.step.if(small: Bool, n: U32) -> U32:
  match small:
    case True{}:
      U32.div(2147483648, U32.add(n, 2))
    case False{}:
      2

def Place.step(+n: U32) -> U32:
  Place.step.if(U32.is_lt(n, 1073741822), n)

type RenumState is Data:
  RenumState{
    old_entries: St.Slots<St.BookEntry>,
    stack: List<&2, St.Order>,
    entries: St.Slots<St.BookEntry>,
    order: St.Order,
    step: U32,
    next_place: U32,
    count: U32
  }

def Renum.step.put(
  old_entries: St.Slots<St.BookEntry>,
  rest: List<&2, St.Order>,
  entries: St.Slots<St.BookEntry>,
  order: St.Order,
  +step: U32,
  +next_place: U32,
  count: U32,
  +nid: U32,
  got: Maybe<&2, St.BookEntry>
) -> Either<&1, &1, RenumState, RenumState>:
  match got:
    case None{}:
      Inl{RenumState{old_entries, rest, entries, order, step, next_place, count}}
    case Some{St.BookEntry{did, _, dup}}:
      Inl{
        RenumState{
          old_entries,
          rest,
          Slots.put(St.BookEntry, entries, nid, St.BookEntry{did, next_place, dup}),
          Order.set(order, next_place, nid),
          step,
          U32.add(next_place, step),
          U32.inc(count)
        }
      }

def Renum.step(s: RenumState) -> Either<&1, &1, RenumState, RenumState>:
  match s:
    case RenumState{old_entries, Nil{}, entries, order, step, next_place, count}:
      Inr{RenumState{old_entries, Nil{}, entries, order, step, next_place, count}}
    case RenumState{old_entries, Con{St.Order.empty{}, rest}, entries, order, step, next_place, count}:
      Inl{RenumState{old_entries, rest, entries, order, step, next_place, count}}
    case RenumState{old_entries, Con{St.Order.node{a, b, c, d}, rest}, entries, order, step, next_place, count}:
      Inl{
        RenumState{
          old_entries,
          Con{a, Con{b, Con{c, Con{d, rest}}}},
          entries,
          order,
          step,
          next_place,
          count
        }
      }
    case RenumState{+old_entries, Con{St.Order.leaf{_, +nid}, rest}, entries, order, step, next_place, count}:
      Renum.step.put(
        old_entries,
        rest,
        entries,
        order,
        step,
        next_place,
        count,
        nid,
        Slots.get(St.BookEntry, old_entries, nid)
      )

def Renum.finish(open: List<&2, U32>, r: Either<&1, &1, RenumState, RenumState>) -> St.Book:
  match r:
    case Inr{RenumState{_, _, entries, order, _, _, count}}:
      St.Book{entries, order, count, open}
    case Inl{RenumState{_, _, entries, order, _, _, count}}:
      St.Book{entries, order, count, open}

# renumber all entries of bk in ascending place order with spacing >= 2 (O(N log N), O(1) stack)
def Book.renumber(bk: St.Book) -> St.Book:
  match bk:
    case St.Book{entries, order, +count, open}:
      +step = Place.step(count)
      Renum.finish(
        open,
        In.Loop.deep(
          ~RenumState,
          ~Renum.step,
          RenumState{entries, [order], St.Slots.empty{}, St.Order.empty{}, step, step, 0}
        )
      )

# Book helpers
# ------------

def Book.get(bk: St.Book, nid: U32) -> Maybe<&2, St.BookEntry>:
  Slots.get(St.BookEntry, St.Book.entries(bk), nid)

def U32s.remove.if(same: Bool, h: U32, rest: List<&2, U32>) -> List<&2, U32>:
  match same:
    case True{}:
      rest
    case False{}:
      Con{h, rest}

def U32s.remove.go(xs: List<&2, U32>, +x: U32, acc: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      List.reverse(&2, U32, acc)
    case Con{+h, t}:
      U32s.remove.go(t, x, U32s.remove.if(U32.is_eq(h, x), h, acc))

# tail-recursive removal of all occurrences of x from xs
def U32s.remove(xs: List<&2, U32>, x: U32) -> List<&2, U32>:
  U32s.remove.go(xs, x, Nil{})

def U32s.has.if(same: Bool, rest: Unit -> Bool) -> Bool:
  match same:
    case True{}:
      True{}
    case False{}:
      rest(Unit{})

def U32s.has(xs: List<&2, U32>, +x: U32) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{h, t}:
      U32s.has.if(U32.is_eq(h, x), u => U32s.has(t, x))

def U32s.add.if(has: Bool, x: U32, xs: List<&2, U32>) -> List<&2, U32>:
  match has:
    case True{}:
      xs
    case False{}:
      Con{x, xs}

def U32s.add(+xs: List<&2, U32>, +x: U32) -> List<&2, U32>:
  U32s.add.if(U32s.has(xs, x), x, xs)

# remove nid from bk.entries and bk.order (keeps bk.open unchanged)
def Book.del_entry.got(
  entries: St.Slots<St.BookEntry>,
  order: St.Order,
  count: U32,
  open: List<&2, U32>,
  nid: U32,
  got: Maybe<&2, St.BookEntry>
) -> St.Book:
  match got:
    case None{}:
      St.Book{entries, order, count, open}
    case Some{St.BookEntry{_, old_p, _}}:
      St.Book{
        Slots.del(St.BookEntry, entries, nid),
        Order.del(order, old_p),
        U32.sub(count, 1),
        open
      }

def Book.del_entry(bk: St.Book, +nid: U32) -> St.Book:
  match bk:
    case St.Book{+entries, order, count, open}:
      Book.del_entry.got(entries, order, count, open, nid, Slots.get(St.BookEntry, entries, nid))

# insert (nid, did) at place p into bk (caller ensures nid is absent and p is free)
def Book.add_entry(bk: St.Book, +nid: U32, did: U32, +p: U32) -> St.Book:
  match bk:
    case St.Book{entries, order, count, open}:
      St.Book{
        Slots.put(St.BookEntry, entries, nid, St.BookEntry{did, p, False{}}),
        Order.set(order, p, nid),
        U32.inc(count),
        open
      }

# Place selection for Edit.put (O(log N), renumbering only when a gap closes)
# ---------------------------------------------------------------------------

def Place.after.step(far: Bool, max_p: U32, rem: U32) -> U32:
  match far:
    case True{}:
      U32.add(max_p, 65536)
    case False{}:
      U32.add(max_p, U32.max(1, U32.shr(rem)))

def Place.after.renum(bk2: St.Book, nid: U32, did: U32) -> St.Book:
  match bk2:
    case St.Book{entries, +order, count, open}:
      +m2 = Maybe.default(&2, U32, Order.max(order), 0)
      +rem2 = U32.sub(4294967295, m2)
      Book.add_entry(
        St.Book{entries, order, count, open},
        nid,
        did,
        Place.after.step(U32.is_gt(rem2, 65536), m2, rem2)
      )

def Place.after.room(has_room: Bool, bk: St.Book, nid: U32, did: U32, +max_p: U32) -> St.Book:
  match has_room:
    case True{}:
      +rem = U32.sub(4294967295, max_p)
      Book.add_entry(bk, nid, did, Place.after.step(U32.is_gt(rem, 65536), max_p, rem))
    case False{}:
      Place.after.renum(Book.renumber(bk), nid, did)

# put (nid, did) at the end of bk (nid already absent from bk)
def Book.put_end.max(bk: St.Book, nid: U32, did: U32, mx: Maybe<&2, U32>) -> St.Book:
  match mx:
    case None{}:
      Book.add_entry(bk, nid, did, 1073741824)
    case Some{+max_p}:
      Place.after.room(U32.is_lt(max_p, 4294967295), bk, nid, did, max_p)

def Book.put_end(bk: St.Book, nid: U32, did: U32) -> St.Book:
  match bk:
    case St.Book{entries, +order, count, open}:
      Book.put_end.max(St.Book{entries, order, count, open}, nid, did, Order.max(order))

# pick a place strictly between prev and target_p, or None if the gap is closed
def Place.between.gap(ok: Bool, prev_p: U32, gap: U32) -> Maybe<&2, U32>:
  match ok:
    case True{}:
      Some{U32.add(prev_p, U32.shr(gap))}
    case False{}:
      None{}

def Place.before_first(ok: Bool, target_p: U32) -> Maybe<&2, U32>:
  match ok:
    case True{}:
      Some{U32.shr(target_p)}
    case False{}:
      None{}

def Place.between(prev: Maybe<&2, U32>, +target_p: U32) -> Maybe<&2, U32>:
  match prev:
    case None{}:
      Place.before_first(U32.is_gt(target_p, 0), target_p)
    case Some{+prev_p}:
      +gap = U32.sub(target_p, prev_p)
      Place.between.gap(U32.is_ge(gap, 2), prev_p, gap)

def Book.put_before.renum.at(
  bk: St.Book,
  nid: U32,
  did: U32,
  target_entry: Maybe<&2, St.BookEntry>
) -> St.Book:
  match bk target_entry:
    case b None{}:
      Book.put_end(b, nid, did)
    case St.Book{entries, +order, count, open} Some{St.BookEntry{_, +tp2, _}}:
      +p = Maybe.default(&2, U32, Place.between(Order.prev(order, tp2), tp2), U32.shr(tp2))
      Book.add_entry(St.Book{entries, order, count, open}, nid, did, p)

def Book.put_before.renum(bk2: St.Book, nid: U32, did: U32, tid: U32) -> St.Book:
  match bk2:
    case St.Book{+entries, order, count, open}:
      Book.put_before.renum.at(
        St.Book{entries, order, count, open},
        nid,
        did,
        Slots.get(St.BookEntry, entries, tid)
      )

def Book.put_before.try(
  bk: St.Book,
  nid: U32,
  did: U32,
  tid: U32,
  cand: Maybe<&2, U32>
) -> St.Book:
  match cand:
    case Some{p}:
      Book.add_entry(bk, nid, did, p)
    case None{}:
      Book.put_before.renum(Book.renumber(bk), nid, did, tid)

# put (nid, did) right before tid (currently at target_p in bk); nid already absent from bk
def Book.put_before_at(bk: St.Book, nid: U32, did: U32, tid: U32, +target_p: U32) -> St.Book:
  match bk:
    case St.Book{entries, +order, count, open}:
      Book.put_before.try(
        St.Book{entries, order, count, open},
        nid,
        did,
        tid,
        Place.between(Order.prev(order, target_p), target_p)
      )

# Store.books append & read helpers
# ---------------------------------

def Store.cur_mark(st: St.Store) -> St.Store & St.Mark:
  match st:
    case St.Store{
      name_bytes,
      +name_count,
      name_find,
      label_rows,
      +label_count,
      label_find,
      term_rows,
      +term_count,
      term_find,
      node_types,
      def_rows,
      +def_count,
      def_find,
      books,
      book_count,
      answers,
      answer_count,
      mark
    }:
      (
        St.Store{
          name_bytes,
          name_count,
          name_find,
          label_rows,
          label_count,
          label_find,
          term_rows,
          term_count,
          term_find,
          node_types,
          def_rows,
          def_count,
          def_find,
          books,
          book_count,
          answers,
          answer_count,
          mark
        },
        St.Mark{name_count, label_count, term_count, def_count}
      )

def Store.push_book.if(
  has_room: Bool,
  name_bytes: Ar.Arr<List<&2, Word(8n)>>,
  name_count: U32,
  name_find: St.Finder,
  label_rows: Ar.Arr<St.LabelRow>,
  label_count: U32,
  label_find: St.Finder,
  term_rows: Ar.Arr<St.TermRow>,
  term_count: U32,
  term_find: St.Finder,
  node_types: Ar.Arr<U32>,
  def_rows: Ar.Arr<St.DefRow>,
  def_count: U32,
  def_find: St.Finder,
  books: Ar.Arr<Maybe<&2, St.Book>>,
  +book_count: U32,
  answers: Ar.Arr<Maybe<&2, St.Answer>>,
  answer_count: U32,
  mark: St.Mark,
  bk: St.Book
) -> St.Opened:
  match has_room:
    case False{}:
      St.Opened.full{
        St.Store{
          name_bytes,
          name_count,
          name_find,
          label_rows,
          label_count,
          label_find,
          term_rows,
          term_count,
          term_find,
          node_types,
          def_rows,
          def_count,
          def_find,
          books,
          book_count,
          answers,
          answer_count,
          mark
        }
      }
    case True{}:
      books2 = Ar.Arr.set(
        ~Maybe<&2, St.Book>,
        In.Arr.ensure(~Maybe<&2, St.Book>, books, book_count, None{}),
        book_count,
        Some{bk}
      )
      St.Opened.ok{
        St.Store{
          name_bytes,
          name_count,
          name_find,
          label_rows,
          label_count,
          label_find,
          term_rows,
          term_count,
          term_find,
          node_types,
          def_rows,
          def_count,
          def_find,
          books2,
          U32.inc(book_count),
          answers,
          answer_count,
          mark
        },
        St.BookId{book_count}
      }

def Store.push_book(st: St.Store, bk: St.Book) -> St.Opened:
  match st:
    case St.Store{
      name_bytes,
      name_count,
      name_find,
      label_rows,
      label_count,
      label_find,
      term_rows,
      term_count,
      term_find,
      node_types,
      def_rows,
      def_count,
      def_find,
      books,
      +book_count,
      answers,
      answer_count,
      mark
    }:
      Store.push_book.if(
        U32.is_lt(book_count, Ar.Arr.MAX()),
        name_bytes,
        name_count,
        name_find,
        label_rows,
        label_count,
        label_find,
        term_rows,
        term_count,
        term_find,
        node_types,
        def_rows,
        def_count,
        def_find,
        books,
        book_count,
        answers,
        answer_count,
        mark,
        bk
      )

def Store.get_book.got(
  name_bytes: Ar.Arr<List<&2, Word(8n)>>,
  name_count: U32,
  name_find: St.Finder,
  label_rows: Ar.Arr<St.LabelRow>,
  label_count: U32,
  label_find: St.Finder,
  term_rows: Ar.Arr<St.TermRow>,
  term_count: U32,
  term_find: St.Finder,
  node_types: Ar.Arr<U32>,
  def_rows: Ar.Arr<St.DefRow>,
  def_count: U32,
  def_find: St.Finder,
  book_count: U32,
  answers: Ar.Arr<Maybe<&2, St.Answer>>,
  answer_count: U32,
  mark: St.Mark,
  rb: Ar.Arr<Maybe<&2, St.Book>> & Maybe<&2, St.Book>
) -> St.Store & Maybe<&2, St.Book>:
  (books, got) = rb
  (
    St.Store{
      name_bytes,
      name_count,
      name_find,
      label_rows,
      label_count,
      label_find,
      term_rows,
      term_count,
      term_find,
      node_types,
      def_rows,
      def_count,
      def_find,
      books,
      book_count,
      answers,
      answer_count,
      mark
    },
    got
  )

def Store.get_book.if(
  in_bounds: Bool,
  name_bytes: Ar.Arr<List<&2, Word(8n)>>,
  name_count: U32,
  name_find: St.Finder,
  label_rows: Ar.Arr<St.LabelRow>,
  label_count: U32,
  label_find: St.Finder,
  term_rows: Ar.Arr<St.TermRow>,
  term_count: U32,
  term_find: St.Finder,
  node_types: Ar.Arr<U32>,
  def_rows: Ar.Arr<St.DefRow>,
  def_count: U32,
  def_find: St.Finder,
  books: Ar.Arr<Maybe<&2, St.Book>>,
  book_count: U32,
  answers: Ar.Arr<Maybe<&2, St.Answer>>,
  answer_count: U32,
  mark: St.Mark,
  bid: U32
) -> St.Store & Maybe<&2, St.Book>:
  match in_bounds:
    case False{}:
      (
        St.Store{
          name_bytes,
          name_count,
          name_find,
          label_rows,
          label_count,
          label_find,
          term_rows,
          term_count,
          term_find,
          node_types,
          def_rows,
          def_count,
          def_find,
          books,
          book_count,
          answers,
          answer_count,
          mark
        },
        None{}
      )
    case True{}:
      Store.get_book.got(
        name_bytes,
        name_count,
        name_find,
        label_rows,
        label_count,
        label_find,
        term_rows,
        term_count,
        term_find,
        node_types,
        def_rows,
        def_count,
        def_find,
        book_count,
        answers,
        answer_count,
        mark,
        Ar.Arr.get(~Maybe<&2, St.Book>, books, bid)
      )

# read an open book from st without modifying it
def Store.get_book(st: St.Store, b: St.BookId) -> St.Store & Maybe<&2, St.Book>:
  match st b:
    case St.Store{
      name_bytes,
      name_count,
      name_find,
      label_rows,
      label_count,
      label_find,
      term_rows,
      term_count,
      term_find,
      node_types,
      def_rows,
      def_count,
      def_find,
      books,
      +book_count,
      answers,
      answer_count,
      mark
    } St.BookId{+bid}:
      Store.get_book.if(
        U32.is_lt(bid, book_count),
        name_bytes,
        name_count,
        name_find,
        label_rows,
        label_count,
        label_find,
        term_rows,
        term_count,
        term_find,
        node_types,
        def_rows,
        def_count,
        def_find,
        books,
        book_count,
        answers,
        answer_count,
        mark,
        bid
      )

# Store.open (tail-recursive over defs and open names, O(1) host stack)
# ---------------------------------------------------------------------

def Defs.len_clamped.inc(lt: Bool, n: U32) -> U32:
  match lt:
    case True{}:
      U32.inc(n)
    case False{}:
      n

def Defs.len_clamped.go(ds: List<&2, Bk.Def>, +acc: U32) -> U32:
  match ds:
    case Nil{}:
      acc
    case Con{_, rest}:
      Defs.len_clamped.go(rest, Defs.len_clamped.inc(U32.is_lt(acc, 2147483647), acc))

def Defs.len_clamped(ds: List<&2, Bk.Def>) -> U32:
  Defs.len_clamped.go(ds, 0)

def Open.open_names.step(
  cont: St.Store -> List<&2, U32> -> St.Opened,
  mark0: St.Mark,
  acc: List<&2, U32>,
  out: In.IdOut
) -> St.Opened:
  match out:
    case In.IdOut{st, None{}}:
      St.Opened.full{In.Store.drop_to(st, mark0)}
    case In.IdOut{st, Some{nid}}:
      cont(st, U32s.add(acc, nid))

def Open.open_names(
  names: List<&2, List<&2, Word(8n)>>,
  st: St.Store,
  +mark0: St.Mark,
  entries: St.Slots<St.BookEntry>,
  order: St.Order,
  count: U32,
  acc: List<&2, U32>
) -> St.Opened:
  match names:
    case Nil{}:
      Store.push_book(st, St.Book{entries, order, count, acc})
    case Con{k, rest}:
      Open.open_names.step(
        s => xs => Open.open_names(rest, s, mark0, entries, order, count, xs),
        mark0,
        acc,
        In.Store.intern_name(st, k)
      )

def Open.defs.def_done(
  cont: St.Store -> St.Slots<St.BookEntry> -> St.Order -> U32 -> U32 -> St.Opened,
  mark0: St.Mark,
  entries: St.Slots<St.BookEntry>,
  order: St.Order,
  count: U32,
  +step: U32,
  +next_place: U32,
  +nid: U32,
  out: In.IdOut
) -> St.Opened:
  match out:
    case In.IdOut{st, None{}}:
      St.Opened.full{In.Store.drop_to(st, mark0)}
    case In.IdOut{st, Some{did}}:
      cont(
        st,
        Slots.put(St.BookEntry, entries, nid, St.BookEntry{did, next_place, False{}}),
        Order.set(order, next_place, nid),
        U32.inc(count),
        U32.add(next_place, step)
      )

def Open.defs.body_done(
  cont: St.Store -> St.Slots<St.BookEntry> -> St.Order -> U32 -> U32 -> St.Opened,
  mark0: St.Mark,
  entries: St.Slots<St.BookEntry>,
  order: St.Order,
  count: U32,
  step: U32,
  next_place: U32,
  +nid: U32,
  tid: U32,
  o: Bool,
  out: In.TermOut
) -> St.Opened:
  match out:
    case In.TermOut.none{st}:
      St.Opened.full{In.Store.drop_to(st, mark0)}
    case In.TermOut.ok{st, bid, _}:
      Open.defs.def_done(
        cont,
        mark0,
        entries,
        order,
        count,
        step,
        next_place,
        nid,
        In.Store.intern_def_row(st, St.DefRow{nid, tid, bid, o})
      )

def Open.defs.ty_done(
  cont: St.Store -> St.Slots<St.BookEntry> -> St.Order -> U32 -> U32 -> St.Opened,
  mark0: St.Mark,
  entries: St.Slots<St.BookEntry>,
  order: St.Order,
  count: U32,
  step: U32,
  next_place: U32,
  nid: U32,
  v: Bk.Term,
  o: Bool,
  out: In.TermOut
) -> St.Opened:
  match out:
    case In.TermOut.none{st}:
      St.Opened.full{In.Store.drop_to(st, mark0)}
    case In.TermOut.ok{st, tid, _}:
      Open.defs.body_done(
        cont,
        mark0,
        entries,
        order,
        count,
        step,
        next_place,
        nid,
        tid,
        o,
        In.Store.intern_term(st, v)
      )

def Open.defs.check_dup(
  cont: St.Store -> St.Slots<St.BookEntry> -> St.Order -> U32 -> U32 -> St.Opened,
  st: St.Store,
  mark0: St.Mark,
  entries: St.Slots<St.BookEntry>,
  order: St.Order,
  count: U32,
  step: U32,
  next_place: U32,
  +nid: U32,
  T: Bk.Term,
  v: Bk.Term,
  o: Bool,
  existing: Maybe<&2, St.BookEntry>
) -> St.Opened:
  match existing:
    case Some{St.BookEntry{did, p, _}}:
      cont(st, Slots.put(St.BookEntry, entries, nid, St.BookEntry{did, p, True{}}), order, count, next_place)
    case None{}:
      Open.defs.ty_done(
        cont,
        mark0,
        entries,
        order,
        count,
        step,
        next_place,
        nid,
        v,
        o,
        In.Store.intern_term(st, T)
      )

def Open.defs.named(
  cont: St.Store -> St.Slots<St.BookEntry> -> St.Order -> U32 -> U32 -> St.Opened,
  mark0: St.Mark,
  +entries: St.Slots<St.BookEntry>,
  order: St.Order,
  count: U32,
  step: U32,
  next_place: U32,
  T: Bk.Term,
  v: Bk.Term,
  o: Bool,
  out: In.IdOut
) -> St.Opened:
  match out:
    case In.IdOut{st, None{}}:
      St.Opened.full{In.Store.drop_to(st, mark0)}
    case In.IdOut{st, Some{+nid}}:
      Open.defs.check_dup(
        cont,
        st,
        mark0,
        entries,
        order,
        count,
        step,
        next_place,
        nid,
        T,
        v,
        o,
        Slots.get(St.BookEntry, entries, nid)
      )

def Open.defs(
  ds: List<&2, Bk.Def>,
  open_ks: List<&2, List<&2, Word(8n)>>,
  st: St.Store,
  +mark0: St.Mark,
  entries: St.Slots<St.BookEntry>,
  order: St.Order,
  count: U32,
  +step: U32,
  next_place: U32
) -> St.Opened:
  match ds:
    case Nil{}:
      Open.open_names(open_ks, st, mark0, entries, order, count, Nil{})
    case Con{Bk.Def{k, T, v, o}, rest}:
      Open.defs.named(
        s => es => od => cnt => np => Open.defs(rest, open_ks, s, mark0, es, od, cnt, step, np),
        mark0,
        entries,
        order,
        count,
        step,
        next_place,
        T,
        v,
        o,
        In.Store.intern_name(st, k)
      )

def Store.open.go(
  has_room: Bool,
  ds: List<&2, Bk.Def>,
  open_ks: List<&2, List<&2, Word(8n)>>,
  sm: St.Store & St.Mark
) -> St.Opened:
  match has_room:
    case False{}:
      (st, _) = sm
      St.Opened.full{st}
    case True{}:
      (st, mark0) = sm
      +ds2 = ds
      +step = Place.step(Defs.len_clamped(ds2))
      Open.defs(ds2, open_ks, st, mark0, St.Slots.empty{}, St.Order.empty{}, 0, step, step)

# open an instance as a new book in st (Law.Keeps)
def Store.open(st: St.Store, inst: S.Instance) -> St.Opened:
  match st inst:
    case St.Store{
      name_bytes,
      name_count,
      name_find,
      label_rows,
      label_count,
      label_find,
      term_rows,
      term_count,
      term_find,
      node_types,
      def_rows,
      def_count,
      def_find,
      books,
      +book_count,
      answers,
      answer_count,
      mark
    } S.Instance{ds, open_ks}:
      Store.open.go(
        U32.is_lt(book_count, Ar.Arr.MAX()),
        ds,
        open_ks,
        Store.cur_mark(
          St.Store{
            name_bytes,
            name_count,
            name_find,
            label_rows,
            label_count,
            label_find,
            term_rows,
            term_count,
            term_find,
            node_types,
            def_rows,
            def_count,
            def_find,
            books,
            book_count,
            answers,
            answer_count,
            mark
          }
        )
      )

# Store.edit (O(log N) per edit; older books stay unchanged)
# ----------------------------------------------------------

def Edit.remove.del(st: St.Store, nid: U32, bk2: St.Book) -> St.Opened:
  match bk2:
    case St.Book{entries, order, count, open}:
      Store.push_book(st, St.Book{entries, order, count, U32s.remove(open, nid)})

def Edit.remove.found(bk: St.Book, out: In.IdOut) -> St.Opened:
  match out:
    case In.IdOut{st, None{}}:
      Store.push_book(st, bk)
    case In.IdOut{st, Some{+nid}}:
      Edit.remove.del(st, nid, Book.del_entry(bk, nid))

def Edit.open_hole.found(bk: St.Book, mark0: St.Mark, out: In.IdOut) -> St.Opened:
  match bk out:
    case _ In.IdOut{st, None{}}:
      St.Opened.full{In.Store.drop_to(st, mark0)}
    case St.Book{entries, order, count, open} In.IdOut{st, Some{nid}}:
      Store.push_book(st, St.Book{entries, order, count, U32s.add(open, nid)})

def Edit.close_hole.found(bk: St.Book, out: In.IdOut) -> St.Opened:
  match bk out:
    case b In.IdOut{st, None{}}:
      Store.push_book(st, b)
    case St.Book{entries, order, count, open} In.IdOut{st, Some{nid}}:
      Store.push_book(st, St.Book{entries, order, count, U32s.remove(open, nid)})

def Edit.put.keep.at(
  st: St.Store,
  entries: St.Slots<St.BookEntry>,
  order: St.Order,
  count: U32,
  open: List<&2, U32>,
  nid: U32,
  did: U32,
  got: Maybe<&2, St.BookEntry>
) -> St.Opened:
  match got:
    case Some{St.BookEntry{_, old_p, _}}:
      Store.push_book(
        st,
        St.Book{
          Slots.put(St.BookEntry, entries, nid, St.BookEntry{did, old_p, False{}}),
          order,
          count,
          open
        }
      )
    case None{}:
      Store.push_book(st, Book.put_end(St.Book{entries, order, count, open}, nid, did))

def Edit.put.keep(st: St.Store, bk: St.Book, +nid: U32, did: U32) -> St.Opened:
  match bk:
    case St.Book{+entries, order, count, open}:
      Edit.put.keep.at(st, entries, order, count, open, nid, did, Slots.get(St.BookEntry, entries, nid))

def Edit.put.before.entry(
  st: St.Store,
  bk: St.Book,
  +nid: U32,
  did: U32,
  tid: U32,
  got: Maybe<&2, St.BookEntry>
) -> St.Opened:
  match got:
    case None{}:
      Store.push_book(st, Book.put_end(Book.del_entry(bk, nid), nid, did))
    case Some{St.BookEntry{_, target_p, _}}:
      Store.push_book(st, Book.put_before_at(Book.del_entry(bk, nid), nid, did, tid, target_p))

def Edit.put.before.target(
  bk: St.Book,
  +nid: U32,
  did: U32,
  out: In.IdOut
) -> St.Opened:
  match bk out:
    case b In.IdOut{st, None{}}:
      Store.push_book(st, Book.put_end(Book.del_entry(b, nid), nid, did))
    case St.Book{+entries, order, count, open} In.IdOut{st, Some{+tid}}:
      Edit.put.before.entry(
        st,
        St.Book{entries, order, count, open},
        nid,
        did,
        tid,
        Slots.get(St.BookEntry, entries, tid)
      )

def Edit.put.before.same(
  same: Bool,
  st: St.Store,
  bk: St.Book,
  nid: U32,
  did: U32,
  target: List<&2, Word(8n)>
) -> St.Opened:
  match same:
    case True{}:
      Edit.put.keep(st, bk, nid, did)
    case False{}:
      Edit.put.before.target(bk, nid, did, In.Store.find_name(st, target))

def Edit.put.place(
  st: St.Store,
  bk: St.Book,
  k: List<&2, Word(8n)>,
  +nid: U32,
  did: U32,
  at: St.Place
) -> St.Opened:
  match at:
    case St.Place.keep{}:
      Edit.put.keep(st, bk, nid, did)
    case St.Place.end{}:
      Store.push_book(st, Book.put_end(Book.del_entry(bk, nid), nid, did))
    case St.Place.before{+target}:
      Edit.put.before.same(In.Name.is_eq(k, target), st, bk, nid, did, target)

def Edit.put.def_done(
  bk: St.Book,
  mark0: St.Mark,
  k: List<&2, Word(8n)>,
  nid: U32,
  at: St.Place,
  out: In.IdOut
) -> St.Opened:
  match out:
    case In.IdOut{st, None{}}:
      St.Opened.full{In.Store.drop_to(st, mark0)}
    case In.IdOut{st, Some{did}}:
      Edit.put.place(st, bk, k, nid, did, at)

def Edit.put.body_done(
  bk: St.Book,
  mark0: St.Mark,
  k: List<&2, Word(8n)>,
  +nid: U32,
  tid: U32,
  o: Bool,
  at: St.Place,
  out: In.TermOut
) -> St.Opened:
  match out:
    case In.TermOut.none{st}:
      St.Opened.full{In.Store.drop_to(st, mark0)}
    case In.TermOut.ok{st, bid, _}:
      Edit.put.def_done(bk, mark0, k, nid, at, In.Store.intern_def_row(st, St.DefRow{nid, tid, bid, o}))

def Edit.put.ty_done(
  bk: St.Book,
  mark0: St.Mark,
  k: List<&2, Word(8n)>,
  nid: U32,
  v: Bk.Term,
  o: Bool,
  at: St.Place,
  out: In.TermOut
) -> St.Opened:
  match out:
    case In.TermOut.none{st}:
      St.Opened.full{In.Store.drop_to(st, mark0)}
    case In.TermOut.ok{st, tid, _}:
      Edit.put.body_done(bk, mark0, k, nid, tid, o, at, In.Store.intern_term(st, v))

def Edit.put.named(
  bk: St.Book,
  mark0: St.Mark,
  k: List<&2, Word(8n)>,
  T: Bk.Term,
  v: Bk.Term,
  o: Bool,
  at: St.Place,
  out: In.IdOut
) -> St.Opened:
  match out:
    case In.IdOut{st, None{}}:
      St.Opened.full{In.Store.drop_to(st, mark0)}
    case In.IdOut{st, Some{nid}}:
      Edit.put.ty_done(bk, mark0, k, nid, v, o, at, In.Store.intern_term(st, T))

def Edit.apply(st: St.Store, bk: St.Book, mark0: St.Mark, e: St.Edit) -> St.Opened:
  match e:
    case St.Edit.put{Bk.Def{+k, T, v, o}, at}:
      Edit.put.named(bk, mark0, k, T, v, o, at, In.Store.intern_name(st, k))
    case St.Edit.remove{k}:
      Edit.remove.found(bk, In.Store.find_name(st, k))
    case St.Edit.open_hole{k}:
      Edit.open_hole.found(bk, mark0, In.Store.intern_name(st, k))
    case St.Edit.close_hole{k}:
      Edit.close_hole.found(bk, In.Store.find_name(st, k))

def Store.edit.marked(bk: St.Book, e: St.Edit, sm: St.Store & St.Mark) -> St.Opened:
  (st, mark0) = sm
  Edit.apply(st, bk, mark0, e)

def Store.edit.got.book(e: St.Edit, st: St.Store, got: Maybe<&2, St.Book>) -> St.Opened:
  match got:
    case None{}:
      St.Opened.full{st}
    case Some{bk}:
      Store.edit.marked(bk, e, Store.cur_mark(st))

def Store.edit.got(e: St.Edit, sb: St.Store & Maybe<&2, St.Book>) -> St.Opened:
  (st, got) = sb
  Store.edit.got.book(e, st, got)

def Store.edit.room(has_room: Bool, st: St.Store, b: St.BookId, e: St.Edit) -> St.Opened:
  match has_room:
    case False{}:
      St.Opened.full{st}
    case True{}:
      Store.edit.got(e, Store.get_book(st, b))

# edit an open book, returning a new BookId while keeping b and all other books unchanged (Law.Keeps)
def Store.edit(st: St.Store, b: St.BookId, e: St.Edit) -> St.Opened:
  match st:
    case St.Store{
      name_bytes,
      name_count,
      name_find,
      label_rows,
      label_count,
      label_find,
      term_rows,
      term_count,
      term_find,
      node_types,
      def_rows,
      def_count,
      def_find,
      books,
      +book_count,
      answers,
      answer_count,
      mark
    }:
      Store.edit.room(
        U32.is_lt(book_count, Ar.Arr.MAX()),
        St.Store{
          name_bytes,
          name_count,
          name_find,
          label_rows,
          label_count,
          label_find,
          term_rows,
          term_count,
          term_find,
          node_types,
          def_rows,
          def_count,
          def_find,
          books,
          book_count,
          answers,
          answer_count,
          mark
        },
        b,
        e
      )
