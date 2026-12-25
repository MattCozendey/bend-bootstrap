# The search as a session, to measure it: bench/search.ts is its host. The commands I and B are those of
# ../impl.bend. S from fuel: hides the body of the def at the index from, and searches for one with so many steps.
# The reply: F found, U the fuel ended, D there is nothing more to try; then how many proposals the core refused,
# the depth, the steps that are left, and the place of the first refusal's mark (0 none, 1 its type, 2 live).

import Base
import ../../../Shared/shared.bend as Sd
import ../store.bend as S
import ../read.bend as R
import ../check.bend as Ch
import ../live.bend as L
import ../impl.bend as C
import ../search_kit.bend as K
import ../search_law.bend as Lw
import ../search.bend as Sr

# A session asks its host with a constructor whose name is Do (Session/impl.bend)
type Live is Type:
  Do{r: List<&2, Word(8n)>, k: List<&2, Word(8n)> -> Live}
  End{}

type Host is Type:
  Host.core{c: C.Core}
  Host.book{q: K.Q, order: Array<U32>, count: U32, uses: Array<U32>, room: U32}

type Back is Type:
  Back{r: List<&2, Word(8n)>, h: Host}

# what a search gave. why: 0 no proposal was refused, 1 its type was wrong, 2 the live check did not hold
type Got is Type:
  Got{q: K.Q, uses: Array<U32>, says: U32, bad: U32, why: U32, d: U32, left: U32}

type Order is Type:
  Order{q: K.Q, order: Array<U32>}

def Order.def(r: Array<U32> & U32, q: K.Q, j: U32) -> Order:
  (order, k) = r
  Order{Lw.Index.def(q, k, U32.sub(R.DEFS(), j)), order}

# the index of the laws, for the n first defs that were read last
def Order.index(n: Nat, x: Order) -> Order:
  match n x:
    case 0n x:
      x
    case 1n++p Order{q, order}:
      +j = U32.from_nat(p)
      Order.index(p, Order.def(Array.get(U32, order, j), q, j))

def Host.of(x: Order, count: U32, uses: Array<U32>, room: U32) -> Host:
  match x:
    case Order{q, order}:
      Host.book{q, order, count, uses, room}

def Host.start(c: C.Core) -> Host:
  match c:
    case C.Core{R.Reader{s, _, _, order, +count, _}, uses, room, _, _, _, _, _}:
      Host.of(
        Order.index(U32.to_nat(count), Order{K.Q.fuel(K.Limits(K.Q{C.St.begin(s, False{}, 1000000), Array.new(U32, 20n, 0)}), 1000000), order}), count, uses, room)

# a search, and the refusals before it
type Round is Type:
  Round.more{x: Sr.Told, uses: Array<U32>, bad: U32, why: U32}
  Round.end{x: Got}

# a proposal v with what the search needs to go on
type Tried is Type:
  Tried{q: K.Q, uses: Array<U32>, no: U32}

def Tried.live(r: L.Lived, m: Array<U32>) -> Tried:
  match r:
    case L.Lived{s, uses, ok}:
      Tried{K.Q{s, m}, uses, Bool.pick(U32, ok, 0, 2)}

def Tried.typed(q: K.Q, ok: Bool, uses: Array<U32>, self: U32, v: U32) -> Tried:
  match q ok:
    case q False{}:
      Tried{q, uses, 1}
    case K.Q{s, m} True{}:
      Tried.live(L.Live.of(s, uses, self, v), m)

def Tried.of(r: K.Q & U32, uses: Array<U32>, self: U32, v: U32) -> Tried:
  (q, ok) = r
  Tried.typed(q, U32.is_eq(ok, 1), uses, self, v)

def Got.first(+a: U32, b: U32) -> U32:
  Bool.pick(U32, U32.is_zero(a), b, a)

def Round.next(ok: Bool, x: Tried, go: Sr.Go, fs: List<&2, Sr.Frame>, d: U32, t: U32, bad: U32, why: U32, +left: U32) -> Round:
  match ok x:
    case True{} Tried{q, uses, _}:
      Round.end{Got{q, uses, 1, bad, why, d, left}}
    case False{} Tried{q, uses, no}:
      Round.more{Sr.Search.run(Sr.Search{K.Q.fuel(q, left), go, fs, d, t}), uses, U32.inc(bad), Got.first(why, no)}

def Round.tried(x: Tried, go: Sr.Go, fs: List<&2, Sr.Frame>, d: U32, t: U32, bad: U32, why: U32, left: U32) -> Round:
  match x:
    case Tried{q, uses, +no}:
      Round.next(U32.is_zero(no), Tried{q, uses, no}, go, fs, d, t, bad, why, left)

def Round.check(r: K.Q & U32, go: Sr.Go, fs: List<&2, Sr.Frame>, d: U32, +t: U32, +v: U32, uses: Array<U32>, bad: U32, why: U32, self: U32, most: U32) -> Round:
  (q, left) = r
  Round.tried(Tried.of(K.Q.check(K.Q.forget(K.Q.fuel(q, most)), v, t), uses, self, v), go, fs, d, t, bad, why, left)

def Round.told(r: K.Q & U32, says: U32, d: U32, uses: Array<U32>, bad: U32, why: U32) -> Round:
  (q, left) = r
  Round.end{Got{q, uses, says, bad, why, d, left}}

# the search goes on after a proposal that the core refused, at most n times. most: the steps for a check
def Round.go(n: Nat, x: Round, +self: U32, +most: U32) -> Got:
  match n x:
    case _ Round.end{x}:
      x
    case 0n Round.more{Sr.Told{Sr.Search{q, _, _, d, _}, _, _}, uses, bad, why}:
      Got{q, uses, 0, bad, why, d, 0}
    case 1n+p Round.more{Sr.Told{Sr.Search{q, go, fs, d, t}, 1, v}, uses, bad, why}:
      Round.go(p, Round.check(K.Q.left(q), go, fs, d, t, v, uses, bad, why, self, most), self, most)
    case 1n+p Round.more{Sr.Told{Sr.Search{q, _, _, d, _}, says, _}, uses, bad, why}:
      Round.go(p, Round.told(K.Q.left(q), says, d, uses, bad, why), self, most)

# The commands
# ------------

def Got.back(x: Got, order: Array<U32>, count: U32, room: U32, +k: U32, d: S.Def) -> Back:
  match x:
    case Got{K.Q{s, m}, uses, says, bad, why, depth, left}:
      Back{
        Con{Sd.Byte.from_u32(says), Con{Sd.Byte.from_u32(why), C.Bytes.four(bad, C.Bytes.four(depth, C.Bytes.four(left, Nil{})))}},
        Host.book{K.Q{R.Def.store(s, k, d), m}, order, count, uses, room}}

def Ask.def(x: C.Found, m: Array<U32>, order: Array<U32>, count: U32, uses: Array<U32>, +room: U32, +k: U32, fuel: U32) -> Back:
  match x:
    case C.Found{s, S.Def{+i, +ty, +v, +f}}:
      Got.back(
        Round.go(
          64n,
          Round.more{
            Sr.Search.run(Sr.Search.new(K.Q{C.St.begin(R.Def.store(s, k, S.Def{i, ty, 0, f}), U32.is_eq(U32.and(f, 1), 1), fuel), m}, k, i, ty)),
            uses, 0, 0},
          i, U32.shrn(room, 2n)),
        order, count, room, k, S.Def{i, ty, v, f})

def Ask.at(r: Array<U32> & U32, q: K.Q, count: U32, uses: Array<U32>, room: U32, fuel: U32) -> Back:
  match r q:
    case (order, +k) K.Q{s, m}:
      Ask.def(C.Def.of(s, k), m, order, count, uses, room, k, fuel)

def Ask.of(h: Host, from: U32, fuel: U32) -> Back:
  match h:
    case Host.core{c}:
      Back{Nil{}, Host.core{c}}
    case Host.book{q, order, +count, uses, room}:
      Ask.at(Array.get(U32, order, U32.sub(U32.sub(count, 1), from)), q, count, uses, room, fuel)

def Host.ready(h: Host) -> Host:
  match h:
    case Host.core{c}:
      Host.start(C.Core.freeze(c))
    case Host.book{q, order, count, uses, room}:
      Host.book{q, order, count, uses, room}

def Ask.fuel(h: Host, from: U32, r: C.Num) -> Back:
  match r:
    case C.Num{fuel, _}:
      Ask.of(Host.ready(h), from, fuel)

def Ask.from(h: Host, r: C.Num) -> Back:
  match r:
    case C.Num{from, rest}:
      Ask.fuel(h, from, C.Num.next(rest))

def Host.reply(r: C.Reply) -> Back:
  match r:
    case C.Reply{bs, c}:
      Back{bs, Host.core{c}}

def Host.other(h: Host, bs: List<&2, Word(8n)>) -> Back:
  match h:
    case Host.core{c}:
      Host.reply(C.Core.run(bs, c))
    case Host.book{q, order, count, uses, room}:
      Back{Nil{}, Host.book{q, order, count, uses, room}}

def Host.limit(h: Host, i: U32, r: C.Num) -> Back:
  match h r:
    case Host.book{q, order, count, uses, room} C.Num{x, _}:
      Back{Nil{}, Host.book{K.Q.set(q, i, x), order, count, uses, room}}
    case h _:
      Back{Nil{}, h}

def Host.limits(h: Host, r: C.Num) -> Back:
  match r:
    case C.Num{i, rest}:
      Host.limit(h, i, C.Num.next(rest))

# the letter P is 80: the register i gets the value x
def Host.else.if(limits: Bool, h: Host, b: Word(8n), bs: List<&2, Word(8n)>) -> Back:
  match limits:
    case True{}:
      Host.limits(h, C.Num.next(bs))
    case False{}:
      Host.other(h, Con{b, bs})

def Host.else(h: Host, +b: Word(8n), bs: List<&2, Word(8n)>) -> Back:
  Host.else.if(U32.is_eq(Sd.Byte.to_u32(b), 80), h, b, bs)

# the letter S is 83
def Host.if(asks: Bool, h: Host, +b: Word(8n), bs: List<&2, Word(8n)>) -> Back:
  match asks:
    case True{}:
      Ask.from(h, C.Num.next(bs))
    case False{}:
      Host.else(h, b, bs)

def Host.run(h: Host, i: List<&2, Word(8n)>) -> Back:
  match i:
    case Nil{}:
      Back{Nil{}, h}
    case Con{+b, bs}:
      Host.if(U32.is_eq(Sd.Byte.to_u32(b), 83), h, b, bs)

def Live.turn(n: Nat, r: Back) -> Live:
  match n r:
    case 0n _:
      End{}
    case 1n+p Back{bs, h}:
      Do{bs, i => Live.turn(p, Host.run(h, i))}

def main(i: List<&2, Word(8n)>) -> Live:
  Live.turn(U32.to_nat(4294967295), Host.run(Host.core{C.Core.first()}, i))
