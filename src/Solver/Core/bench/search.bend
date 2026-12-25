# The search as a session, to measure it: bench/search.ts is its host. The commands I and B are those of
# ../impl.bend. S from fuel: hides the body of the def at the index from, and searches for one with so many steps.
# The reply: what the search says and why (Got of ../propose.bend), how many proposals the core refused, the depth,
# the steps that are left, and the tokens of the body.

import Base
import ../../../Shared/shared.bend as Sd
import ../store.bend as S
import ../read.bend as R
import ../impl.bend as C
import ../search_kit.bend as K
import ../propose.bend as Pr
import ../write.bend as Wr
import ../../../Book/impl.bend as Bk

# A session asks its host with a constructor whose name is Do (Session/impl.bend)
type Live is Type:
  Do{r: List<&2, Word(8n)>, k: List<&2, Word(8n)> -> Live}
  End{}

type Host is Type:
  Host.core{c: C.Core}
  Host.book{q: K.Q, order: Array<U32>, count: U32, uses: Array<U32>, room: U32, rows: Array<R.Letter>, inv: Array<U32>}

type Back is Type:
  Back{r: List<&2, Word(8n)>, h: Host}

def Host.of(x: Pr.Order, count: U32, uses: Array<U32>, room: U32, rows: Array<R.Letter>, inv: Array<U32>) -> Host:
  match x:
    case Pr.Order{q, order}:
      Host.book{q, order, count, uses, room, rows, inv}

def Host.named(o: Pr.Out, order: Array<U32>, +count: U32, uses: Array<U32>, room: U32) -> Host:
  match o:
    case Pr.Out{s, rows, inv, _}:
      Host.of(Pr.Order.new(s, order, count), count, uses, room, rows, inv)

def Host.start(c: C.Core) -> Host:
  match c:
    case C.Core{R.Reader{s, ns, _, order, count, _}, uses, room, _, _, _, _, _}:
      Host.named(Pr.Out.new(s, ns, 18n), order, count, uses, room)

# The commands
# ------------

# says, why, and what comes after
def Got.bytes(says: U32, why: U32, bad: U32, d: U32, left: U32, bs: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Con{Sd.Byte.from_u32(says), Con{Sd.Byte.from_u32(why), C.Bytes.four(bad, C.Bytes.four(d, C.Bytes.four(left, bs)))}}

def Got.back(r: Pr.Out & Bk.Term, head: List<&2, Word(8n)> -> List<&2, Word(8n)>, m: Array<U32>, order: Array<U32>, count: U32, uses: Array<U32>, room: U32, +k: U32, d: S.Def) -> Back:
  (o, v) = r
  Pr.Out{s, rows, inv, _} = o
  Back{head(Wr.Write.term(v, Nil{})), Host.book{K.Q{R.Def.store(s, k, d), m}, order, count, uses, room, rows, inv}}

# the reply has {==} for no body
def Got.out(x: Pr.Got, order: Array<U32>, count: U32, room: U32, rows: Array<R.Letter>, inv: Array<U32>, k: U32, d: S.Def) -> Back:
  match x:
    case Pr.Got{K.Q{s, m}, uses, says, +v, bad, why, depth, left}:
      Got.back(
        Pr.Out.term(4096n, False{}, Pr.Out{s, rows, inv, Pr.NODES()}, Bool.pick(U32, U32.is_zero(v), S.RFL(), v)),
        bs => Got.bytes(says, why, bad, depth, left, bs), m, order, count, uses, room, k, d)

def Ask.def(x: C.Found, m: Array<U32>, order: Array<U32>, count: U32, uses: Array<U32>, room: U32, rows: Array<R.Letter>, inv: Array<U32>, +k: U32, fuel: U32) -> Back:
  match x:
    case C.Found{s, S.Def{+i, +ty, v, +f}}:
      Got.out(Pr.Search.def(s, m, uses, k, i, ty, f, fuel), order, count, room, rows, inv, k, S.Def{i, ty, v, f})

def Ask.at(r: Array<U32> & U32, q: K.Q, count: U32, uses: Array<U32>, room: U32, rows: Array<R.Letter>, inv: Array<U32>, fuel: U32) -> Back:
  match r q:
    case (order, +k) K.Q{s, m}:
      Ask.def(C.Def.of(s, k), m, order, count, uses, room, rows, inv, k, fuel)

def Ask.of(h: Host, from: U32, fuel: U32) -> Back:
  match h:
    case Host.core{c}:
      Back{Nil{}, Host.core{c}}
    case Host.book{q, order, +count, uses, room, rows, inv}:
      Ask.at(Array.get(U32, order, U32.sub(U32.sub(count, 1), from)), q, count, uses, room, rows, inv, fuel)

def Host.ready(h: Host) -> Host:
  match h:
    case Host.core{c}:
      Host.start(C.Core.freeze(c))
    case Host.book{q, order, count, uses, room, rows, inv}:
      Host.book{q, order, count, uses, room, rows, inv}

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
    case Host.book{q, order, count, uses, room, rows, inv}:
      Back{Nil{}, Host.book{q, order, count, uses, room, rows, inv}}

def Host.limit(h: Host, i: U32, r: C.Num) -> Back:
  match h r:
    case Host.book{q, order, count, uses, room, rows, inv} C.Num{x, _}:
      Back{Nil{}, Host.book{K.Q.set(q, i, x), order, count, uses, room, rows, inv}}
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
