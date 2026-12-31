import Base
import ../shared/target.bend as T
import ./Model/impl.bend as F
import ./Model/host.bend as H

# A packet holds control fields only. Each address and size describes the
# sender's range, whose bytes stay in the sender's memory.
type Entry is Data:
  Entry{receiver: Nat, address: Nat, size: Nat, head: T.Bytes()}

type Packet is Data:
  Packet{head: T.Bytes(), parts: List<&2, Entry>}

type Cut is Data:
  Cut{head: T.Bytes(), tail: T.Bytes()}

def Cut.checked(+head: T.Bytes(), tail: T.Bytes()) -> Maybe<&2, Cut>:
  Bool.pick(Maybe<&2, Cut>, H.Part.short(head), Some{Cut{head, tail}}, None{})

def Cut.take(n: Nat, bs: T.Bytes(), rev: T.Bytes()) -> Maybe<&2, Cut>:
  match n bs:
    case 0n rest:
      Cut.checked(List.reverse(&2, Word(8n), rev), rest)
    case 1n+m Con{b, rest}:
      Cut.take(m, rest, Con{b, rev})
    case _ _:
      None{}

def Cut.read(f: Maybe<&2, F.Field>) -> Maybe<&2, Cut>:
  match f:
    case Some{F.Field{n, bs}}:
      Cut.take(n, bs, Nil{})
    case None{}:
      None{}

type Read is Data:
  Read{rev: List<&2, Entry>, tail: T.Bytes()}

def Read.add(rev: List<&2, Entry>, r: Nat, a: Nat, n: Nat, cut: Maybe<&2, Cut>) -> Maybe<&2, Read>:
  match cut:
    case Some{Cut{head, tail}}:
      Some{Read{Con{Entry{r, a, n, head}, rev}, tail}}
    case None{}:
      None{}

def Read.size(rev: List<&2, Entry>, r: Nat, a: Nat, f: Maybe<&2, F.Field>) -> Maybe<&2, Read>:
  match f:
    case Some{F.Field{n, bs}}:
      Read.add(rev, r, a, n, Cut.read(F.Field.read(bs)))
    case None{}:
      None{}

def Read.address(rev: List<&2, Entry>, r: Nat, f: Maybe<&2, F.Field>) -> Maybe<&2, Read>:
  match f:
    case Some{F.Field{a, bs}}:
      Read.size(rev, r, a, F.Field.read(bs))
    case None{}:
      None{}

def Read.receiver(rev: List<&2, Entry>, f: Maybe<&2, F.Field>) -> Maybe<&2, Read>:
  match f:
    case Some{F.Field{r, bs}}:
      Read.address(rev, r, F.Field.read(bs))
    case None{}:
      None{}

# Every entry consumes at least one byte. Use the input spine directly
# as the recursion bound, without another pass to count the bytes.
def Packet.entries(left: T.Bytes(), head: T.Bytes(), next: Maybe<&2, Read>) -> Maybe<&2, Packet>:
  match left next:
    case _ Some{Read{rev, Nil{}}}:
      Some{Packet{head, List.reverse(&2, Entry, rev)}}
    case Con{_, rest} Some{Read{rev, Con{x, xs}}}:
      Packet.entries(rest, head, Read.receiver(rev, F.Field.read(Con{x, xs})))
    case _ _:
      None{}

def Packet.of(cut: Maybe<&2, Cut>) -> Maybe<&2, Packet>:
  match cut:
    case Some{Cut{head, +tail}}:
      Packet.entries(tail, head, Some{Read{Nil{}, tail}})
    case None{}:
      None{}

def Packet.read(bs: T.Bytes()) -> Maybe<&2, Packet>:
  Packet.of(Cut.read(F.Field.read(bs)))
