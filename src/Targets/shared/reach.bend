import Base
import ./target.bend as T

type Reach is Data:
  Reach.never{}
  Reach.between{}
  Reach.always{}

type Links is Data:
  Links{to_helper: Reach, to_main: Reach}

type Snapshot is Data:
  Snapshot{version: Nat, bytes: T.Bytes()}

type Block is Data:
  Block{here: Snapshot, there: Maybe<&2, Snapshot>}

type Hand is Data:
  Hand{copy: Maybe<&2, Snapshot>, block: Block}

def Block.write(b: Block, bs: T.Bytes()) -> Block:
  match b:
    case Block{Snapshot{v, _}, _}:
      Block{Snapshot{1n+v, bs}, None{}}

def Block.give(r: Reach, b: Block) -> Hand:
  match r b:
    case Reach.never{} Block{+here, None{}}:
      Hand{Some{here}, Block{here, Some{here}}}
    case _ b0:
      Hand{None{}, b0}

def Block.read(r: Reach, b: Block) -> Maybe<&2, Snapshot>:
  match r b:
    case Reach.never{} Block{_, there}:
      there
    case _ Block{here, _}:
      Some{here}

# Each history is for one block in one direction, from the first use of that block on the link.
type History is Data:
  History.start{bytes: T.Bytes()}
  History.write{before: History, bytes: T.Bytes()}
  History.pass{before: History}

def History.version(h: History) -> Nat:
  match h:
    case History.start{_}:
      0n
    case History.write{before, _}:
      1n+History.version(before)
    case History.pass{before}:
      History.version(before)

def History.bytes(h: History) -> T.Bytes():
  match h:
    case History.start{bs}:
      bs
    case History.write{_, bs}:
      bs
    case History.pass{before}:
      History.bytes(before)

def History.image(+h: History) -> Snapshot:
  Snapshot{History.version(h), History.bytes(h)}

def History.copy(r: Reach, h: History) -> Maybe<&2, Snapshot>:
  match r h:
    case Reach.never{} History.pass{_}:
      None{}
    case Reach.never{} h0:
      Some{History.image(h0)}
    case _ _:
      None{}

def Hand.block(g: Hand) -> Block:
  match g:
    case Hand{_, b}:
      b

def Hand.copy(g: Hand) -> Maybe<&2, Snapshot>:
  match g:
    case Hand{c, _}:
      c

def History.block(+r: Reach, h: History) -> Block:
  match h:
    case History.start{bs}:
      Block{Snapshot{0n, bs}, None{}}
    case History.write{before, bs}:
      Block.write(History.block(r, before), bs)
    case History.pass{before}:
      Hand.block(Block.give(r, History.block(r, before)))

# LAW: handover publishes the current bytes and copies only a new version without reach.
law handover_keeps_the_current_value:
  for +r: Reach
  for +h: History
  {Block.read(r, Hand.block(Block.give(r, History.block(r, h)))) == Some{History.image(h)} : Maybe<&2, Snapshot>} &
    {Hand.copy(Block.give(r, History.block(r, h))) == History.copy(r, h) : Maybe<&2, Snapshot>}
