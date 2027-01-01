# The patch wire format and the pieces kept by a client.
# ======================================================

import Base
import ../Shared/shared.bend as Sd

def Bytes() -> Data:
  List<&2, Word(8n)>

type Piece is Data:
  Piece{k: U32, i: U32, bs: List<&2, Word(8n)>}

# whether p is of the kind k and has the index i
def Piece.is(p: Piece, k: U32, i: U32) -> Bool:
  match p:
    case Piece{l, j, _}:
      Bool.and(U32.is_eq(k, l), U32.is_eq(i, j))

def Piece.bytes(p: Piece) -> List<&2, Word(8n)>:
  match p:
    case Piece{_, _, bs}:
      bs

def Host.at.if(it: Bool, p: Piece, rest: Unit -> List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match it:
    case True{}:
      Piece.bytes(p)
    case False{}:
      rest(Unit{})

# the bytes of the piece of the kind k with the index i. ps: what came, the newest first
def Host.at(ps: List<&2, Piece>, +k: U32, +i: U32) -> List<&2, Word(8n)>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{+p, rest}:
      Host.at.if(Piece.is(p, k, i), p, u => Host.at(rest, k, i))

def Host.count.if(it: Bool, i: U32, rest: Unit -> U32) -> U32:
  match it:
    case True{}:
      i
    case False{}:
      rest(Unit{})

# the index of the newest piece of the kind k
def Host.count(ps: List<&2, Piece>, +k: U32) -> U32:
  match ps:
    case Nil{}:
      0
    case Con{Piece{l, i, _}, rest}:
      Host.count.if(U32.is_eq(k, l), i, u => Host.count(rest, k))

# the n pieces of the kind k from the index i on, then r
def Host.row(n: Nat, +ps: List<&2, Piece>, +k: U32, +i: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      r
    case 1n+m:
      List.append(&2, Word(8n), Host.at(ps, k, i), Host.row(m, ps, k, U32.inc(i), r))

def Host.pieces(qs: List<&2, Piece>, ps: List<&2, Piece>) -> List<&2, Piece>:
  match qs:
    case Nil{}:
      ps
    case Con{q, rest}:
      Host.pieces(rest, Con{q, ps})

def Number.of(a: Word(8n), b: Word(8n), c: Word(8n), d: Word(8n)) -> U32:
  U32.add(Sd.Byte.to_u32(a), U32.add(U32.shln(Sd.Byte.to_u32(b), 8n), U32.add(U32.shln(Sd.Byte.to_u32(c), 16n), U32.shln(Sd.Byte.to_u32(d), 24n))))

# the pieces in the bytes p; n: at most how many there are
def Pieces.read(n: Nat, p: Bytes()) -> List<&2, Piece>:
  match n p:
    case 1n+m Con{k, Con{a, Con{b, Con{c, Con{d, Con{e, Con{f, Con{g, Con{h, +rest}}}}}}}}}:
      +size = U32.to_nat(Number.of(e, f, g, h))
      Con{Piece{Sd.Byte.to_u32(k), Number.of(a, b, c, d), List.take(&2, Word(8n), rest, size)}, Pieces.read(m, List.drop(&2, Word(8n), rest, size))}
    case _ _:
      Nil{}

def Reply.pieces.if(part: Bool, +p: Bytes()) -> List<&2, Piece>:
  match part:
    case True{}:
      Pieces.read(List.length(&2, Word(8n), p), p)
    case False{}:
      Nil{}

# the pieces of a reply
def Reply.pieces(r: Bytes()) -> List<&2, Piece>:
  match r:
    case Con{+l, p}:
      Reply.pieces.if(U32.is_eq(Sd.Byte.to_u32(l), 84) || U32.is_eq(Sd.Byte.to_u32(l), 77), p)
    case Nil{}:
      Nil{}

# what the client has after the replies rs, the newest piece first; ps: before them
def Client.pieces(rs: List<&2, Bytes()>, ps: List<&2, Piece>) -> List<&2, Piece>:
  match rs:
    case Nil{}:
      ps
    case Con{r, rest}:
      Client.pieces(rest, Host.pieces(Reply.pieces(r), ps))
