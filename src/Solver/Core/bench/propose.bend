# Propose (../propose.bend) as a session, as the solver calls it: bench/propose.ts is its host. B and tokens: more of
# the book. T from turn: the def at the index from is a hole. The reply is the tokens of the first body, or nothing.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../impl.bend as C
import ../propose.bend as Pr
import ../write.bend as Wr

# A session asks its host with a constructor whose name is Do (Session/impl.bend)
type Live is Type:
  Do{r: List<&2, Word(8n)>, k: List<&2, Word(8n)> -> Live}
  End{}

type Host is Type:
  Host.read{st: Maybe<List<&2, Bk.Item>>}
  Host.book{ds: List<&2, Bk.Def>}

type Back is Type:
  Back{r: List<&2, Word(8n)>, h: Host}

def Bytes.of(bs: List<&2, Bk.Term>) -> List<&2, Word(8n)>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{v, _}:
      Wr.Write.term(v, Nil{})

# before: the defs before the hole, the last one first
def Ask.go(n: Nat, before: List<&2, Bk.Def>, ds: List<&2, Bk.Def>, turn: U32) -> List<&2, Word(8n)>:
  match n ds:
    case _ Nil{}:
      Nil{}
    case 0n Con{Bk.Def{+k, T, _, _}, rest}:
      Bytes.of(Pr.Propose(List.reverse.go(&2, Bk.Def, before, Con{Bk.Def{k, T, Bk.Term.Ref{k}, True{}}, rest}), k, turn))
    case 1n+p Con{d, rest}:
      Ask.go(p, Con{d, before}, rest, turn)

def Ask.turn(+ds: List<&2, Bk.Def>, from: U32, r: C.Num) -> Back:
  match r:
    case C.Num{turn, _}:
      Back{Ask.go(U32.to_nat(from), Nil{}, ds, turn), Host.book{ds}}

def Ask.from(ds: List<&2, Bk.Def>, r: C.Num) -> Back:
  match r:
    case C.Num{from, rest}:
      Ask.turn(ds, from, C.Num.next(rest))

def Book.of(r: Maybe<List<&2, Bk.Def>>) -> List<&2, Bk.Def>:
  match r:
    case None{}:
      Nil{}
    case Some{ds}:
      ds

def Read.go(bs: List<&2, Word(8n)>, st: Maybe<List<&2, Bk.Item>>) -> Maybe<List<&2, Bk.Item>>:
  match bs:
    case Con{tag, Con{b, rest}}:
      Read.go(rest, Bk.Book.read.step(st, tag, b))
    case _:
      st

def Host.read.if(more: Bool, st: Maybe<List<&2, Bk.Item>>, bs: List<&2, Word(8n)>) -> Back:
  match more:
    case True{}:
      Back{Nil{}, Host.read{Read.go(bs, st)}}
    case False{}:
      Ask.from(Book.of(Bk.Book.read.done(st)), C.Num.next(bs))

def Host.run(h: Host, i: List<&2, Word(8n)>) -> Back:
  match h i:
    case Host.read{st} Nil{}:
      Back{Nil{}, Host.read{st}}
    case Host.read{st} Con{b, bs}:
      Host.read.if(U32.is_eq(Sd.Byte.to_u32(b), 66), st, bs)
    case Host.book{ds} Nil{}:
      Back{Nil{}, Host.book{ds}}
    case Host.book{ds} Con{_, bs}:
      Ask.from(ds, C.Num.next(bs))

def Live.turn(n: Nat, r: Back) -> Live:
  match n r:
    case 0n _:
      End{}
    case 1n+p Back{bs, h}:
      Do{bs, i => Live.turn(p, Host.run(h, i))}

def main(i: List<&2, Word(8n)>) -> Live:
  Live.turn(U32.to_nat(4294967295), Host.run(Host.read{Some{Nil{}}}, i))
