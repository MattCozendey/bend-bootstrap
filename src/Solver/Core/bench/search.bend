# The proposer (../propose.bend) as a session, to measure it: bench/search.ts is its host. The commands, with numbers of
# four bytes:
#   B tokens        more of the book. The first other command makes the kept value
#   H from          the def at the index from is a hole now
#   S from          it is as in the book again
#   Q from steps    a search for this hole. The reply: what it says and why (Tell of ../propose.bend), how many
#                   proposals its own check refused, the depth, the steps that are left, and the tokens of the body
#   T from turn     a call of Propose for this hole. The reply: the tokens of the first body, or nothing
#   G from steps proof law..   a program from its laws, and the proofs of these: steps for each program, proof for each
#                   law. The reply: what it says, whether that is all, how many programs the core refused, their size,
#                   the moves, the steps that are left, the laws that are shown, the programs that there were, and the
#                   bodies, each after its number of bytes: the last law first, the program last
#   P register x    sets a limit of ../search_kit.bend

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../impl.bend as C
import ../solver_laws.bend as Sl
import ../proposal.bend as P
import ../search_kit.bend as K
import ../search_book.bend as B
import ../propose.bend as Pr
import ../write.bend as Wr

# A session asks its host with a constructor whose name is Do (Session/impl.bend)
type Live is Type:
  Do{r: List<&2, Word(8n)>, k: List<&2, Word(8n)> -> Live}
  End{}

type Host is Type:
  Host.read{st: Maybe<List<&2, Bk.Item>>}
  Host.book{ds: List<&2, Bk.Def>, kept: B.Kept}

type Back is Type:
  Back{r: List<&2, Word(8n)>, h: Host}

def Body.bytes(v: Maybe<&2, Bk.Term>) -> List<&2, Word(8n)>:
  match v:
    case None{}:
      Nil{}
    case Some{v}:
      Wr.Write.term(v, Nil{})

def Tell.back(x: Pr.Tell, ds: List<&2, Bk.Def>) -> Back:
  match x:
    case Pr.Tell{kept, v, says, bad, why, d, left}:
      Back{
        Con{Sd.Byte.from_u32(says), Con{Sd.Byte.from_u32(why), C.Bytes.four(bad, C.Bytes.four(d, C.Bytes.four(left, Body.bytes(v))))}},
        Host.book{ds, kept}}

def Proposals.bytes(ps: List<&2, P.Proposal>) -> List<&2, Word(8n)>:
  match ps:
    case Con{P.Proposal.fill{Con{Sl.Choice{_, v}, _}, _}, _}:
      Wr.Write.term(v, Nil{})
    case _:
      Nil{}

def Proposed.back(r: B.Kept & List<&2, P.Proposal>, ds: List<&2, Bk.Def>) -> Back:
  (kept, ps) = r
  Back{Proposals.bytes(ps), Host.book{ds, kept}}

# way: the command
def Host.def(way: Nat, d: Maybe<&2, Bk.Def>, +ds: List<&2, Bk.Def>, kept: B.Kept, x: U32) -> Back:
  match way d:
    case _ None{}:
      Back{Nil{}, Host.book{ds, kept}}
    case 0n Some{Bk.Def{+k, T, _, _}}:
      Back{Nil{}, Host.book{ds, Pr.Propose.edit(kept, Sl.Change.put{Bk.Def{k, T, Bk.Term.Ref{k}, True{}}, True{}}, ds)}}
    case 1n Some{d}:
      Back{Nil{}, Host.book{ds, Pr.Propose.edit(kept, Sl.Change.put{d, False{}}, ds)}}
    case 2n Some{Bk.Def{k, _, _, _}}:
      Tell.back(Pr.Hole(kept, k, x), ds)
    case _ Some{Bk.Def{k, _, _, _}}:
      Proposed.back(Pr.Propose(kept, [k], x), ds)

def Def.name(d: Maybe<&2, Bk.Def>) -> List<&2, Word(8n)>:
  match d:
    case None{}:
      Nil{}
    case Some{Bk.Def{k, _, _, _}}:
      k

def Names.at(ns: List<&2, U32>, +ds: List<&2, Bk.Def>) -> List<&2, List<&2, Word(8n)>>:
  match ns:
    case Nil{}:
      Nil{}
    case Con{i, rest}:
      Con{Def.name(List.get(&2, Bk.Def, ds, U32.to_nat(i))), Names.at(rest, ds)}

# each body after the number of its bytes
def Choices.bytes(cs: List<&2, Sl.Choice>) -> List<&2, Word(8n)>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{Sl.Choice{_, v}, rest}:
      +bs = Wr.Write.term(v, Nil{})
      C.Bytes.four(U32.from_nat(List.length(&2, Word(8n), bs)), List.append(&2, Word(8n), bs, Choices.bytes(rest)))

def Choices.or(cs: List<&2, Sl.Choice>, v: Maybe<&2, Bk.Term>) -> List<&2, Sl.Choice>:
  match cs v:
    case Nil{} Some{v}:
      [Sl.Choice{Nil{}, v}]
    case cs _:
      cs

# the bodies, the last law first and the program last, after what the search told
def Group.back(x: Pr.Group, ds: List<&2, Bk.Def>) -> Back:
  match x:
    case Pr.Group{Pr.Tell{kept, v, says, bad, tries, size, left}, cs, shown, seen, done}:
      Back{
        Con{Sd.Byte.from_u32(says), Con{Sd.Byte.from_u32(Bool.pick(U32, done, 1, 0)), C.Bytes.four(bad, C.Bytes.four(size, C.Bytes.four(tries, C.Bytes.four(left, C.Bytes.four(shown, C.Bytes.four(seen, Choices.bytes(Choices.or(cs, v))))))))}},
        Host.book{ds, kept}}

def Host.group(ns: List<&2, U32>, +ds: List<&2, Bk.Def>, kept: B.Kept) -> Back:
  match ns:
    case Con{k, Con{steps, Con{proof, ls}}}:
      Group.back(Pr.Group.of(kept, Def.name(List.get(&2, Bk.Def, ds, U32.to_nat(k))), Names.at(ls, ds), steps, proof), ds)
    case _:
      Back{Nil{}, Host.book{ds, kept}}

def Nums.of(bs: List<&2, Word(8n)>) -> List<&2, U32>:
  match bs:
    case Con{a, Con{b, Con{c, Con{d, rest}}}}:
      Con{U32.or(U32.shln(Sd.Byte.to_u32(a), 24n), U32.or(U32.shln(Sd.Byte.to_u32(b), 16n), U32.or(U32.shln(Sd.Byte.to_u32(c), 8n), Sd.Byte.to_u32(d)))), Nums.of(rest)}
    case _:
      Nil{}

def Kept.limit(kept: B.Kept, i: U32, x: U32) -> B.Kept:
  match kept:
    case B.Kept{q, uses, names, room, top, fits, at}:
      B.Kept{K.Q.set(q, i, x), uses, names, room, top, fits, at}

# the letters are H 72, S 83, Q 81, T 84 and P 80
def Host.two(limit: Bool, +b: U32, ds: List<&2, Bk.Def>, kept: B.Kept, i: U32, r: C.Num) -> Back:
  match limit r:
    case True{} C.Num{x, _}:
      Back{Nil{}, Host.book{ds, Kept.limit(kept, i, x)}}
    case False{} C.Num{x, _}:
      +ds = ds
      Host.def(
        Bool.pick(Nat, U32.is_eq(b, 72), 0n, Bool.pick(Nat, U32.is_eq(b, 83), 1n, Bool.pick(Nat, U32.is_eq(b, 81), 2n, 3n))),
        List.get(&2, Bk.Def, ds, U32.to_nat(i)), ds, kept, x)

def Host.one(b: U32, ds: List<&2, Bk.Def>, kept: B.Kept, r: C.Num) -> Back:
  match r:
    case C.Num{i, rest}:
      +b = b
      Host.two(U32.is_eq(b, 80), b, ds, kept, i, C.Num.next(rest))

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

def Host.make(b: U32, +ds: List<&2, Bk.Def>, bs: List<&2, Word(8n)>) -> Back:
  Host.one(b, ds, Pr.Propose.make(ds), C.Num.next(bs))

# the letter B is 66
def Host.first(more: Bool, st: Maybe<List<&2, Bk.Item>>, b: U32, bs: List<&2, Word(8n)>) -> Back:
  match more:
    case True{}:
      Back{Nil{}, Host.read{Read.go(bs, st)}}
    case False{}:
      Host.make(b, Book.of(Bk.Book.read.done(st)), bs)

# the letter G is 71
def Host.next(group: Bool, b: U32, ds: List<&2, Bk.Def>, kept: B.Kept, bs: List<&2, Word(8n)>) -> Back:
  match group:
    case True{}:
      Host.group(Nums.of(bs), ds, kept)
    case False{}:
      Host.one(b, ds, kept, C.Num.next(bs))

def Host.run(h: Host, i: List<&2, Word(8n)>) -> Back:
  match h i:
    case h Nil{}:
      Back{Nil{}, h}
    case Host.read{st} Con{b, bs}:
      +b = Sd.Byte.to_u32(b)
      Host.first(U32.is_eq(b, 66), st, b, bs)
    case Host.book{ds, kept} Con{b, bs}:
      +b = Sd.Byte.to_u32(b)
      Host.next(U32.is_eq(b, 71), b, ds, kept, bs)

def Live.turn(n: Nat, r: Back) -> Live:
  match n r:
    case 0n _:
      End{}
    case 1n+p Back{bs, h}:
      Do{bs, i => Live.turn(p, Host.run(h, i))}

def main(i: List<&2, Word(8n)>) -> Live:
  Live.turn(U32.to_nat(4294967295), Host.run(Host.read{Some{Nil{}}}, i))
