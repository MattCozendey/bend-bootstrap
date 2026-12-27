# The proposer (../propose.bend) as a session, to measure it: bench/search.ts is its host. The commands, with numbers of
# four bytes:
#   B tokens        more of the book. The first other command makes the kept value
#   H from          the def at the index from is a hole now. H, S, Q and T carry the tokens of the def after their
#                   numbers (getDefTokens of book.ts): the session keeps no parsed book once its kept value is made
#   S from          it is as in the book again
#   Q from steps    a search for this hole. The reply: what it says and why (Tell of ../propose.bend), how many
#                   proposals its own check refused, the depth, the steps that are left, and the tokens of the body
#   T from turn     a call of Propose for this hole. The reply: the tokens of the first body, or nothing
#   G from steps proof law..   a program from its laws, and the proofs of these: steps for each program, proof for each
#                   law. The reply: how it stands to the program of the book (Same), what it says, whether that is all, how many programs the core refused, their size,
#                   the moves, the steps that are left, the laws that are shown, the programs that there were, and the
#                   bodies, each after its number of bytes: the last law first, the program last
#   P register x    sets a limit of ../search_kit.bend

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../impl.bend as C
import ../solver_laws.bend as Sl
import ../proposal.bend as P
import ../store.bend as S
import ../search_kit.bend as K
import ../search_make.bend as M
import ../search_out.bend as O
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

# A program with the proofs of its laws
# ------------------------------------

# cs: the bodies, that of the program last. tell: what the search for the program told last. shown: how many laws the
# last program has a proof of. seen: how many programs there were
type Group is Type:
  Group{tell: Pr.Tell, cs: List<&2, Sl.Choice>, shown: U32, seen: U32, done: Bool}

type Shown is Type:
  Shown{kept: B.Kept, cs: List<&2, Sl.Choice>, n: U32, all: Bool}

def Shown.told(x: Pr.Tell, k: List<&2, Word(8n)>, cs: List<&2, Sl.Choice>, n: U32) -> Shown:
  match x:
    case Pr.Tell{kept, Some{v}, _, _, _, _, _}:
      Shown{kept, Con{Sl.Choice{k, v}, cs}, U32.inc(n), True{}}
    case Pr.Tell{kept, None{}, _, _, _, _, _}:
      Shown{kept, cs, n, False{}}

# proofs for the laws ks, until one is not found
def Laws.show(ks: List<&2, List<&2, Word(8n)>>, x: Shown, +steps: U32) -> Shown:
  match ks x:
    case Con{+k, rest} Shown{kept, cs, n, True{}}:
      Laws.show(rest, Shown.told(Pr.Hole(kept, k, steps), k, cs, n), steps)
    case _ x:
      x

def Group.shown(x: Shown, k: List<&2, Word(8n)>, v: Maybe<&2, Bk.Term>, says: U32, bad: U32, tries: U32, size: U32, left: U32, seen: U32) -> Group:
  match x:
    case Shown{kept, cs, n, all}:
      Group{Pr.Tell{B.Kept.open(kept, k), v, says, bad, tries, size, left}, cs, n, U32.inc(seen), all}

def Group.told(x: Pr.Tell, +k: List<&2, Word(8n)>, ks: List<&2, List<&2, Word(8n)>>, steps: U32, shown: U32, seen: U32) -> Group:
  match x:
    case Pr.Tell{kept, None{}, says, bad, tries, size, left}:
      Group{Pr.Tell{kept, None{}, says, bad, tries, size, left}, Nil{}, shown, seen, True{}}
    case Pr.Tell{kept, Some{+v}, says, bad, tries, size, left}:
      Group.shown(Laws.show(ks, Shown{B.Kept.body(kept, k, v), [Sl.Choice{k, v}], 0, True{}}, steps), k, Some{v}, says, bad, tries, size, left, seen)

# the program k with the laws ks: steps for each search of a program, and proof for each law. n: at most so many programs
def Group.go(n: Nat, x: Group, +k: List<&2, Word(8n)>, +ks: List<&2, List<&2, Word(8n)>>, +steps: U32, +proof: U32) -> Group:
  match n x:
    case 1n+p Group{Pr.Tell{kept, _, _, _, _, _, _}, _, shown, +seen, False{}}:
      Group.go(p, Group.told(Pr.Program(kept, k, ks, steps, seen, 0), k, ks, proof, shown, seen), k, ks, steps, proof)
    case _ x:
      x

def Group.of(kept: B.Kept, k: List<&2, Word(8n)>, ks: List<&2, List<&2, Word(8n)>>, steps: U32, proof: U32) -> Group:
  Group.go(8n, Group{Pr.Tell{kept, None{}, 0, 0, 0, 0, 0}, Nil{}, 0, 0, False{}}, k, ks, steps, proof)

# Whether two programs are the same
# ---------------------------------
#
# The program of the book is the body of its def, and the other one, which calls this def where it calls itself, is
# the body of another def. When the two agree on all arguments, the program of the book does what the other one says,
# and only one program that ends can do that.

def SAMPLES() -> U32:
  400

def Name.other(k: List<&2, Word(8n)>, b: U32) -> List<&2, Word(8n)>:
  Con{Sd.Byte.from_u32(b), k}

def Calls.same(us: List<&2, Bk.Quan>, f: Bk.Term, i: Nat) -> Bk.Term:
  match us i:
    case Con{u, rest} 1n++p:
      Calls.same(rest, Bk.Term.App{u, f, Bk.Term.Var{p}}, p)
    case _ _:
      f

def Same.end(+n: Nat, +us: List<&2, Bk.Quan>, T: Bk.Term, f: Bk.Term, g: Bk.Term) -> Bk.Term:
  Bk.Term.Eql{Calls.same(us, f, n), Calls.same(us, g, n), T}

# for all arguments that the type T has, f and g give the same
def Same.type(T: Bk.Term, +us: List<&2, Bk.Quan>, f: Bk.Term, g: Bk.Term) -> Bk.Term:
  match T:
    case Bk.Term.All{+u, A, B}:
      Bk.Term.All{u, A, Same.type(B, Con{u, us}, f, g)}
    case T:
      Same.end(List.length(&2, Bk.Quan, us), List.reverse(&2, Bk.Quan, us), T, f, g)

# says: 0 not known, 1 they convert, 2 they agree in all samples, and no sample is undecided, 3 they differ
type Same is Type:
  Same{q: K.Q, says: U32}

def Same.of(ok: Bool, some: Bool, ws: List<&2, M.Due>) -> U32:
  match ok some ws:
    case False{} _ _:
      3
    case True{} True{} Nil{}:
      2
    case _ _ _:
      0

def Same.say(q: K.Q, +a: U32, +b: U32, +l: U32, +nat: U32) -> Same:
  K.On(Same, K.Within(q, 20000, q => K.Q.conv(q, 0, S.Ref.ref(a), S.Ref.ref(b))), q => +one =>
  K.If(Same, U32.is_eq(one, 1), q,
    q => Same{q, 1},
    q => K.Type.of(Same, q, l, q => +t =>
    M.Cases.on(Same, M.Cases.of(1200n, q, t, 0, SAMPLES(), S.Ref.ref(nat), Nil{}), q => +cs =>
    M.Dues.on(Same, M.Cases.say(M.Dues.of(cs), q, 20000, 1), q => +ok => +ws =>
    Same{q, Same.of(ok, Bool.not(List.is_empty(&2, M.Case, cs)), ws)})))))

def Same.told(x: Same, uses: Array<U32>, x2: O.Names, room: U32, top: U32) -> B.Kept & U32:
  match x:
    case Same{q, says}:
      (B.Kept{q, uses, x2, room, top, True{}, B.At.none{}}, says)

def Same.named(r: Pr.Numbers, q: K.Q, uses: Array<U32>, room: U32, top: U32) -> B.Kept & U32:
  match r:
    case Pr.Numbers{x, Con{nat, Con{l, Con{b, Con{a, _}}}}}:
      Same.told(Same.say(B.Q.begin(q, 20000000), a, b, l, nat), uses, x, room, top)
    case Pr.Numbers{x, _}:
      (B.Kept{q, uses, x, room, top, True{}, B.At.none{}}, 0)

def Same.kept(kept: B.Kept, ks: List<&2, List<&2, Word(8n)>>) -> B.Kept & U32:
  match kept:
    case B.Kept{q, uses, x, room, top, _, _}:
      Same.named(Pr.Numbers.of(ks, Pr.Numbers{x, Nil{}}), q, uses, room, top)

def Same.drop(r: B.Kept & U32, a: List<&2, Word(8n)>, b: List<&2, Word(8n)>, c: List<&2, Word(8n)>) -> B.Kept & U32:
  (kept, says) = r
  (B.Kept.open(B.Kept.drop(B.Kept.drop(kept, a), b), c), says)

# whether v is the program d of the book. d is a hole, and stays one
def Same.body(kept: B.Kept, d: Maybe<&2, Bk.Def>, v: Maybe<&2, Bk.Term>) -> B.Kept & U32:
  match d v:
    case Some{Bk.Def{+k, +T, w, _}} Some{v}:
      +b = Name.other(k, 39)
      +l = Name.other(k, 34)
      Same.drop(
        Same.kept(
          B.Kept.put(
            B.Kept.put(B.Kept.body(kept, k, w), Bk.Def{b, T, v, False{}}, False{}),
            Bk.Def{l, Same.type(T, Nil{}, Bk.Term.Ref{k}, Bk.Term.Ref{b}), Bk.Term.Ref{l}, True{}}, True{}),
          [k, b, l, Pr.NAT()]),
        l, b, k)
    case _ _:
      (kept, 0)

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
def Held.kept(r: K.Q & U32, uses: Array<U32>, x: O.Names, room: U32, top: U32, fits: Bool, at: B.At) -> B.Kept & U32:
  (q, n) = r
  (B.Kept{q, uses, x, room, top, fits, at}, n)

# how many small cases the last program holds
def Held.of(kept: B.Kept) -> B.Kept & U32:
  match kept:
    case B.Kept{q, uses, x, room, top, fits, at}:
      Held.kept(K.Q.get(q, K.Reg.held()), uses, x, room, top, fits, at)

def Group.held(r: B.Kept & U32, bs: List<&2, Word(8n)>, ds: List<&2, Bk.Def>) -> Back:
  (kept, n) = r
  Back{C.Bytes.four(n, bs), Host.book{ds, kept}}

def Group.same(r: B.Kept & U32, v: Maybe<&2, Bk.Term>, says: U32, bad: U32, tries: U32, size: U32, left: U32, cs: List<&2, Sl.Choice>, shown: U32, seen: U32, done: Bool, ds: List<&2, Bk.Def>) -> Back:
  match r:
    case (kept, same):
      Group.held(Held.of(kept),
        Con{Sd.Byte.from_u32(same), Con{Sd.Byte.from_u32(says), Con{Sd.Byte.from_u32(Bool.pick(U32, done, 1, 0)), C.Bytes.four(bad, C.Bytes.four(size, C.Bytes.four(tries, C.Bytes.four(left, C.Bytes.four(shown, C.Bytes.four(seen, Choices.bytes(Choices.or(cs, v))))))))}}},
        ds)

def Group.back(x: Group, d: Maybe<&2, Bk.Def>, ds: List<&2, Bk.Def>) -> Back:
  match x:
    case Group{Pr.Tell{kept, +v, says, bad, tries, size, left}, cs, shown, seen, done}:
      Group.same(Same.body(kept, d, v), v, says, bad, tries, size, left, cs, shown, seen, done, ds)

def Host.group(ns: List<&2, U32>, +ds: List<&2, Bk.Def>, kept: B.Kept) -> Back:
  match ns:
    case Con{k, Con{steps, Con{proof, ls}}}:
      +d: Maybe<&2, Bk.Def> = List.get(&2, Bk.Def, ds, U32.to_nat(k))
      Group.back(Group.of(kept, Def.name(d), Names.at(ls, ds), steps, proof), d, ds)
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

# the def that comes after the numbers of a command, as the tokens of a book with it alone, so that the session
# keeps no parsed book: only the kept value has it
def Def.go(bs: List<&2, Word(8n)>, st: Maybe<List<&2, Bk.Item>>) -> Maybe<List<&2, Bk.Item>>:
  match bs:
    case Con{tag, Con{b, rest}}:
      Def.go(rest, Bk.Book.read.step(st, tag, b))
    case _:
      st

def Def.first(r: Maybe<List<&2, Bk.Def>>, d: Maybe<&2, Bk.Def>) -> Maybe<&2, Bk.Def>:
  match r:
    case Some{Con{e, _}}:
      Some{e}
    case _:
      d

def Def.read(bs: List<&2, Word(8n)>, d: Maybe<&2, Bk.Def>) -> Maybe<&2, Bk.Def>:
  Def.first(Bk.Book.read.done(Def.go(Con{Sd.Byte.from_u32(11), Con{Sd.Byte.from_u32(0), bs}}, Some{Nil{}})), d)

# the letters are H 72, S 83, Q 81, T 84 and P 80
def Host.two(limit: Bool, +b: U32, ds: List<&2, Bk.Def>, kept: B.Kept, i: U32, r: C.Num) -> Back:
  match limit r:
    case True{} C.Num{x, _}:
      Back{Nil{}, Host.book{ds, Kept.limit(kept, i, x)}}
    case False{} C.Num{x, more}:
      +ds = ds
      Host.def(
        Bool.pick(Nat, U32.is_eq(b, 72), 0n, Bool.pick(Nat, U32.is_eq(b, 83), 1n, Bool.pick(Nat, U32.is_eq(b, 81), 2n, 3n))),
        Def.read(more, List.get(&2, Bk.Def, ds, U32.to_nat(i))), ds, kept, x)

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

def Host.make(b: U32, ds: List<&2, Bk.Def>, bs: List<&2, Word(8n)>) -> Back:
  Host.one(b, Nil{}, Pr.Propose.make(ds), C.Num.next(bs))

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
