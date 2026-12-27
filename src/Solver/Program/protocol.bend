import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../solver_contract/spec.bend as Contract
import ../spec.bend as D
import ../Core/impl.bend as C
import ../Core/solver_laws.bend as Sl
import ../Core/write.bend as W
import ./compact.bend as Cp

# Protocol
# ========
#
# What the bytes of the solver's program mean. A number is four bytes, the highest first. The bytes of B are those of
# compact.bend; all else is a book, as Bk.Book.read reads it.
#
#   I                 a new book begins
#   B bytes           more compact bytes of the book
#   O fuel book       the book is whole. The names of its holes are the type of the one def, an enum
#   E book            a change: put, before or drop
#   Q implied book    the questions, as one batch
#   P fuel limits     a page of answers. Only this command has a reply
#
# A check is a batch whose book has no holes.

def Bytes() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

type Cmd is Data:
  Cmd.begin{}
  Cmd.more{bs: Bytes()}
  Cmd.open{fuel: U32, ks: Names()}
  Cmd.edit{c: Sl.Change}
  Cmd.ask{batch: List<&2, D.Question>, implied: Contract.ImpliedVerdict}
  Cmd.page{fuel: U32, limits: Contract.Limits}
  # bytes that are no command change nothing
  Cmd.bad{}

# What was sent
# -------------

# the book and the questions that the commands gave, whatever the program does with them
type Sent is Data:
  Sent.bytes{bs: Bytes()}
  Sent.book{i: D.Instance}
  Sent.asked{i: D.Instance, batch: List<&2, D.Question>, implied: Contract.ImpliedVerdict}

def Sent.read(ds: Maybe<List<&2, Bk.Def>>, ks: Names()) -> Sent:
  match ds:
    case Some{ds}:
      Sent.book{D.Instance{ds, ks}}
    case None{}:
      Sent.bytes{Nil{}}

# a change takes the questions away: they were about the book before it
def Sent.next(x: Sent, c: Cmd) -> Sent:
  match x c:
    case _ Cmd.begin{}:
      Sent.bytes{Nil{}}
    case Sent.bytes{old} Cmd.more{bs}:
      Sent.bytes{List.append(&2, Word(8n), old, bs)}
    case Sent.bytes{bs} Cmd.open{_, ks}:
      Sent.read(Cp.Unpack.read(bs), ks)
    case Sent.book{i} Cmd.edit{c}:
      Sent.book{Sl.Instance.change(i, c)}
    case Sent.asked{i, _, _} Cmd.edit{c}:
      Sent.book{Sl.Instance.change(i, c)}
    case Sent.book{i} Cmd.ask{batch, implied}:
      Sent.asked{i, batch, implied}
    case Sent.asked{i, _, _} Cmd.ask{batch, implied}:
      Sent.asked{i, batch, implied}
    case x _:
      x

def Sent.after(cs: List<&2, Cmd>, x: Sent) -> Sent:
  match cs:
    case Nil{}:
      x
    case Con{c, rest}:
      Sent.after(rest, Sent.next(x, c))

# the instance that was sent, or an empty one
def Sent.instance(x: Sent) -> D.Instance:
  match x:
    case Sent.bytes{_}:
      D.Instance{Nil{}, Nil{}}
    case Sent.book{i}:
      i
    case Sent.asked{i, _, _}:
      i

# What a page says
# ----------------

# rows: all that the page says. left: the fuel that is left
type Reply is Data:
  Reply{rows: List<&2, Sl.Row>, left: U32, done: Bool}

# Reading a command
# -----------------

def Byte.num(+b: Word(8n)) -> Nat:
  U32.to_nat(Sd.Byte.to_u32(b))

def Name.byte(k: List<&2, Word(8n)>) -> Nat:
  match k:
    case Con{b, Nil{}}:
      Byte.num(b)
    case _:
      255n

def Claim.read(n: Nat) -> Maybe<&2, D.Claim>:
  match n:
    case 0n:
      Some{D.Claim.Proven{}}
    case 1n:
      Some{D.Claim.True{}}
    case _:
      None{}

def Tag.read(n: Nat) -> Maybe<&2, Contract.Tag>:
  match n:
    case 0n:
      Some{Contract.Ignore{}}
    case 1n:
      Some{Contract.Obey{}}
    case 2n:
      Some{Contract.Break{}}
    case _:
      None{}

def Implied.read(n: Nat) -> Maybe<&2, Contract.ImpliedVerdict>:
  match n:
    case 0n:
      Some{Contract.ImpliedVerdict.Nothing{}}
    case 1n:
      Some{Contract.ImpliedVerdict.Found{}}
    case 2n:
      Some{Contract.ImpliedVerdict.None{}}
    case _:
      None{}

# the questions, the first one first, and the positions that belong to the question whose def comes before them
type Batch is Data:
  Batch{asked: List<&2, D.Asked>, qs: List<&2, D.Question>}

def Batch.ask(k: List<&2, Word(8n)>, claim: Maybe<&2, D.Claim>, tag: Maybe<&2, Contract.Tag>, x: Maybe<&2, Batch>) -> Maybe<&2, Batch>:
  match claim tag x:
    case Some{c} Some{t} Some{Batch{asked, qs}}:
      Some{Batch{Con{D.Asked{D.Position{k, c}, t}, asked}, qs}}
    case _ _ _:
      None{}

def Batch.close(tag: Maybe<&2, Contract.Tag>, x: Maybe<&2, Batch>) -> Maybe<&2, Batch>:
  match tag x:
    case Some{t} Some{Batch{asked, qs}}:
      Some{Batch{Nil{}, Con{D.Question{asked, t}, qs}}}
    case _ _:
      None{}

# A question is a def with the tag of all that it does not name, as the one name of its type. After it comes a def for each
# position that it names: the def's name, and a claim and a tag as the names of its type
def Batch.read(ds: List<&2, Bk.Def>) -> Maybe<&2, Batch>:
  match ds:
    case Nil{}:
      Some{Batch{Nil{}, Nil{}}}
    case Con{Bk.Def{_, Bk.Term.Enu{Con{t, Nil{}}}, _, _}, rest}:
      Batch.close(Tag.read(Name.byte(t)), Batch.read(rest))
    case Con{Bk.Def{k, Bk.Term.Enu{Con{c, Con{t, Nil{}}}}, _, _}, rest}:
      Batch.ask(k, Claim.read(Name.byte(c)), Tag.read(Name.byte(t)), Batch.read(rest))
    case _:
      None{}

def Batch.cmd(x: Maybe<&2, Batch>, implied: Maybe<&2, Contract.ImpliedVerdict>) -> Cmd:
  match x implied:
    case Some{Batch{Nil{}, qs}} Some{v}:
      Cmd.ask{qs, v}
    case _ _:
      Cmd.bad{}

def Ask.read(ds: Maybe<List<&2, Bk.Def>>, implied: Maybe<&2, Contract.ImpliedVerdict>) -> Cmd:
  match ds:
    case Some{ds}:
      Batch.cmd(Batch.read(ds), implied)
    case None{}:
      Cmd.bad{}

# The first def says what to do: the type of no name puts the second def, of one name k puts it before k. Its flag says that
# the second def is a hole. With no second def the def k goes
def Edit.read(ds: Maybe<List<&2, Bk.Def>>) -> Cmd:
  match ds:
    case Some{Con{Bk.Def{_, Bk.Term.Enu{Nil{}}, _, o}, Con{d, Nil{}}}}:
      Cmd.edit{Sl.Change.put{d, o}}
    case Some{Con{Bk.Def{_, Bk.Term.Enu{Con{k, Nil{}}}, _, o}, Con{d, Nil{}}}}:
      Cmd.edit{Sl.Change.before{d, k, o}}
    case Some{Con{Bk.Def{_, Bk.Term.Enu{Con{k, Nil{}}}, _, _}, Nil{}}}:
      Cmd.edit{Sl.Change.drop{k}}
    case _:
      Cmd.bad{}

def Open.read(fuel: U32, ds: Maybe<List<&2, Bk.Def>>) -> Cmd:
  match ds:
    case Some{Con{Bk.Def{_, Bk.Term.Enu{ks}, _, _}, Nil{}}}:
      Cmd.open{fuel, ks}
    case _:
      Cmd.bad{}

def Open.num(r: C.Num) -> Cmd:
  match r:
    case C.Num{fuel, bs}:
      Open.read(fuel, Bk.Book.read(bs))

def Page.four(r: C.Num, fuel: U32, a: U32, w: U32, c: U32) -> Cmd:
  match r:
    case C.Num{k, _}:
      Cmd.page{fuel, Contract.Limits{a, w, c, k}}

def Page.three(r: C.Num, fuel: U32, a: U32, w: U32) -> Cmd:
  match r:
    case C.Num{c, bs}:
      Page.four(C.Num.next(bs), fuel, a, w, c)

def Page.two(r: C.Num, fuel: U32, a: U32) -> Cmd:
  match r:
    case C.Num{w, bs}:
      Page.three(C.Num.next(bs), fuel, a, w)

def Page.one(r: C.Num, fuel: U32) -> Cmd:
  match r:
    case C.Num{a, bs}:
      Page.two(C.Num.next(bs), fuel, a)

def Page.num(r: C.Num) -> Cmd:
  match r:
    case C.Num{fuel, bs}:
      Page.one(C.Num.next(bs), fuel)

def Implied.cmd(bs: Bytes()) -> Cmd:
  match bs:
    case Con{b, rest}:
      Ask.read(Bk.Book.read(rest), Implied.read(Byte.num(b)))
    case Nil{}:
      Cmd.bad{}

# the letters: I 73, B 66, O 79, E 69, Q 81, P 80
type Letter is Data:
  Letter.i{}
  Letter.b{}
  Letter.o{}
  Letter.e{}
  Letter.q{}
  Letter.p{}
  Letter.no{}

def Letter.of(+b: U32) -> Letter:
  Bool.pick(Letter, U32.is_eq(b, 73), Letter.i{}, Bool.pick(Letter, U32.is_eq(b, 66), Letter.b{}, Bool.pick(Letter, U32.is_eq(b, 79), Letter.o{},
    Bool.pick(Letter, U32.is_eq(b, 69), Letter.e{}, Bool.pick(Letter, U32.is_eq(b, 81), Letter.q{}, Bool.pick(Letter, U32.is_eq(b, 80), Letter.p{}, Letter.no{}))))))

def Cmd.of(l: Letter, bs: Bytes()) -> Cmd:
  match l:
    case Letter.i{}:
      Cmd.begin{}
    case Letter.b{}:
      Cmd.more{bs}
    case Letter.o{}:
      Open.num(C.Num.next(bs))
    case Letter.e{}:
      Edit.read(Bk.Book.read(bs))
    case Letter.q{}:
      Implied.cmd(bs)
    case Letter.p{}:
      Page.num(C.Num.next(bs))
    case Letter.no{}:
      Cmd.bad{}

def Cmd.read(bs: Bytes()) -> Cmd:
  match bs:
    case Con{b, rest}:
      Cmd.of(Letter.of(Sd.Byte.to_u32(b)), rest)
    case Nil{}:
      Cmd.bad{}

def Cmds.read(cs: List<&2, Bytes()>) -> List<&2, Cmd>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{c, rest}:
      Con{Cmd.read(c), Cmds.read(rest)}
