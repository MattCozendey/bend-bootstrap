# Results a client gets from the engine and its server.
# ===================================================

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Compiler/shared.bend as Cfg
import ../../Compiler/Names/impl.bend as Nm
import ../../Compiler/Native/impl.bend as Nt
import ../../Compiler/Drive/impl.bend as Dr
import ../../Compiler/Build/impl.bend as Bd
import ../../Compiler/Facts/impl.bend as Fx
import ../../Incremental/impl.bend as Inc
import ../../Incremental/Engine/steps.bend as Is
import ../../Targets/shared/walk.bend as Wk
import ../../Targets/shared/log.bend as Logs
import ./core.bend as Sc

def Bytes() -> Data:
  List<&2, Word(8n)>

def Book() -> Data:
  List<&2, Bk.Def>

# The book of the requests
# ------------------------

# take each of the defs es in place of the one with its name
def Book.takes(es: Book()) -> List<&2, Inc.DefDelta>:
  match es:
    case Nil{}:
      Nil{}
    case Con{d, rest}:
      Con{Inc.DefDelta.upsert{d}, Book.takes(rest)}

# The current book stays when the request contains no book.
def Book.upserted(b: Maybe<Book()>, ds: Book()) -> Book():
  match b:
    case Some{es}:
      Inc.Book.apply_deltas(ds, Book.takes(es))
    case None{}:
      ds

def Book.loaded(b: Maybe<Book()>, ds: Book()) -> Book():
  match b:
    case Some{es}:
      es
    case None{}:
      ds

# the book after the command c, when it was ds
def Cmd.book(c: Sc.Cmd, ds: Book()) -> Book():
  match c:
    case Sc.Cmd.load{p}:
      Book.loaded(Bk.Book.read(p), ds)
    case Sc.Cmd.upsert{p}:
      Book.upserted(Bk.Book.read(p), ds)
    case Sc.Cmd.remove{k}:
      Inc.Book.apply_deltas(ds, [Inc.DefDelta.remove{k}])
    case _:
      ds

# the book after the requests qs, when it was ds
def Requests.book(qs: List<&2, Bytes()>, ds: Book()) -> Book():
  match qs:
    case Nil{}:
      ds
    case Con{q, rest}:
      Requests.book(rest, Cmd.book(Sc.Cmd.read(q), ds))

def Cmd.is_compile(c: Sc.Cmd) -> Bool:
  match c:
    case Sc.Cmd.compile{}:
      True{}
    case _:
      False{}

def Requests.have_compile(qs: List<&2, Bytes()>) -> Bool:
  match qs:
    case Nil{}:
      False{}
    case Con{q, rest}:
      Bool.or(Cmd.is_compile(Sc.Cmd.read(q)), Requests.have_compile(rest))

# the letter of a command or of a reply
def Letter(c: U32) -> Word(8n):
  Sd.Byte.from_u32(c)

# C compiles. N asks for the next part.
def Compile() -> Bytes():
  [Letter(67)]

def Next() -> Bytes():
  [Letter(78)]

# The replies
# -----------

# what the host of the session l gets when it sends the requests qs: a reply for each, which
# is empty when the session has ended before it
def Live.replies(qs: List<&2, Bytes()>, l: Sc.Live) -> List<&2, Bytes()>:
  match qs l:
    case Con{q, rest} Sc.Do{r, k}:
      Con{r, Live.replies(rest, k(q))}
    case Con{_, rest} Sc.End{}:
      Con{Nil{}, Live.replies(rest, Sc.End{})}
    case Nil{} Sc.Do{r, _}:
      [r]
    case Nil{} Sc.End{}:
      [Nil{}]

def Server.replies(~live: Nat -> Bd.Own -> Nat -> Bytes() -> Sc.Live, t: Nat, o: Bd.Own, n: Nat, qs: List<&2, Bytes()>) -> List<&2, Bytes()>:
  match qs:
    case Nil{}:
      Nil{}
    case Con{q, rest}:
      Live.replies(rest, live(t, o, n, q))

def Server.serves(~live: Nat -> Bd.Own -> Nat -> Bytes() -> Sc.Live, t: Nat, o: Bd.Own, n: Nat, +qs: List<&2, Bytes()>) -> List<&2, Bytes()>:
  Server.replies(~live, Nat.add(List.length(&2, Bytes(), qs), t), o, n, qs)

def Client.replies(~live: Nat -> Bd.Own -> Nat -> Bytes() -> Sc.Live,
  t: Nat, o: Bd.Own, n: Nat, before: List<&2, Bytes()>, after: List<&2, Bytes()>) -> List<&2, Bytes()>:
  Server.replies(~live, t, o, n, List.append(&2, Bytes(), before, Con{Compile(), after}))

def Reply.is_last(r: Bytes()) -> Bool:
  match r:
    case Con{l, _}:
      U32.is_eq(Sd.Byte.to_u32(l), 77)
    case Nil{}:
      False{}

# whether the last one of the replies rs is the last part of a module
def Replies.are_done(rs: List<&2, Bytes()>) -> Bool:
  match rs:
    case Nil{}:
      False{}
    case Con{r, Nil{}}:
      Reply.is_last(r)
    case Con{_, Con{r, rest}}:
      Replies.are_done(Con{r, rest})

# each reply has fewer than 2^32 bytes. A longer one is in no memory
def Replies.are_small(rs: List<&2, Bytes()>) -> Bool:
  match rs:
    case Nil{}:
      True{}
    case Con{r, rest}:
      Nt.Nat.fits(List.length(&2, Word(8n), r)) && Replies.are_small(rest)

def Cmd.is_halt(c: Sc.Cmd) -> Bool:
  match c:
    case Sc.Cmd.halt{}:
      True{}
    case _:
      False{}

def Requests.have_halt(qs: List<&2, Bytes()>) -> Bool:
  match qs:
    case Nil{}:
      False{}
    case Con{q, rest}:
      Bool.or(Cmd.is_halt(Sc.Cmd.read(q)), Requests.have_halt(rest))

# the requests before, then C, and then N m times
def Requests.whole(before: List<&2, Bytes()>, m: Nat) -> List<&2, Bytes()>:
  List.append(&2, Bytes(), before, Con{Compile(), List.replicate(Bytes(), m, Next())})

type Session<-E: Data, -H: Data> is Data:
  Session{engine: E, host: H}

def Session.bytes(~E: Data, ~H: Data, ~join: H -> Bytes(), s: Session<E, H>) -> Bytes():
  match s:
    case Session{_, out}:
      join(out)

def History(~E: Data, ~H: Data, ~load: Book() -> E -> E, ~edit: List<&2, Inc.DefDelta> -> E -> E,
  ~compile: E -> H -> Session<E, H>, ~join: H -> Bytes(), xs: List<&2, Is.Step>, s: Session<E, H>) -> Bytes():
  match xs s:
    case Nil{} Session{en, h}:
      Session.bytes(~E, ~H, ~join, compile(en, h))
    case Con{Is.Step.load{ds}, rest} Session{en, h}:
      History(~E, ~H, ~load, ~edit, ~compile, ~join, rest, Session{load(ds, en), h})
    case Con{Is.Step.edit{es}, rest} Session{en, h}:
      History(~E, ~H, ~load, ~edit, ~compile, ~join, rest, Session{edit(es, en), h})
    case Con{Is.Step.compile{}, rest} Session{en, h}:
      History(~E, ~H, ~load, ~edit, ~compile, ~join, rest, compile(en, h))

# Each host has the fresh program after any edits and a final compile.
def Incremental(~after: Bd.Own -> Nat -> List<&2, Is.Step> -> Bytes(),
  ~build: Bd.Own -> Nat -> Book() -> Bytes(), ~same: Bd.Own -> Nat -> Book() -> Bytes() -> Bytes() -> Type) -> Type:
  @+o: Bd.Own -> @+n: Nat -> @+xs: List<&2, Is.Step> -> @+ds: Book() ->
  @+eq: Is.Books.same(ds, Is.Book.steps(xs, Nil{})) ->
  same(o, n, ds, after(o, n, xs), build(o, n, ds))

# The actual assembled program meets all four target promises.
def Incremental.right(~after: Bd.Own -> Nat -> List<&2, Is.Step> -> Bytes(), ~right: Bytes() -> Bytes() -> Type) -> Type:
  @+o: Bd.Own -> @+n: Nat -> @+xs: List<&2, Is.Step> -> @+p: Bytes() -> @+ds: Book() ->
  @+read: {Bk.Book.read(p) == Some{ds} : Maybe<Book()>} ->
  @+few: {Bd.Bytes.are_few(p, 0) == True{} : Bool} ->
  @+eq: Is.Books.same(ds, Is.Book.steps(xs, Nil{})) ->
  right(after(o, n, xs), p)

# The last module part yields the program for the book at C.
def Client.fresh(~live: Nat -> Bd.Own -> Nat -> Bytes() -> Sc.Live, ~join: List<&2, Bytes()> -> Bytes(),
  ~build: Bd.Own -> Nat -> Book() -> Bytes(), ~same: Bd.Own -> Nat -> Book() -> Bytes() -> Bytes() -> Type) -> Type:
  @+o: Bd.Own -> @+n: Nat -> @+t: Nat -> @+before: List<&2, Bytes()> -> @+after: List<&2, Bytes()> ->
  {Requests.have_compile(after) == False{} : Bool} ->
  {Replies.are_done(Client.replies(~live, t, o, n, before, after)) == True{} : Bool} ->
  {Replies.are_small(Client.replies(~live, t, o, n, before, after)) == True{} : Bool} ->
  same(o, n, Requests.book(before, Nil{}), join(Client.replies(~live, t, o, n, before, after)),
    build(o, n, Requests.book(before, Nil{})))

# The actual client program meets all four target promises.
def Client.right(~live: Nat -> Bd.Own -> Nat -> Bytes() -> Sc.Live, ~join: List<&2, Bytes()> -> Bytes(),
  ~right: Bytes() -> Bytes() -> Type) -> Type:
  @+o: Bd.Own -> @+n: Nat -> @+t: Nat -> @+before: List<&2, Bytes()> -> @+after: List<&2, Bytes()> ->
  @+p: Bytes() -> @+ds: Book() ->
  {Requests.have_compile(after) == False{} : Bool} ->
  {Replies.are_done(Client.replies(~live, t, o, n, before, after)) == True{} : Bool} ->
  {Replies.are_small(Client.replies(~live, t, o, n, before, after)) == True{} : Bool} ->
  @+read: {Bk.Book.read(p) == Some{ds} : Maybe<Book()>} ->
  @+few: {Bd.Bytes.are_few(p, 0) == True{} : Bool} ->
  @+eq: Is.Books.same(ds, Requests.book(before, Nil{})) ->
  right(join(Client.replies(~live, t, o, n, before, after)), p)

# A compile always has a final part after sufficiently many N requests.
def Client.finishes(~live: Nat -> Bd.Own -> Nat -> Bytes() -> Sc.Live) -> Type:
  @+o: Bd.Own -> @+n: Nat -> @+t: Nat -> @+before: List<&2, Bytes()> ->
  {Requests.have_halt(before) == False{} : Bool} ->
  Sigma<Nat, m => {Replies.are_done(Server.serves(~live, t, o, n, Requests.whole(before, m))) == True{} : Bool}>

# the letter of a side: c for the calls of a def, v for its value
def Side.letter(value: Bool) -> U32:
  match value:
    case True{}:
      118
    case False{}:
      99

def Side.of(value: Bool) -> Nt.Side:
  match value:
    case True{}:
      Nt.Side.value{}
    case False{}:
      Nt.Side.call{}

# G asks for the log of one side of the def k.
def Log(value: Bool, k: List<&2, Word(8n)>) -> Bytes():
  Con{Letter(71), Con{Letter(Side.letter(value)), k}}

# whether the requests only ask for parts or logs
def Cmd.is_quiet(c: Sc.Cmd) -> Bool:
  match c:
    case Sc.Cmd.next{}:
      True{}
    case Sc.Cmd.log{_, _}:
      True{}
    case _:
      False{}

def Requests.are_quiet(qs: List<&2, Bytes()>) -> Bool:
  match qs:
    case Nil{}:
      True{}
    case Con{q, rest}:
      Cmd.is_quiet(Sc.Cmd.read(q)) && Requests.are_quiet(rest)

def Replies.last(rs: List<&2, Bytes()>) -> Bytes():
  Maybe.default(&2, Bytes(), List.last(&2, Bytes(), rs), Nil{})

# the requests before, then C, then the requests quiet, and then G for one side of the def k
def Requests.log(before: List<&2, Bytes()>, quiet: List<&2, Bytes()>, value: Bool, k: List<&2, Word(8n)>) -> List<&2, Bytes()>:
  List.append(&2, Bytes(), before, Con{Compile(), List.append(&2, Bytes(), quiet, [Log(value, k)])})

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def Names.have(ks: Names(), +k: List<&2, Word(8n)>) -> Bool:
  match ks:
    case Nil{}:
      False{}
    case Con{j, rest}:
      Sd.Name.is_eq(j, k) || Names.have(rest, k)

def Names.are_in(js: Names(), +ks: Names()) -> Bool:
  match js:
    case Nil{}:
      True{}
    case Con{j, rest}:
      Names.have(ks, j) && Names.are_in(rest, ks)

# whether the defs of the book ds with their names in ks use only names in ks. A def uses the
# names in its term; those in its type are no part of the program
def Book.is_apart(ds: Book(), +ks: Names()) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{+d, rest}:
      (Bool.not(Names.have(ks, Bd.Def.name(d))) || Names.are_in(Bd.Def.names(d), ks)) && Book.is_apart(rest, ks)

# Solver recognition affects the code of every def.
def Book.found(+ds: Book()) -> Bool:
  Fx.Book.is_found_whole(Bd.Known.work(Bd.Defs.of(ds)), ds)

# the book es has the defs of the book ds with the names ks as they were: the same terms, or
# none for a name that had none. The solver gives the same answer for both books.
def Book.keeps(ks: Names(), +ds: Book(), +es: Book()) -> Data:
  match ks:
    case Nil{}:
      {Book.found(es) == Book.found(ds) : Bool}
    case Con{+k, rest}:
      Sigma<&2, &2, {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(es)) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) : Maybe<&2, Bk.Def>}, _ => Book.keeps(rest, ds, es)>

# Each request preserves the defs named in ks. No request ends the session.
def Requests.keep(qs: List<&2, Bytes()>, +ks: Names(), +ds: Book()) -> Data:
  match qs:
    case Nil{}:
      Unit
    case Con{+q, rest}:
      +c = Sc.Cmd.read(q)
      Sigma<&2, &2, {Cmd.is_halt(c) == False{} : Bool}, _ => Sigma<&2, &2, Book.keeps(ks, ds, Cmd.book(c, ds)), _ => Requests.keep(rest, ks, Cmd.book(c, ds))>>

def Work() -> Bytes():
  [Letter(87)]

# the requests before, then C, then the requests edits, then C again, and W
def Requests.again(before: List<&2, Bytes()>, edits: List<&2, Bytes()>) -> List<&2, Bytes()>:
  List.append(&2, Bytes(), before, Con{Compile(), List.append(&2, Bytes(), edits, [Compile(), Work()])})

def Used.if(~limits: Cfg.Limits, fits: Bool, n: Nat, ds: Book()) -> Bd.Known:
  match fits:
    case True{}:
      Bd.Known.of(~limits, n, ds)
    case False{}:
      Bd.Known.of(~limits, 0n, ds)

def Tells(~limits: Cfg.Limits, ~O: Data, ~of: List<&2, Nt.Fun> -> O,
  ~has: Bd.Own -> Nt.Home -> Bd.Known -> Book() -> Bool,
  +r: Bytes(), o: Bd.Own, +kn: Bd.Known, +ds: Book(), +s: Nt.Side, +k: Bytes()) -> Data:
  Either<&2, &2,
    Sigma<&2, &2, Bk.Def, d => Sigma<&2, &2, {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == Some{d} : Maybe<&2, Bk.Def>}, _ =>
      Sigma<&2, &2, Maybe<&2, List<&2, Dr.Choice>>, lg =>
        Sigma<&2, &2, Logs.Log.Perm(Wk.Out.log(O, Wk.Known.out(~limits, ~O, ~of, kn, s, d)), lg), _ =>
          Sigma<&2, &2, {Logs.Known.replay(~limits, ~O, ~of, Bd.Known.of(~limits, 0n, ds), s, lg, d) ==
              Some{Wk.Out.obj(O, Wk.Known.out(~limits, ~O, ~of, kn, s, d))} : Maybe<&2, O>}, _ =>
            {r == Sc.Reply.put(~Sc.Made, ~Sc.Made.put, Sc.Reply.log{lg}) : Bytes()}>>>>>,
    Sigma<&2, &2, {r == Sc.Reply.put(~Sc.Made, ~Sc.Made.put, Sc.Reply.unknown{}) : Bytes()}, _ =>
      {has(o, Nt.Home.def{s, k}, kn, ds) == False{} : Bool}>>

# The last reply gives the actual fresh log and replays the exact object.
def Server.tells(~limits: Cfg.Limits, ~O: Data, ~of: List<&2, Nt.Fun> -> O,
  ~fast: Bd.Own -> Nat -> Book() -> Bool, ~has: Bd.Own -> Nt.Home -> Bd.Known -> Book() -> Bool,
  ~live: Nat -> Bd.Own -> Nat -> Bytes() -> Sc.Live) -> Type:
  @+o: Bd.Own -> @+n: Nat -> @+t: Nat -> @+before: List<&2, Bytes()> ->
  {Requests.have_halt(before) == False{} : Bool} ->
  @+quiet: List<&2, Bytes()> -> {Requests.are_quiet(quiet) == True{} : Bool} -> @+value: Bool -> @+k: Bytes() ->
  Tells(~limits, ~O, ~of, ~has, Replies.last(Server.serves(~live, t, o, n, Requests.log(before, quiet, value, k))),
    o, Used.if(~limits, fast(o, n, Requests.book(before, Nil{})), n, Requests.book(before, Nil{})),
    Requests.book(before, Nil{}), Side.of(value), k)

def Work.is_new(~has: Bd.Own -> Nt.Home -> Bd.Known -> Book() -> Bool,
  ms: List<&2, Sc.Made>, +ks: Names(), +o: Bd.Own, +kn: Bd.Known, +ds: Book()) -> Bool:
  match ms:
    case Nil{}:
      True{}
    case Con{Sc.Made{+s, +k, _, _, _}, rest}:
      Bool.not(Names.have(ks, k) && has(o, Nt.Home.def{s, k}, kn, ds)) &&
        Work.is_new(~has, rest, ks, o, kn, ds)

# Sides already present in the untouched closed group are absent from W.
def Server.reuses(~limits: Cfg.Limits, ~has: Bd.Own -> Nt.Home -> Bd.Known -> Book() -> Bool,
  ~live: Nat -> Bd.Own -> Nat -> Bytes() -> Sc.Live) -> Type:
  @+o: Bd.Own -> @+n: Nat -> @+t: Nat -> @+before: List<&2, Bytes()> ->
  {Requests.have_halt(before) == False{} : Bool} ->
  @+ks: Names() -> {Book.is_apart(Requests.book(before, Nil{}), ks) == True{} : Bool} ->
  @+edits: List<&2, Bytes()> -> Requests.keep(edits, ks, Requests.book(before, Nil{})) ->
  Sigma<List<&2, Sc.Made>, ms =>
    Sigma<{Replies.last(Server.serves(~live, t, o, n, Requests.again(before, edits))) ==
      Sc.Reply.put(~Sc.Made, ~Sc.Made.put, Sc.Reply.made{ms}) : Bytes()}, _ =>
        {Work.is_new(~has, ms, ks, o, Bd.Known.of(~limits, n, Requests.book(before, Nil{})), Requests.book(before, Nil{})) == True{} : Bool}>>
