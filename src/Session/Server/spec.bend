# compile server: its laws
# ========================
#
# What a client has that only sees the bytes of the replies: the module of the last compile,
# byte for byte the one of a fresh compile, and the log of that compile. This is so for any
# requests, whatever their order, and for the session that the program src/server.bend runs.

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Compiler/Names/impl.bend as Nm
import ../../Compiler/Native/impl.bend as Nt
import ../../Compiler/Drive/impl.bend as Dr
import ../../Targets/Wasm/Object/impl.bend as Ob
import ../../Targets/Wasm/Link/impl.bend as Lk
import ../../Compiler/Build/impl.bend as Bd
import ../../Incremental/impl.bend as Inc
import ../../Incremental/Engine/spec.bend as Is
import ./impl.bend as Sv
import ./core.bend as Sc
import ../../Targets/Wasm/Build/impl.bend as Bui
import ../../Targets/shared/walk.bend as Wk
import ../../Targets/Wasm/Build/spec.bend as BuiSpec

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

# ds after an upsert of the book b; None{}: the bytes of the request were no book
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
      Requests.book(rest, Cmd.book(Sv.Cmd.read(q), ds))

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
      Bool.or(Cmd.is_compile(Sv.Cmd.read(q)), Requests.have_compile(rest))

# the letter of a command or of a reply
def Letter(c: U32) -> Word(8n):
  Sd.Byte.from_u32(c)

# C: compile; N: give the next part of the module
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

# those of a new server. t: how many requests it takes at all
def Server.replies(t: Nat, o: Bd.Own, n: Nat, qs: List<&2, Bytes()>) -> List<&2, Bytes()>:
  match qs:
    case Nil{}:
      Nil{}
    case Con{q, rest}:
      Live.replies(rest, Sv.Live.run(t, Sv.Server.open(o, n), q))

# the same when it takes all of them, and t more
def Server.serves(t: Nat, o: Bd.Own, n: Nat, +qs: List<&2, Bytes()>) -> List<&2, Bytes()>:
  Server.replies(Nat.add(List.length(&2, Bytes(), qs), t), o, n, qs)

# The client
# ----------
#
# The bytes of a module come in parts: replies with the letter T, and the last one with M.
# After the letter there are pieces: the letter of the kind of the piece, its index and its
# size in 4 bytes each, the lowest first, and its bytes. The client keeps the pieces as the
# host of the incremental law does (Is.Host.join): a new one takes the place of the old one
# with its kind and index.

def Number.of(a: Word(8n), b: Word(8n), c: Word(8n), d: Word(8n)) -> U32:
  U32.add(Sd.Byte.to_u32(a), U32.add(U32.shln(Sd.Byte.to_u32(b), 8n), U32.add(U32.shln(Sd.Byte.to_u32(c), 16n), U32.shln(Sd.Byte.to_u32(d), 24n))))

# the pieces in the bytes p; n: at most how many there are
def Pieces.read(n: Nat, p: Bytes()) -> List<&2, Lk.Piece>:
  match n p:
    case 1n+m Con{k, Con{a, Con{b, Con{c, Con{d, Con{e, Con{f, Con{g, Con{h, +rest}}}}}}}}}:
      +size = U32.to_nat(Number.of(e, f, g, h))
      Con{Lk.Piece{Sd.Byte.to_u32(k), Number.of(a, b, c, d), List.take(&2, Word(8n), rest, size)}, Pieces.read(m, List.drop(&2, Word(8n), rest, size))}
    case _ _:
      Nil{}

def Reply.pieces.if(part: Bool, +p: Bytes()) -> List<&2, Lk.Piece>:
  match part:
    case True{}:
      Pieces.read(List.length(&2, Word(8n), p), p)
    case False{}:
      Nil{}

# the pieces of a reply
def Reply.pieces(r: Bytes()) -> List<&2, Lk.Piece>:
  match r:
    case Con{+l, p}:
      Reply.pieces.if(U32.is_eq(Sd.Byte.to_u32(l), 84) || U32.is_eq(Sd.Byte.to_u32(l), 77), p)
    case Nil{}:
      Nil{}

# what the client has after the replies rs, the newest piece first; ps: before them
def Client.pieces(rs: List<&2, Bytes()>, ps: List<&2, Lk.Piece>) -> List<&2, Lk.Piece>:
  match rs:
    case Nil{}:
      ps
    case Con{r, rest}:
      Client.pieces(rest, Is.Host.pieces(Reply.pieces(r), ps))

def Client.module(rs: List<&2, Bytes()>) -> Bytes():
  Is.Host.join(Client.pieces(rs, Nil{}))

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

# LAW, a client has the fresh module: a client that has sent any requests, then C, and then
# any others but C, has the module of a fresh compile once a reply is a last part. The
# module is that of the book as it was at C, with the same fuel n; edits after C do not
# show in it
law a_client_has_the_fresh_module:
  for +o: Bd.Own
  for +n: Nat
  for +t: Nat
  for +before: List<&2, Bytes()>
  for +after: List<&2, Bytes()>
  for once: {Requests.have_compile(after) == False{} : Bool}
  for done: {Replies.are_done(Server.replies(t, o, n, List.append(&2, Bytes(), before, Con{Compile(), after}))) == True{} : Bool}
  for small: {Replies.are_small(Server.replies(t, o, n, List.append(&2, Bytes(), before, Con{Compile(), after}))) == True{} : Bool}
  {Client.module(Server.replies(t, o, n, List.append(&2, Bytes(), before, Con{Compile(), after}))) == Bui.Book.build(Bui.Own.runtime(o), n, Requests.book(before, Nil{})) : Bytes()}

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
      Bool.or(Cmd.is_halt(Sv.Cmd.read(q)), Requests.have_halt(rest))

# the requests before, then C, and then N m times
def Requests.whole(before: List<&2, Bytes()>, m: Nat) -> List<&2, Bytes()>:
  List.append(&2, Bytes(), before, Con{Compile(), List.replicate(Bytes(), m, Next())})

# LAW, a module has a last part: a client that has sent any requests but a halt, and then C,
# gets a last part when it asks for the next one often enough (m times)
law a_module_has_a_last_part:
  for +o: Bd.Own
  for +n: Nat
  for +t: Nat
  for +before: List<&2, Bytes()>
  for on: {Requests.have_halt(before) == False{} : Bool}
  exs m: Nat
  {Replies.are_done(Server.serves(t, o, n, Requests.whole(before, m))) == True{} : Bool}

# Logs
# ----

# what a compile of the book ds with the fuel n knows: when its program would be too large, it
# is made without the optimizer, as with the fuel 0
def Used.if(fits: Bool, n: Nat, ds: Book()) -> Bd.Known:
  match fits:
    case True{}:
      Bui.Known.fresh(n, ds)
    case False{}:
      Bui.Known.fresh(0n, ds)

def Used(rt: Ob.Obj, +n: Nat, +ds: Book()) -> Bd.Known:
  Used.if(Maybe.is_some(&2, Bytes(), Bui.Book.module(rt, Bd.Defs.of(ds), Bui.Known.fresh(n, ds))), n, ds)

def Walk.has(w: Wk.Walk<Bd.Book, Ob.Obj>, h: Nt.Home) -> Bool:
  match w:
    case Wk.Walk{_, hs, _, _, _}:
      Wk.Homes.has(Wk.Seen<Ob.Obj>, h, hs)

# whether the program of the book ds has functions of the home h: whether a walk from its
# start, through all that is named, meets h
def Program.has(h: Nt.Home, rt: Ob.Obj, +kn: Bd.Known, +ds: Book()) -> Bool:
  Walk.has(Wk.Program.walk(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, Bd.Defs.of(ds), Ob.Obj.homes(Lk.Runtime.with(rt, Bd.Start.funs(kn)), Nil{}), Bd.Book{Bd.Defs.of(ds), kn}), h)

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

# G: tell the log of one side of the def k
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
      Cmd.is_quiet(Sv.Cmd.read(q)) && Requests.are_quiet(rest)

def Replies.last(rs: List<&2, Bytes()>) -> Bytes():
  Maybe.default(&2, Bytes(), List.last(&2, Bytes(), rs), Nil{})

# the reply r is a permutation of the log of the compile that makes, out of what kn says, the
# side s of the def k of the book ds, and replays with no fuel to the object of that compile;
# or it says that nothing is known, and the program has no such side
def Tells(+r: Bytes(), rt: Ob.Obj, +kn: Bd.Known, +ds: Book(), +s: Nt.Side, +k: List<&2, Word(8n)>) -> Data:
  Either<&2, &2,
    Sigma<&2, &2, Bk.Def, d => Sigma<&2, &2, {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == Some{d} : Maybe<&2, Bk.Def>}, _ =>
      Sigma<&2, &2, Maybe<&2, List<&2, Dr.Choice>>, lg => Sigma<&2, &2, BuiSpec.Log.Perm(Wk.Out.log(Ob.Obj, Bui.Known.out(kn, s, d)), lg), _ =>
        Sigma<&2, &2, {BuiSpec.Known.replay(Bui.Known.fresh(0n, ds), s, lg, d) == Some{Wk.Out.obj(Ob.Obj, Bui.Known.out(kn, s, d))} : Maybe<&2, Ob.Obj>}, _ =>
          {r == Sv.Reply.put(Sc.Reply.log{lg}) : Bytes()}>>>>>,
    Sigma<&2, &2, {r == Sv.Reply.put(Sc.Reply.unknown{}) : Bytes()}, _ => {Program.has(Nt.Home.def{s, k}, rt, kn, ds) == False{} : Bool}>>

# the requests before, then C, then the requests quiet, and then G for one side of the def k
def Requests.log(before: List<&2, Bytes()>, quiet: List<&2, Bytes()>, value: Bool, k: List<&2, Word(8n)>) -> List<&2, Bytes()>:
  List.append(&2, Bytes(), before, Con{Compile(), List.append(&2, Bytes(), quiet, [Log(value, k)])})

# LAW, the server tells the log: after any requests but a halt, then C, and then requests for
# parts and logs, the reply to a request for the log of a side of the def k is a permutation of
# the log that a fresh compile of the book gives, and replays with no fuel on the def to the
# exact code that the compile made
law the_server_tells_the_log:
  for +o: Bd.Own
  for +n: Nat
  for +t: Nat
  for +before: List<&2, Bytes()>
  for on: {Requests.have_halt(before) == False{} : Bool}
  for +quiet: List<&2, Bytes()>
  for only: {Requests.are_quiet(quiet) == True{} : Bool}
  for +value: Bool
  for +k: List<&2, Word(8n)>
  Tells(Replies.last(Server.serves(t, o, n, Requests.log(before, quiet, value, k))),
    Bui.Own.runtime(o), Used(Bui.Own.runtime(o), n, Requests.book(before, Nil{})), Requests.book(before, Nil{}), Side.of(value), k)

# Work
# ----
#
# The server keeps the code that it made for each side of a def. A compile makes only the sides
# that the program needs and the server does not have. For the calls or the value of a def, with
# a fuel above 0, to make a side is to ask the optimizer. W: tell the sides that the last compile
# made. With each one the reply has three counts, which show where the work went. No law speaks
# of the counts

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

# whether our solver finds the book ds, as a compile of it says; the code of each def depends on it
def Book.found(+ds: Book()) -> Bool:
  Bd.Known.found(Bui.Known.fresh(0n, ds))

# the book es has the defs of the book ds with the names ks as they were: the same terms, or
# none for a name that had none; and our solver says of es what it says of ds
def Book.keeps(ks: Names(), +ds: Book(), +es: Book()) -> Data:
  match ks:
    case Nil{}:
      {Book.found(es) == Book.found(ds) : Bool}
    case Con{+k, rest}:
      Sigma<&2, &2, {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(es)) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) : Maybe<&2, Bk.Def>}, _ => Book.keeps(rest, ds, es)>

# each of the requests qs keeps the defs with the names ks, and none ends the session. ds: the
# book before them
def Requests.keep(qs: List<&2, Bytes()>, +ks: Names(), +ds: Book()) -> Data:
  match qs:
    case Nil{}:
      Unit
    case Con{+q, rest}:
      +c = Sv.Cmd.read(q)
      Sigma<&2, &2, {Cmd.is_halt(c) == False{} : Bool}, _ => Sigma<&2, &2, Book.keeps(ks, ds, Cmd.book(c, ds)), _ => Requests.keep(rest, ks, Cmd.book(c, ds))>>

def Work() -> Bytes():
  [Letter(87)]

# the requests before, then C, then the requests edits, then C again, and W
def Requests.again(before: List<&2, Bytes()>, edits: List<&2, Bytes()>) -> List<&2, Bytes()>:
  List.append(&2, Bytes(), before, Con{Compile(), List.append(&2, Bytes(), edits, [Compile(), Work()])})

# whether the program of the book ds, made out of what kn says, has none of those of the sides
# ms whose defs are in ks
def Work.is_new(ms: List<&2, Sv.Made>, +ks: Names(), +rt: Ob.Obj, +kn: Bd.Known, +ds: Book()) -> Bool:
  match ms:
    case Nil{}:
      True{}
    case Con{Sv.Made{+s, +k, _, _, _}, rest}:
      Bool.not(Names.have(ks, k) && Program.has(Nt.Home.def{s, k}, rt, kn, ds)) && Work.is_new(rest, ks, rt, kn, ds)

# LAW, an untouched group is not optimized again: ks are the names of a group of defs that use
# no other defs. After any requests and C, requests that keep these defs as they are (and what our
# solver says of the book, on which the code of every def depends), and C
# again, the server says which sides this last compile made. None of them is a side of the
# group that the program had at the first C. So it asked the optimizer for no side of the group
law an_untouched_group_is_not_optimized_again:
  for +o: Bd.Own
  for +n: Nat
  for +t: Nat
  for +before: List<&2, Bytes()>
  for on: {Requests.have_halt(before) == False{} : Bool}
  for +ks: Names()
  for apart: {Book.is_apart(Requests.book(before, Nil{}), ks) == True{} : Bool}
  for +edits: List<&2, Bytes()>
  for keep: Requests.keep(edits, ks, Requests.book(before, Nil{}))
  exs ms: List<&2, Sv.Made>
  exs told: {Replies.last(Server.serves(t, o, n, Requests.again(before, edits))) == Sv.Reply.put(Sc.Reply.made{ms}) : Bytes()}
  {Work.is_new(ms, ks, Bui.Own.runtime(o), Bui.Known.fresh(n, Requests.book(before, Nil{})), Requests.book(before, Nil{})) == True{} : Bool}
