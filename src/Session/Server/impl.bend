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
import ../../Incremental/Engine/impl.bend as En
import ./share.bend as Sh
import ../../Targets/Wasm/Build/impl.bend as Bui
import ../../Targets/shared/walk.bend as Wk

# Compile server
# ==============
#
# A compiler that many clients use at the same time: they all change and compile
# one book. Each turn takes one command and ends as those of a session do (Halt or
# Do of src/Session): with a reply, and, unless it is the last one, the server
# that takes the next command.

# Patches
# -------
#
# The list of all bytes of a large module is so much memory that the collector would
# move the whole engine at each compile. So the server sends a few patches at a time,
# and writes their bytes when it is their turn.

# about how many bytes go out at once
def Reply.room() -> Nat:
  U32.to_nat(8192)

# the patches of a reply, the last one first, and those after them
type Cut is Data:
  Cut{xs: List<&2, Lk.Patch>, ps: List<&2, Lk.Patch>}

def Patches.cut(ps: List<&2, Lk.Patch>, room: Nat, r: List<&2, Lk.Patch>) -> Cut:
  match ps room:
    case Con{+p, rest} 1n+m:
      Patches.cut(rest, Nat.sub(1n+m, Lk.Patch.room(p)), Con{p, r})
    case ps0 _:
      Cut{r, ps0}

def Patches.put(xs: List<&2, Lk.Patch>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match xs:
    case Nil{}:
      r
    case Con{x, rest}:
      Patches.put(rest, Lk.Patch.put(x, r))

# Commands
# --------

type Cmd is Data:
  # take the book whose bytes are p in place of the one at hand
  Cmd.load{p: List<&2, Word(8n)>}
  # take the defs of the book whose bytes are p in place of those with their names
  Cmd.upsert{p: List<&2, Word(8n)>}
  # remove the def k
  Cmd.remove{k: List<&2, Word(8n)>}
  Cmd.compile{}
  # the next part of the module
  Cmd.next{}
  # what the optimizer decided for the side s of the def k
  Cmd.log{s: Nt.Side, k: List<&2, Word(8n)>}
  # which sides the last compile made
  Cmd.work{}
  Cmd.halt{}
  # bytes that are no command
  Cmd.bad{}

# a side of the def k that a compile made: how many functions it has, the bytes of their code,
# and how many calls the optimizer decided on
type Made is Data:
  Made{s: Nt.Side, k: List<&2, Word(8n)>, n: Nat, size: Nat, cs: Nat}

type Reply is Data:
  # the book is changed; rev: how many times so far
  Reply.ack{rev: U32}
  # the last part of a module, and one that has others after it
  Reply.module{p: List<&2, Word(8n)>}
  Reply.part{p: List<&2, Word(8n)>}
  # the calls that it put code in place of or left, in their order; None{}: it left
  # the plain code
  Reply.log{cs: Maybe<&2, List<&2, Dr.Choice>>}
  # the sides that the last compile made, the first one first
  Reply.made{ms: List<&2, Made>}
  # the program at hand has no such functions, or was not compiled
  Reply.unknown{}
  # there is no book in the bytes of the command
  Reply.no_book{}
  Reply.no_command{}

# ps: the patches that the host does not have yet
type Server is Data:
  Server{st: En.Engine, rev: U32, ps: List<&2, Lk.Patch>}

type Turn is Data:
  Turn.halt{r: Reply}
  Turn.do{r: Reply, next: Server}

# a server without a book. o: the runtime that it puts into modules; n: how many defs the
# optimizer may put in place of calls, in each object
def Server.open(o: Bd.Own, n: Nat) -> Server:
  Server{En.Engine.open(Bui.Own.runtime(o), n), 0, Nil{}}

# Turns
# -----

def Server.changed(st: En.Engine, +rev: U32, ps: List<&2, Lk.Patch>) -> Turn:
  Turn.do{Reply.ack{U32.inc(rev)}, Server{st, U32.inc(rev), ps}}

def Server.load(ds: Maybe<List<&2, Bk.Def>>, st: En.Engine, rev: U32, ps: List<&2, Lk.Patch>) -> Turn:
  match ds:
    case Some{ds0}:
      Server.changed(En.Engine.load(ds0, st), rev, ps)
    case None{}:
      Turn.do{Reply.no_book{}, Server{st, rev, ps}}

def Defs.upserts(ds: List<&2, Bk.Def>) -> List<&2, Inc.DefDelta>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, rest}:
      Con{Inc.DefDelta.upsert{d}, Defs.upserts(rest)}

def Server.upsert(ds: Maybe<List<&2, Bk.Def>>, st: En.Engine, rev: U32, ps: List<&2, Lk.Patch>) -> Turn:
  match ds:
    case Some{ds0}:
      Server.changed(En.Engine.edit(Defs.upserts(ds0), st), rev, ps)
    case None{}:
      Turn.do{Reply.no_book{}, Server{st, rev, ps}}

def Server.cut(c: Cut, st: En.Engine, rev: U32) -> Turn:
  match c:
    case Cut{xs, Nil{}}:
      Turn.do{Reply.module{Patches.put(xs, Nil{})}, Server{st, rev, Nil{}}}
    case Cut{xs, Con{p, ps}}:
      Turn.do{Reply.part{Patches.put(xs, Nil{})}, Server{st, rev, Con{p, ps}}}

def Server.compiled(c: En.Compiled, ps: List<&2, Lk.Patch>, rev: U32) -> Turn:
  match c:
    case En.Compiled{qs, st, _}:
      Server.cut(Patches.cut(List.append(&2, Lk.Patch, ps, qs), Reply.room(), Nil{}), st, rev)

def Reply.of(lg: Maybe<&2, Maybe<&2, List<&2, Dr.Choice>>>) -> Reply:
  match lg:
    case Some{cs}:
      Reply.log{cs}
    case None{}:
      Reply.unknown{}

def Made.of(s: Nt.Side, k: List<&2, Word(8n)>, o: Maybe<&2, Wk.Out<Ob.Obj>>) -> Made:
  match o:
    case Some{Wk.Out{Ob.Obj{n, size, _, _}, lg, _}}:
      Made{s, k, n, size, List.length(&2, Dr.Choice, Maybe.default(&2, List<&2, Dr.Choice>, lg, Nil{}))}
    case None{}:
      Made{s, k, 0n, 0n, 0n}

def Homes.made(hs: List<&2, Nt.Home>, +es: Nm.Trie<En.Entry>, r: List<&2, Made>) -> List<&2, Made>:
  match hs:
    case Nil{}:
      r
    case Con{Nt.Home.def{+s, +k}, rest}:
      Homes.made(rest, es, Con{Made.of(s, k, En.Entry.out(Nm.Trie.get(En.Entry, k, es), s)), r})
    case Con{Nt.Home.rt{}, rest}:
      Homes.made(rest, es, r)

# those that the last compile of the engine st made
def Engine.made(+st: En.Engine) -> List<&2, Made>:
  Homes.made(En.Notes.was(En.Engine.notes(st)), En.Engine.entries(st), Nil{})

def Server.step(sv: Server, c: Cmd) -> Turn:
  match sv c:
    case Server{st, rev, ps} Cmd.load{p}:
      Server.load(Sh.Read.share(Bk.Book.read(p)), st, rev, ps)
    case Server{st, rev, ps} Cmd.upsert{p}:
      Server.upsert(Sh.Read.share(Bk.Book.read(p)), st, rev, ps)
    case Server{st, rev, ps} Cmd.remove{k}:
      Server.changed(En.Engine.edit([Inc.DefDelta.remove{k}], st), rev, ps)
    case Server{st, rev, ps} Cmd.compile{}:
      Server.compiled(En.Engine.compile(st), ps, rev)
    case Server{st, rev, ps} Cmd.next{}:
      Server.cut(Patches.cut(ps, Reply.room(), Nil{}), st, rev)
    case Server{+st, rev, ps} Cmd.log{s, k}:
      Turn.do{Reply.of(En.Engine.log(st, s, k)), Server{st, rev, ps}}
    case Server{+st, rev, ps} Cmd.work{}:
      Turn.do{Reply.made{Engine.made(st)}, Server{st, rev, ps}}
    case Server{_, rev, _} Cmd.halt{}:
      Turn.halt{Reply.ack{rev}}
    case sv0 Cmd.bad{}:
      Turn.do{Reply.no_command{}, sv0}

# Bytes
# -----
#
# A command is a letter and what it needs: L and U a book, R a name, G a name after
# c (its calls) or v (its value), C, N (the next part), W (what was made) and H nothing. A
# reply is a letter, too: A and the revision, T and a part of the module, M and its last
# part (M alone when no part is left), G and the choices, P (plain code), N (nothing known
# of it), W
# and the sides, B (no book), or E (no command). A number has 4 bytes, the lowest one
# first. A name comes after its length.

def Side.read(is_value: Bool) -> Nt.Side:
  match is_value:
    case True{}:
      Nt.Side.value{}
    case False{}:
      Nt.Side.call{}

def Cmd.log.read(p: List<&2, Word(8n)>) -> Cmd:
  match p:
    case Con{b, k}:
      Cmd.log{Side.read(U32.is_eq(Sd.Byte.to_u32(b), 118)), k}
    case Nil{}:
      Cmd.bad{}

def Cmd.if(is_it: Bool, c: Unit -> Cmd, other: Unit -> Cmd) -> Cmd:
  match is_it:
    case True{}:
      c(Unit{})
    case False{}:
      other(Unit{})

def Cmd.of(+b: U32, +p: List<&2, Word(8n)>) -> Cmd:
  Cmd.if(U32.is_eq(b, 76), u => Cmd.load{p}, u =>
    Cmd.if(U32.is_eq(b, 85), u => Cmd.upsert{p}, u =>
      Cmd.if(U32.is_eq(b, 82), u => Cmd.remove{p}, u =>
        Cmd.if(U32.is_eq(b, 67), u => Cmd.compile{}, u =>
          Cmd.if(U32.is_eq(b, 71), u => Cmd.log.read(p), u =>
            Cmd.if(U32.is_eq(b, 78), u => Cmd.next{}, u =>
              Cmd.if(U32.is_eq(b, 72), u => Cmd.halt{}, u =>
                Cmd.if(U32.is_eq(b, 87), u => Cmd.work{}, u => Cmd.bad{}))))))))

def Cmd.read(p: List<&2, Word(8n)>) -> Cmd:
  match p:
    case Con{b, rest}:
      Cmd.of(Sd.Byte.to_u32(b), rest)
    case Nil{}:
      Cmd.bad{}

def Put(b: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Con{Sd.Byte.from_u32(b), r}

def Put.number(+x: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Put(x, Put(U32.shrn(x, 8n), Put(U32.shrn(x, 16n), Put(U32.shrn(x, 24n), r))))

def Bool.byte(b: Bool) -> U32:
  match b:
    case True{}:
      1
    case False{}:
      0

# for each call: whether code took its place, and the name of its def
def Choices.put(cs: List<&2, Dr.Choice>) -> List<&2, Word(8n)>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{Dr.Choice{+k, u}, rest}:
      Put(Bool.byte(u), Put.number(U32.from_nat(List.length(&2, Word(8n), k)), List.append(&2, Word(8n), k, Choices.put(rest))))

def Side.byte(s: Nt.Side) -> U32:
  match s:
    case Nt.Side.call{}:
      99
    case Nt.Side.value{}:
      118
    case Nt.Side.tree{}:
      116

# for each side: c, v or t (its plain code), how many functions, their bytes, how many calls the
# optimizer decided on, and the name of its def
def Mades.put(ms: List<&2, Made>) -> List<&2, Word(8n)>:
  match ms:
    case Nil{}:
      Nil{}
    case Con{Made{s, +k, n, size, cs}, rest}:
      Put(Side.byte(s), Put.number(U32.from_nat(n), Put.number(U32.from_nat(size), Put.number(U32.from_nat(cs),
        Put.number(U32.from_nat(List.length(&2, Word(8n), k)), List.append(&2, Word(8n), k, Mades.put(rest)))))))

def Reply.put(r: Reply) -> List<&2, Word(8n)>:
  match r:
    case Reply.ack{rev}:
      Put(65, Put.number(rev, Nil{}))
    case Reply.module{p}:
      Put(77, p)
    case Reply.part{p}:
      Put(84, p)
    case Reply.log{Some{cs}}:
      Put(71, Choices.put(cs))
    case Reply.log{None{}}:
      Put(80, Nil{})
    case Reply.made{ms}:
      Put(87, Mades.put(ms))
    case Reply.unknown{}:
      Put(78, Nil{})
    case Reply.no_book{}:
      Put(66, Nil{})
    case Reply.no_command{}:
      Put(69, Nil{})

# The session
# -----------
#
# The server as a session (README 1.3): the requests and responses of its host are the
# commands, and what it asks is the reply to each. L: the type of the session, which the
# program has in its own file (src/server.bend); ask: a request of the host, and what comes
# after its response; end: after the last reply

def Turn.session(~L: Type, ~ask: List<&2, Word(8n)> -> (List<&2, Word(8n)> -> L) -> L, ~end: L, t: Turn, go: Server -> List<&2, Word(8n)> -> L) -> L:
  match t:
    case Turn.halt{r}:
      ask(Reply.put(r), q => end)
    case Turn.do{r, sv}:
      ask(Reply.put(r), go(sv))

# the session of the server sv that starts with the command q. n: how many commands it takes
def Server.session(~L: Type, ~ask: List<&2, Word(8n)> -> (List<&2, Word(8n)> -> L) -> L, ~end: L, n: Nat, sv: Server, q: List<&2, Word(8n)>) -> L:
  match n:
    case 0n:
      end
    case 1n+m:
      Turn.session(~L, ~ask, ~end, Server.step(sv, Cmd.read(q)), next => r => Server.session(~L, ~ask, ~end, m, next, r))

# the one that the laws are about (spec.bend)
type Live is Type:
  Do{r: List<&2, Word(8n)>, k: List<&2, Word(8n)> -> Live}
  End{}

def Live.run(n: Nat, sv: Server, q: List<&2, Word(8n)>) -> Live:
  Server.session(~Live, ~(r => k => Do{r, k}), ~End{}, n, sv, q)
