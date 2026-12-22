import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Compiler/Native/impl.bend as Nt
import ../../Compiler/Drive/impl.bend as Dr
import ../../Compiler/Build/impl.bend as Bd
import ../../Incremental/impl.bend as Inc
import ../../Incremental/Session/impl.bend as En

# Compile server
# ==============
#
# A compiler that many clients use at the same time: they all change and compile
# one book. Each turn takes one command and ends as those of a session do (Halt or
# Do of src/Session): with a reply, and, unless it is the last one, the server
# that takes the next command.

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
  # what the optimizer decided for the side s of the def k
  Cmd.log{s: Nt.Side, k: List<&2, Word(8n)>}
  Cmd.halt{}
  # bytes that are no command
  Cmd.bad{}

type Reply is Data:
  # the book is changed; rev: how many times so far
  Reply.ack{rev: U32}
  Reply.module{p: List<&2, Word(8n)>}
  # the calls that it put code in place of or left, in their order; None{}: it left
  # the plain code
  Reply.log{cs: Maybe<&2, List<&2, Dr.Choice>>}
  # the program at hand has no such functions, or was not compiled
  Reply.unknown{}
  # there is no book in the bytes of the command
  Reply.no_book{}
  Reply.no_command{}

type Server is Data:
  Server{st: En.Engine, rev: U32}

type Turn is Data:
  Turn.halt{r: Reply}
  Turn.do{r: Reply, next: Server}

# a server without a book. n: how many defs the optimizer may put in place of
# calls, in each object
def Server.open(n: Nat) -> Server:
  Server{En.Engine.open(Bd.Runtime.obj(), n), 0}

# Turns
# -----

def Server.changed(st: En.Engine, +rev: U32) -> Turn:
  Turn.do{Reply.ack{U32.inc(rev)}, Server{st, U32.inc(rev)}}

def Server.load(ds: Maybe<List<&2, Bk.Def>>, st: En.Engine, rev: U32) -> Turn:
  match ds:
    case Some{ds0}:
      Server.changed(En.Engine.load(ds0, st), rev)
    case None{}:
      Turn.do{Reply.no_book{}, Server{st, rev}}

def Defs.upserts(ds: List<&2, Bk.Def>) -> List<&2, Inc.DefDelta>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, rest}:
      Con{Inc.DefDelta.upsert{d}, Defs.upserts(rest)}

def Server.upsert(ds: Maybe<List<&2, Bk.Def>>, st: En.Engine, rev: U32) -> Turn:
  match ds:
    case Some{ds0}:
      Server.changed(En.Engine.edit(Defs.upserts(ds0), st), rev)
    case None{}:
      Turn.do{Reply.no_book{}, Server{st, rev}}

def Server.compiled(c: En.Compiled, rev: U32) -> Turn:
  match c:
    case En.Compiled{p, st}:
      Turn.do{Reply.module{p}, Server{st, rev}}

def Reply.of(lg: Maybe<&2, Maybe<&2, List<&2, Dr.Choice>>>) -> Reply:
  match lg:
    case Some{cs}:
      Reply.log{cs}
    case None{}:
      Reply.unknown{}

def Server.step(sv: Server, c: Cmd) -> Turn:
  match sv c:
    case Server{st, rev} Cmd.load{p}:
      Server.load(Bk.Book.read(p), st, rev)
    case Server{st, rev} Cmd.upsert{p}:
      Server.upsert(Bk.Book.read(p), st, rev)
    case Server{st, rev} Cmd.remove{k}:
      Server.changed(En.Engine.edit([Inc.DefDelta.remove{k}], st), rev)
    case Server{st, rev} Cmd.compile{}:
      Server.compiled(En.Engine.compile(st), rev)
    case Server{+st, rev} Cmd.log{s, k}:
      Turn.do{Reply.of(En.Engine.log(st, s, k)), Server{st, rev}}
    case Server{_, rev} Cmd.halt{}:
      Turn.halt{Reply.ack{rev}}
    case sv0 Cmd.bad{}:
      Turn.do{Reply.no_command{}, sv0}

# Bytes
# -----
#
# A command is a letter and what it needs: L and U a book, R a name, G a name after
# c (its calls) or v (its value), C and H nothing. A reply is a letter, too: A and
# the revision, M and the module, G and the choices, P (plain code), N (nothing
# known of it), B (no book), or E (no command). A number has 4 bytes, the lowest
# one first.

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
            Cmd.if(U32.is_eq(b, 72), u => Cmd.halt{}, u => Cmd.bad{}))))))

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

def Reply.put(r: Reply) -> List<&2, Word(8n)>:
  match r:
    case Reply.ack{rev}:
      Put(65, Put.number(rev, Nil{}))
    case Reply.module{p}:
      Put(77, p)
    case Reply.log{Some{cs}}:
      Put(71, Choices.put(cs))
    case Reply.log{None{}}:
      Put(80, Nil{})
    case Reply.unknown{}:
      Put(78, Nil{})
    case Reply.no_book{}:
      Put(66, Nil{})
    case Reply.no_command{}:
      Put(69, Nil{})
