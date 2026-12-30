# Generic compile server (target-agnostic)
# ========================================
#
# Target-agnostic compile server and binary wire protocol parameterized at compile time (~)
# over engine state E, object type O, patch type P, and Made entry type M.
# Never imports or names any concrete target (WASM, SPIR-V, etc.).

import Base
import ../../Shared/shared.bend as Sd
import ../../Shared/queue.bend as Q
import ../../Shared/ctrl.bend as Ct
import ../../Shared/wire.bend as Wi
import ../../Book/impl.bend as Bk
import ../../Compiler/Names/impl.bend as Nm
import ../../Compiler/Native/impl.bend as Nt
import ../../Compiler/Drive/impl.bend as Dr
import ../../Targets/shared/walk.bend as Wk
import ../../Incremental/impl.bend as Inc
import ../../Incremental/Engine/core.bend as Ec
import ./share.bend as Sh

# Patches
# -------

# about how many bytes go out at once
def Reply.room() -> Nat:
  U32.to_nat(8192)

# the patches of a reply, the last one first, and those after them
type Cut<-P: Data> is Data:
  Cut{xs: List<&2, P>, ps: Q.Queue<P>}

# The first batch can be sent in place. Later batches extend only the back.
def Patches.enqueue(~P: Data, ps: Q.Queue<P>, xs: List<&2, P>) -> Q.Queue<P>:
  match ps:
    case Q.Queue{Nil{}, Nil{}}:
      Q.Queue{xs, Nil{}}
    case Q.Queue{front, back}:
      Q.Queue{front, List.reverse.go(&2, P, xs, back)}

# Rotate the back only after draining the front. Keep the two lists as
# arguments so that a part allocates a queue just once.
def Patches.drain(~P: Data, ~room: P -> Nat, turns: Nat, front: List<&2, P>, back: List<&2, P>, rem: Nat, r: List<&2, P>) -> Cut<P>:
  match turns front back rem:
    case 1n+n Nil{} Con{p, ps} left:
      Patches.drain(~P, ~room, n, List.reverse(&2, P, Con{p, ps}), Nil{}, left, r)
    case n Con{+p, rest} tail 1n+m:
      Patches.drain(~P, ~room, n, rest, tail, Nat.sub(1n+m, room(p)), Con{p, r})
    case _ xs ys _:
      Cut{r, Q.Queue{xs, ys}}

def Patches.cut(~P: Data, ~room: P -> Nat, ps: Q.Queue<P>, rem: Nat, r: List<&2, P>) -> Cut<P>:
  match ps:
    case Q.Queue{front, back}:
      Patches.drain(~P, ~room, 1n, front, back, rem, r)

def Patches.put(~P: Data, ~put: P -> List<&2, Word(8n)> -> List<&2, Word(8n)>, xs: List<&2, P>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match xs:
    case Nil{}:
      r
    case Con{x, rest}:
      Patches.put(~P, ~put, rest, put(x, r))

# Commands & replies
# ------------------

type Cmd is Data:
  Cmd.load{p: List<&2, Word(8n)>}
  Cmd.upsert{p: List<&2, Word(8n)>}
  Cmd.remove{k: List<&2, Word(8n)>}
  Cmd.compile{}
  Cmd.next{}
  Cmd.log{s: Nt.Side, k: List<&2, Word(8n)>}
  Cmd.work{}
  Cmd.halt{}
  Cmd.bad{}

# a side of the def k that a compile made: how many functions it has, the bytes of their code,
# and how many calls the optimizer decided on
type Made is Data:
  Made{s: Nt.Side, k: List<&2, Word(8n)>, n: Nat, size: Nat, cs: Nat}

type Reply<-M: Data> is Data:
  Reply.ack{rev: U32}
  Reply.module{p: List<&2, Word(8n)>}
  Reply.part{p: List<&2, Word(8n)>}
  Reply.log{cs: Maybe<&2, List<&2, Dr.Choice>>}
  Reply.made{ms: List<&2, M>}
  Reply.unknown{}
  Reply.no_book{}
  Reply.no_command{}

# ps: the patches that the host does not have yet
type Server<-E: Data, -P: Data> is Data:
  Server{st: E, rev: U32, ps: Q.Queue<P>}

type Turn<-E: Data, -P: Data, -M: Data> is Data:
  Turn.halt{r: Reply<M>}
  Turn.do{r: Reply<M>, next: Server<E, P>}

def Server.open(-E: Data, -P: Data, st: E) -> Server<E, P>:
  Server{st, 0, Q.Queue{Nil{}, Nil{}}}

# Turns
# -----

def Server.changed(-E: Data, -P: Data, -M: Data, st: E, +rev: U32, ps: Q.Queue<P>) -> Turn<E, P, M>:
  Turn.do{Reply.ack{U32.inc(rev)}, Server{st, U32.inc(rev), ps}}

def Server.load(~E: Data, ~P: Data, ~M: Data, ~en_load: List<&2, Bk.Def> -> E -> E, ds: Maybe<List<&2, Bk.Def>>, st: E, rev: U32, ps: Q.Queue<P>) -> Turn<E, P, M>:
  match ds:
    case Some{ds0}:
      Server.changed(E, P, M, en_load(ds0, st), rev, ps)
    case None{}:
      Turn.do{Reply.no_book{}, Server{st, rev, ps}}

def Defs.upserts(ds: List<&2, Bk.Def>) -> List<&2, Inc.DefDelta>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, rest}:
      Con{Inc.DefDelta.upsert{d}, Defs.upserts(rest)}

def Server.upsert(~E: Data, ~P: Data, ~M: Data, ~en_edit: List<&2, Inc.DefDelta> -> E -> E, ds: Maybe<List<&2, Bk.Def>>, st: E, rev: U32, ps: Q.Queue<P>) -> Turn<E, P, M>:
  match ds:
    case Some{ds0}:
      Server.changed(E, P, M, en_edit(Defs.upserts(ds0), st), rev, ps)
    case None{}:
      Turn.do{Reply.no_book{}, Server{st, rev, ps}}

def Server.cut(~E: Data, ~P: Data, ~M: Data, ~put: P -> List<&2, Word(8n)> -> List<&2, Word(8n)>, c: Cut<P>, st: E, rev: U32) -> Turn<E, P, M>:
  match c:
    case Cut{xs, Q.Queue{Nil{}, Nil{}}}:
      Turn.do{Reply.module{Patches.put(~P, ~put, xs, Nil{})}, Server{st, rev, Q.Queue{Nil{}, Nil{}}}}
    case Cut{xs, rest}:
      Turn.do{Reply.part{Patches.put(~P, ~put, xs, Nil{})}, Server{st, rev, rest}}

def Server.compiled(~E: Data, ~P: Data, ~M: Data, ~room: P -> Nat, ~put: P -> List<&2, Word(8n)> -> List<&2, Word(8n)>, qs: List<&2, P>, st: E, ps: Q.Queue<P>, rev: U32) -> Turn<E, P, M>:
  Server.cut(~E, ~P, ~M, ~put, Patches.cut(~P, ~room, Patches.enqueue(~P, ps, qs), Reply.room(), Nil{}), st, rev)

def Reply.of(-M: Data, lg: Maybe<&2, Maybe<&2, List<&2, Dr.Choice>>>) -> Reply<M>:
  match lg:
    case Some{cs}:
      Reply.log{cs}
    case None{}:
      Reply.unknown{}

def Made.of(~O: Data, ~M: Data, ~mk: Nt.Side -> List<&2, Word(8n)> -> Nat -> Nat -> Nat -> M, ~obj_n: O -> Nat, ~obj_size: O -> Nat,
  s: Nt.Side, k: List<&2, Word(8n)>, o: Maybe<&2, Wk.Out<O>>) -> M:
  match o:
    case Some{Wk.Out{+ob, lg, _}}:
      mk(s, k, obj_n(ob), obj_size(ob), List.length(&2, Dr.Choice, Maybe.default(&2, List<&2, Dr.Choice>, lg, Nil{})))
    case None{}:
      mk(s, k, 0n, 0n, 0n)

def Homes.made(~O: Data, ~M: Data, ~mk: Nt.Side -> List<&2, Word(8n)> -> Nat -> Nat -> Nat -> M, ~obj_n: O -> Nat, ~obj_size: O -> Nat,
  hs: List<&2, Nt.Home>, +es: Nm.Trie<Ec.Entry<O>>, r: List<&2, M>) -> List<&2, M>:
  match hs:
    case Nil{}:
      r
    case Con{Nt.Home.def{+s, +k}, rest}:
      Homes.made(~O, ~M, ~mk, ~obj_n, ~obj_size, rest, es, Con{Made.of(~O, ~M, ~mk, ~obj_n, ~obj_size, s, k, Ec.Entry.out(O, Nm.Trie.get(Ec.Entry<O>, k, es), s)), r})
    case Con{Nt.Home.rt{}, rest}:
      Homes.made(~O, ~M, ~mk, ~obj_n, ~obj_size, rest, es, r)

def Server.step(~E: Data, ~P: Data, ~M: Data,
  ~en_load: List<&2, Bk.Def> -> E -> E,
  ~en_edit: List<&2, Inc.DefDelta> -> E -> E,
  ~en_compile: E -> Q.Queue<P> -> U32 -> Turn<E, P, M>,
  ~en_log: E -> Nt.Side -> List<&2, Word(8n)> -> Maybe<&2, Maybe<&2, List<&2, Dr.Choice>>>,
  ~en_made: E -> List<&2, M>,
  ~room: P -> Nat,
  ~put: P -> List<&2, Word(8n)> -> List<&2, Word(8n)>,
  sv: Server<E, P>, c: Cmd) -> Turn<E, P, M>:
  match sv c:
    case Server{st, rev, ps} Cmd.load{p}:
      Server.load(~E, ~P, ~M, ~en_load, Sh.Read.share(Bk.Book.read(p)), st, rev, ps)
    case Server{st, rev, ps} Cmd.upsert{p}:
      Server.upsert(~E, ~P, ~M, ~en_edit, Sh.Read.share(Bk.Book.read(p)), st, rev, ps)
    case Server{st, rev, ps} Cmd.remove{k}:
      Server.changed(E, P, M, en_edit([Inc.DefDelta.remove{k}], st), rev, ps)
    case Server{st, rev, ps} Cmd.compile{}:
      en_compile(st, ps, rev)
    case Server{st, rev, ps} Cmd.next{}:
      Server.cut(~E, ~P, ~M, ~put, Patches.cut(~P, ~room, ps, Reply.room(), Nil{}), st, rev)
    case Server{+st, rev, ps} Cmd.log{s, k}:
      Turn.do{Reply.of(M, en_log(st, s, k)), Server{st, rev, ps}}
    case Server{+st, rev, ps} Cmd.work{}:
      Turn.do{Reply.made{en_made(st)}, Server{st, rev, ps}}
    case Server{_, rev, _} Cmd.halt{}:
      Turn.halt{Reply.ack{rev}}
    case sv0 Cmd.bad{}:
      Turn.do{Reply.no_command{}, sv0}

# Bytes
# -----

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

def Cmd.of(+b: U32, +p: List<&2, Word(8n)>) -> Cmd:
  Ct.If(~Cmd, U32.is_eq(b, 76), u => Cmd.load{p}, u =>
    Ct.If(~Cmd, U32.is_eq(b, 85), u => Cmd.upsert{p}, u =>
      Ct.If(~Cmd, U32.is_eq(b, 82), u => Cmd.remove{p}, u =>
        Ct.If(~Cmd, U32.is_eq(b, 67), u => Cmd.compile{}, u =>
          Ct.If(~Cmd, U32.is_eq(b, 71), u => Cmd.log.read(p), u =>
            Ct.If(~Cmd, U32.is_eq(b, 78), u => Cmd.next{}, u =>
              Ct.If(~Cmd, U32.is_eq(b, 72), u => Cmd.halt{}, u =>
                Ct.If(~Cmd, U32.is_eq(b, 87), u => Cmd.work{}, u => Cmd.bad{}))))))))

def Cmd.read(p: List<&2, Word(8n)>) -> Cmd:
  match p:
    case Con{b, rest}:
      Cmd.of(Sd.Byte.to_u32(b), rest)
    case Nil{}:
      Cmd.bad{}

def Choices.put(cs: List<&2, Dr.Choice>) -> List<&2, Word(8n)>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{Dr.Choice{+k, u}, rest}:
      Wi.Put.bool(u, Wi.Put.lp(k, Choices.put(rest)))

def Side.byte(s: Nt.Side) -> U32:
  match s:
    case Nt.Side.call{}:
      99
    case Nt.Side.value{}:
      118
    case Nt.Side.tree{}:
      116

def Made.put.fields(s: Nt.Side, k: List<&2, Word(8n)>, n: Nat, size: Nat, cs: Nat, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Wi.Put(Side.byte(s), Wi.Put.u32(U32.from_nat(n), Wi.Put.u32(U32.from_nat(size), Wi.Put.u32(U32.from_nat(cs), Wi.Put.lp(k, r)))))

def Made.put(m: Made, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match m:
    case Made{s, k, n, size, cs}:
      Made.put.fields(s, k, n, size, cs, r)

def Mades.put(~M: Data, ~put_m: M -> List<&2, Word(8n)> -> List<&2, Word(8n)>, ms: List<&2, M>) -> List<&2, Word(8n)>:
  match ms:
    case Nil{}:
      Nil{}
    case Con{m, rest}:
      put_m(m, Mades.put(~M, ~put_m, rest))

def Reply.put(~M: Data, ~put_m: M -> List<&2, Word(8n)> -> List<&2, Word(8n)>, r: Reply<M>) -> List<&2, Word(8n)>:
  match r:
    case Reply.ack{rev}:
      Wi.Put(65, Wi.Put.u32(rev, Nil{}))
    case Reply.module{p}:
      Wi.Put(77, p)
    case Reply.part{p}:
      Wi.Put(84, p)
    case Reply.log{Some{cs}}:
      Wi.Put(71, Choices.put(cs))
    case Reply.log{None{}}:
      Wi.Put(80, Nil{})
    case Reply.made{ms}:
      Wi.Put(87, Mades.put(~M, ~put_m, ms))
    case Reply.unknown{}:
      Wi.Put(78, Nil{})
    case Reply.no_book{}:
      Wi.Put(66, Nil{})
    case Reply.no_command{}:
      Wi.Put(69, Nil{})

# The session
# -----------

def Turn.session(~E: Data, ~P: Data, ~M: Data, ~put_m: M -> List<&2, Word(8n)> -> List<&2, Word(8n)>,
  ~L: Type, ~ask: List<&2, Word(8n)> -> (List<&2, Word(8n)> -> L) -> L, ~end: L,
  t: Turn<E, P, M>, go: Server<E, P> -> List<&2, Word(8n)> -> L) -> L:
  match t:
    case Turn.halt{r}:
      ask(Reply.put(~M, ~put_m, r), q => end)
    case Turn.do{r, sv}:
      ask(Reply.put(~M, ~put_m, r), go(sv))

def Server.session(~E: Data, ~P: Data, ~M: Data, ~put_m: M -> List<&2, Word(8n)> -> List<&2, Word(8n)>,
  ~step: Server<E, P> -> Cmd -> Turn<E, P, M>,
  ~L: Type, ~ask: List<&2, Word(8n)> -> (List<&2, Word(8n)> -> L) -> L, ~end: L,
  n: Nat, sv: Server<E, P>, q: List<&2, Word(8n)>) -> L:
  match n:
    case 0n:
      end
    case 1n+m:
      Turn.session(~E, ~P, ~M, ~put_m, ~L, ~ask, ~end, step(sv, Cmd.read(q)), next => r => Server.session(~E, ~P, ~M, ~put_m, ~step, ~L, ~ask, ~end, m, next, r))

type Live is Type:
  Do{r: List<&2, Word(8n)>, k: List<&2, Word(8n)> -> Live}
  End{}

def Live.run(~E: Data, ~P: Data, ~M: Data, ~put_m: M -> List<&2, Word(8n)> -> List<&2, Word(8n)>,
  ~step: Server<E, P> -> Cmd -> Turn<E, P, M>,
  n: Nat, sv: Server<E, P>, q: List<&2, Word(8n)>) -> Live:
  Server.session(~E, ~P, ~M, ~put_m, ~step, ~Live, ~(r => k => Do{r, k}), ~End{}, n, sv, q)
