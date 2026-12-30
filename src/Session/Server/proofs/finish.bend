# A successful drain removes at least one packet. Thus every real
# compile has a final module reply after finitely many next requests.

import Base
import ../../../Shared/queue.bend as Qu
import ../../../Shared/proofs/kit.bend as K
import ../../../Book/impl.bend as Bk
import ../../../Incremental/impl.bend as Inc
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Drive/impl.bend as Dr
import ../../../Compiler/Build/impl.bend as Bd
import ../share.bend as Sh
import ../core.bend as Sc
import ../contract.bend as G
import ./drain.bend as D
import ./transcript.bend as T

def Yes(b: Bool) -> Data: {b == True{} : Bool}

def cut.on(~E: Data, ~P: Data, ~M: Data, ~put: P -> G.Bytes() -> G.Bytes(), k: Sc.Cut<P>, +st: E, +rev: U32) ->
  Yes(T.Goes.on(E, P, M, Sc.Server.cut(~E, ~P, ~M, ~put, k, st, rev))):
  match k:
    case Sc.Cut{_, Qu.Queue{Nil{}, Nil{}}}: {==}
    case Sc.Cut{_, Qu.Queue{Nil{}, Con{_, _}}}: {==}
    case Sc.Cut{_, Qu.Queue{Con{_, _}, _}}: {==}

def load.on(~E: Data, ~P: Data, ~M: Data, ~load: List<&2, Bk.Def> -> E -> E,
  b: Maybe<G.Book()>, +st: E, +rev: U32, +ps: Qu.Queue<P>) ->
  Yes(T.Goes.on(E, P, M, Sc.Server.load(~E, ~P, ~M, ~load, b, st, rev, ps))):
  match b:
    case Some{_}: {==}
    case None{}: {==}

def upsert.on(~E: Data, ~P: Data, ~M: Data, ~edit: List<&2, Inc.DefDelta> -> E -> E,
  b: Maybe<G.Book()>, +st: E, +rev: U32, +ps: Qu.Queue<P>) ->
  Yes(T.Goes.on(E, P, M, Sc.Server.upsert(~E, ~P, ~M, ~edit, b, st, rev, ps))):
  match b:
    case Some{_}: {==}
    case None{}: {==}

def step.on(~E: Data, ~P: Data, ~M: Data,
  ~load: List<&2, Bk.Def> -> E -> E,
  ~edit: List<&2, Inc.DefDelta> -> E -> E,
  ~compile: E -> Qu.Queue<P> -> U32 -> Sc.Turn<E, P, M>,
  ~log: E -> Nt.Side -> G.Bytes() -> Maybe<&2, Maybe<&2, List<&2, Dr.Choice>>>,
  ~made: E -> List<&2, M>,
  ~size: P -> Nat, ~put: P -> G.Bytes() -> G.Bytes(),
  active: @st: E -> @+ps: Qu.Queue<P> -> @+rev: U32 -> Yes(T.Goes.on(E, P, M, compile(st, ps, rev))),
  sv: Sc.Server<E, P>, c: Sc.Cmd, no: {G.Cmd.is_halt(c) == False{} : Bool}) ->
  Yes(T.Goes.on(E, P, M, Sc.Server.step(~E, ~P, ~M, ~load, ~edit, ~compile, ~log, ~made, ~size, ~put, sv, c))):
  match sv c:
    case Sc.Server{+st, +rev, +ps} Sc.Cmd.load{+p}: load.on(~E, ~P, ~M, ~load, Sh.Read.share(Bk.Book.read(p)), st, rev, ps)
    case Sc.Server{+st, +rev, +ps} Sc.Cmd.upsert{+p}: upsert.on(~E, ~P, ~M, ~edit, Sh.Read.share(Bk.Book.read(p)), st, rev, ps)
    case Sc.Server{_, _, _} Sc.Cmd.remove{_}: {==}
    case Sc.Server{+st, +rev, +ps} Sc.Cmd.compile{}: active(st, ps, rev)
    case Sc.Server{+st, +rev, +ps} Sc.Cmd.next{}: cut.on(~E, ~P, ~M, ~put, Sc.Patches.cut(~P, ~size, ps, Sc.Reply.room(), Nil{}), st, rev)
    case Sc.Server{_, _, _} Sc.Cmd.log{_, _}: {==}
    case Sc.Server{_, _, _} Sc.Cmd.work{}: {==}
    case Sc.Server{+st, +rev, +ps} Sc.Cmd.halt{}: K.ft(Yes(T.Goes.on(E, P, M, Sc.Server.step(~E, ~P, ~M, ~load, ~edit, ~compile, ~log, ~made, ~size, ~put, Sc.Server{st, rev, ps}, Sc.Cmd.halt{}))), no)
    case Sc.Server{_, _, _} Sc.Cmd.bad{}: {==}

def cut.end(~E: Data, ~P: Data, ~M: Data, ~put_m: M -> G.Bytes() -> G.Bytes(), ~put: P -> G.Bytes() -> G.Bytes(), k: Sc.Cut<P>, +st: E, +rev: U32) -> Yes(Bool.or(Bool.not(D.None.left(P, D.Cut.rest(P, k))), G.Reply.is_last(T.Turn.bytes(~E, ~P, ~M, ~put_m, Sc.Server.cut(~E, ~P, ~M, ~put, k, st, rev))))):
  match k:
    case Sc.Cut{_, Qu.Queue{Nil{}, Nil{}}}: {==}
    case Sc.Cut{_, Qu.Queue{Nil{}, Con{_, _}}}: {==}
    case Sc.Cut{_, Qu.Queue{Con{_, _}, _}}: {==}

def cut.server(~E: Data, ~P: Data, ~M: Data, ~put_m: M -> G.Bytes() -> G.Bytes(),
  ~step: Sc.Server<E, P> -> Sc.Cmd -> Sc.Turn<E, P, M>,
  ~put: P -> G.Bytes() -> G.Bytes(), k: Sc.Cut<P>, +st: E, +rev: U32, +qs: T.List.of(), +m: Nat) -> {T.Turn.rest(~E, ~P, ~M, ~put_m, ~step, Sc.Server.cut(~E, ~P, ~M, ~put, k, st, rev), qs, m) == T.Answers(~E, ~P, ~M, ~put_m, ~step, qs, m, Sc.Server{st, rev, D.Cut.rest(P, k)}) : T.List.of()}:
  match k:
    case Sc.Cut{_, Qu.Queue{Nil{}, Nil{}}}: {==}
    case Sc.Cut{_, Qu.Queue{Nil{}, Con{_, _}}}: {==}
    case Sc.Cut{_, Qu.Queue{Con{_, _}, _}}: {==}

def Nexts(m: Nat) -> T.List.of(): List.replicate(G.Bytes(), m, G.Next())

# each of m times N gives the next part of the queue. The facts about a server are no ~ arguments: the front end puts
# out the functions in the type of such an argument for an unknown server and for the real one, and these are not equal
def Steps(~E: Data, ~P: Data, ~M: Data,
  ~step: Sc.Server<E, P> -> Sc.Cmd -> Sc.Turn<E, P, M>,
  ~size: P -> Nat, ~put: P -> G.Bytes() -> G.Bytes(), m: Nat, +st: E, +rev: U32, +ps: Qu.Queue<P>) -> Data:
  match m:
    case 0n:
      Unit
    case 1n+k:
      K.P2({step(Sc.Server{st, rev, ps}, Sc.Cmd.next{}) ==
        Sc.Server.cut(~E, ~P, ~M, ~put, Sc.Patches.cut(~P, ~size, ps, Sc.Reply.room(), Nil{}), st, rev) : Sc.Turn<E, P, M>},
        Steps(~E, ~P, ~M, ~step, ~size, ~put, k, st, rev, D.Cut.rest(P, Sc.Patches.cut(~P, ~size, ps, Sc.Reply.room(), Nil{}))))

def Drains(~E: Data, ~P: Data, ~M: Data,
  ~step: Sc.Server<E, P> -> Sc.Cmd -> Sc.Turn<E, P, M>,
  ~size: P -> Nat, ~put: P -> G.Bytes() -> G.Bytes()) -> Type:
  @+m: Nat -> @+st: E -> @+rev: U32 -> @+ps: Qu.Queue<P> -> Steps(~E, ~P, ~M, ~step, ~size, ~put, m, st, rev, ps)

def next.step(~E: Data, ~P: Data, ~M: Data, ~put_m: M -> G.Bytes() -> G.Bytes(),
  ~step: Sc.Server<E, P> -> Sc.Cmd -> Sc.Turn<E, P, M>,
  ~size: P -> Nat, ~put: P -> G.Bytes() -> G.Bytes(),
  +qs: T.List.of(), +m: Nat, +st: E, +rev: U32, +ps: Qu.Queue<P>,
  next: {step(Sc.Server{st, rev, ps}, Sc.Cmd.next{}) ==
    Sc.Server.cut(~E, ~P, ~M, ~put, Sc.Patches.cut(~P, ~size, ps, Sc.Reply.room(), Nil{}), st, rev) : Sc.Turn<E, P, M>}) ->
  {T.Answers(~E, ~P, ~M, ~put_m, ~step, Con{G.Next(), qs}, 1n+m, Sc.Server{st, rev, ps}) == Con{T.Turn.bytes(~E, ~P, ~M, ~put_m, Sc.Server.cut(~E, ~P, ~M, ~put, Sc.Patches.cut(~P, ~size, ps, Sc.Reply.room(), Nil{}), st, rev)), T.Turn.rest(~E, ~P, ~M, ~put_m, ~step, Sc.Server.cut(~E, ~P, ~M, ~put, Sc.Patches.cut(~P, ~size, ps, Sc.Reply.room(), Nil{}), st, rev), qs, m)} : T.List.of()}:
  %next :
    {T.Answers(~E, ~P, ~M, ~put_m, ~step, Con{G.Next(), qs}, 1n+m, Sc.Server{st, rev, ps}) ==
      Con{T.Turn.bytes(~E, ~P, ~M, ~put_m, _), T.Turn.rest(~E, ~P, ~M, ~put_m, ~step, _, qs, m)} : T.List.of()}
  %T.read.next() :
    {T.Answers(~E, ~P, ~M, ~put_m, ~step, Con{G.Next(), qs}, 1n+m, Sc.Server{st, rev, ps}) ==
      Con{T.Turn.bytes(~E, ~P, ~M, ~put_m, step(Sc.Server{st, rev, ps}, _)), T.Turn.rest(~E, ~P, ~M, ~put_m, ~step, step(Sc.Server{st, rev, ps}, _), qs, m)} : T.List.of()}
  T.answers.step(~E, ~P, ~M, ~put_m, ~step, G.Next(), qs, m, Sc.Server{st, rev, ps})

def parts.done(~E: Data, ~P: Data, ~M: Data, ~put_m: M -> G.Bytes() -> G.Bytes(),
  ~step: Sc.Server<E, P> -> Sc.Cmd -> Sc.Turn<E, P, M>,
  ~size: P -> Nat, ~put: P -> G.Bytes() -> G.Bytes(),
  m: Nat, +t: Nat, +st: E, +rev: U32, +ps: Qu.Queue<P>, +l: G.Bytes(), +h: Yes(Nat.is_le(D.Count(P, ps), m)), +z: Yes(Bool.or(Bool.not(D.None.left(P, ps)), G.Reply.is_last(l))),
  s: Steps(~E, ~P, ~M, ~step, ~size, ~put, m, st, rev, ps)) ->
  Yes(G.Replies.are_done(Con{l, T.Answers(~E, ~P, ~M, ~put_m, ~step, Nexts(m), Nat.add(T.Len(Nexts(m)), t), Sc.Server{st, rev, ps})})):
  match m:
    case 0n:
      D.none.end(P, ps, l, h, z)
    case 1n++k:
      (now, rest) = s
      +c = Sc.Patches.cut(~P, ~size, ps, Sc.Reply.room(), Nil{})
      +tn = Sc.Server.cut(~E, ~P, ~M, ~put, c, st, rev)
      +n = Nat.add(T.Len(Nexts(k)), t)
      %Equal.sym(T.List.of(), T.Answers(~E, ~P, ~M, ~put_m, ~step, Con{G.Next(), Nexts(k)}, 1n+n, Sc.Server{st, rev, ps}), Con{T.Turn.bytes(~E, ~P, ~M, ~put_m, tn), T.Turn.rest(~E, ~P, ~M, ~put_m, ~step, tn, Nexts(k), n)}, next.step(~E, ~P, ~M, ~put_m, ~step, ~size, ~put, Nexts(k), n, st, rev, ps, now)) : Yes(G.Replies.are_done(Con{l, _}))
      %Equal.sym(T.List.of(), T.Turn.rest(~E, ~P, ~M, ~put_m, ~step, tn, Nexts(k), n), T.Answers(~E, ~P, ~M, ~put_m, ~step, Nexts(k), n, Sc.Server{st, rev, D.Cut.rest(P, c)}), cut.server(~E, ~P, ~M, ~put_m, ~step, ~put, c, st, rev, Nexts(k), n)) : Yes(G.Replies.are_done(Con{l, Con{T.Turn.bytes(~E, ~P, ~M, ~put_m, tn), _}}))
      parts.done(~E, ~P, ~M, ~put_m, ~step, ~size, ~put, k, t, st, rev, D.Cut.rest(P, c), T.Turn.bytes(~E, ~P, ~M, ~put_m, tn), D.cut.less(~P, ~size, ps, Sc.Reply.room(), k, {==}, h), cut.end(~E, ~P, ~M, ~put_m, ~put, c, st, rev), rest)

def compiled.done(~E: Data, ~P: Data, ~M: Data, ~put_m: M -> G.Bytes() -> G.Bytes(),
  ~step: Sc.Server<E, P> -> Sc.Cmd -> Sc.Turn<E, P, M>,
  ~size: P -> Nat, ~put: P -> G.Bytes() -> G.Bytes(),
  +qs: List<&2, P>, +st: E, +ps: Qu.Queue<P>, +rev: U32, +t: Nat, drains: Drains(~E, ~P, ~M, ~step, ~size, ~put)) ->
  Yes(G.Replies.are_done(Con{T.Turn.bytes(~E, ~P, ~M, ~put_m, Sc.Server.compiled(~E, ~P, ~M, ~size, ~put, qs, st, ps, rev)),
    T.Turn.rest(~E, ~P, ~M, ~put_m, ~step, Sc.Server.compiled(~E, ~P, ~M, ~size, ~put, qs, st, ps, rev),
      Nexts(D.Count(P, Sc.Patches.enqueue(~P, ps, qs))), Nat.add(T.Len(Nexts(D.Count(P, Sc.Patches.enqueue(~P, ps, qs)))), t))})):
  +as = Sc.Patches.enqueue(~P, ps, qs)
  +k = Sc.Patches.cut(~P, ~size, as, Sc.Reply.room(), Nil{})
  +m = D.Count(P, as)
  +n = Nat.add(T.Len(Nexts(m)), t)
  +tn = Sc.Server.cut(~E, ~P, ~M, ~put, k, st, rev)
  %Equal.sym(T.List.of(), T.Turn.rest(~E, ~P, ~M, ~put_m, ~step, tn, Nexts(m), n), T.Answers(~E, ~P, ~M, ~put_m, ~step, Nexts(m), n, Sc.Server{st, rev, D.Cut.rest(P, k)}), cut.server(~E, ~P, ~M, ~put_m, ~step, ~put, k, st, rev, Nexts(m), n)) : Yes(G.Replies.are_done(Con{T.Turn.bytes(~E, ~P, ~M, ~put_m, tn), _}))
  parts.done(~E, ~P, ~M, ~put_m, ~step, ~size, ~put, m, t, st, rev, D.Cut.rest(P, k), T.Turn.bytes(~E, ~P, ~M, ~put_m, tn), D.cut.le(~P, ~size, as, Sc.Reply.room(), Nil{}), cut.end(~E, ~P, ~M, ~put_m, ~put, k, st, rev), drains(m, st, rev, D.Cut.rest(P, k)))

def whole.done(~E: Data, ~P: Data, ~M: Data, ~put_m: M -> G.Bytes() -> G.Bytes(),
  ~step: Sc.Server<E, P> -> Sc.Cmd -> Sc.Turn<E, P, M>,
  ~size: P -> Nat, ~put: P -> G.Bytes() -> G.Bytes(),
  +qs: List<&2, P>, +st: E, +ps: Qu.Queue<P>, +rev: U32, +t: Nat, +before: E,
  same: {step(Sc.Server{before, rev, ps}, Sc.Cmd.compile{}) == Sc.Server.compiled(~E, ~P, ~M, ~size, ~put, qs, st, ps, rev) : Sc.Turn<E, P, M>},
  drains: Drains(~E, ~P, ~M, ~step, ~size, ~put)) ->
  Yes(G.Replies.are_done(T.Answers(~E, ~P, ~M, ~put_m, ~step, Con{G.Compile(), Nexts(D.Count(P, Sc.Patches.enqueue(~P, ps, qs)))},
    Nat.add(T.Len(Con{G.Compile(), Nexts(D.Count(P, Sc.Patches.enqueue(~P, ps, qs)))}), t), Sc.Server{before, rev, ps}))):
  +m = D.Count(P, Sc.Patches.enqueue(~P, ps, qs))
  +n = Nat.add(T.Len(Nexts(m)), t)
  +sv : Sc.Server<E, P> = Sc.Server{before, rev, ps}
  +tn = step(sv, Sc.Cmd.compile{})
  %Equal.sym(T.List.of(), T.Answers(~E, ~P, ~M, ~put_m, ~step, Con{G.Compile(), Nexts(m)}, 1n+n, sv),
    Con{T.Turn.bytes(~E, ~P, ~M, ~put_m, tn), T.Turn.rest(~E, ~P, ~M, ~put_m, ~step, tn, Nexts(m), n)},
    (%T.read.compile() :
      {T.Answers(~E, ~P, ~M, ~put_m, ~step, Con{G.Compile(), Nexts(m)}, 1n+n, sv) ==
        Con{T.Turn.bytes(~E, ~P, ~M, ~put_m, step(sv, _)), T.Turn.rest(~E, ~P, ~M, ~put_m, ~step, step(sv, _), Nexts(m), n)} : T.List.of()};
     T.answers.step(~E, ~P, ~M, ~put_m, ~step, G.Compile(), Nexts(m), n, sv))) : Yes(G.Replies.are_done(_))
  %Equal.sym(Sc.Turn<E, P, M>, tn, Sc.Server.compiled(~E, ~P, ~M, ~size, ~put, qs, st, ps, rev), same) :
    Yes(G.Replies.are_done(Con{T.Turn.bytes(~E, ~P, ~M, ~put_m, _), T.Turn.rest(~E, ~P, ~M, ~put_m, ~step, _, Nexts(m), n)}))
  compiled.done(~E, ~P, ~M, ~put_m, ~step, ~size, ~put, qs, st, ps, rev, t, drains)

def ends(~E: Data, ~P: Data, ~M: Data, ~put_m: M -> G.Bytes() -> G.Bytes(),
  ~step: Sc.Server<E, P> -> Sc.Cmd -> Sc.Turn<E, P, M>,
  ~keeps: @sv: Sc.Server<E, P> -> @c: Sc.Cmd -> {G.Cmd.is_halt(c) == False{} : Bool} -> Yes(T.Goes.on(E, P, M, step(sv, c))),
  +xs: T.List.of(), +t: Nat, +sv: Sc.Server<E, P>, +on: {G.Requests.have_halt(xs) == False{} : Bool}, +m: Nat,
  done: Yes(G.Replies.are_done(T.Answers(~E, ~P, ~M, ~put_m, ~step, Con{G.Compile(), Nexts(m)},
    Nat.add(T.Len(Con{G.Compile(), Nexts(m)}), t), T.Run(~E, ~P, ~M, ~step, xs, sv))))) ->
  Yes(G.Replies.are_done(T.Answers(~E, ~P, ~M, ~put_m, ~step, G.Requests.whole(xs, m),
    Nat.add(T.Len(G.Requests.whole(xs, m)), t), sv))):
  T.run.done(~E, ~P, ~M, ~put_m, ~step, ~keeps, xs, Con{G.Compile(), Nexts(m)}, t, sv, {==}, on, done)

# how many N are enough for the server sv. patches, after: what a compile of an engine sends, and the
# engine that it leaves
def More(~E: Data, ~P: Data, ~patches: E -> List<&2, P>, sv: Sc.Server<E, P>) -> Nat:
  match sv:
    case Sc.Server{st, _, ps}: D.Count(P, Sc.Patches.enqueue(~P, ps, patches(st)))

def Same(~E: Data, ~P: Data, ~M: Data, ~step: Sc.Server<E, P> -> Sc.Cmd -> Sc.Turn<E, P, M>,
  ~size: P -> Nat, ~put: P -> G.Bytes() -> G.Bytes(), ~patches: E -> List<&2, P>, ~after: E -> E) -> Type:
  @+st: E -> @+rev: U32 -> @+ps: Qu.Queue<P> ->
  {step(Sc.Server{st, rev, ps}, Sc.Cmd.compile{}) ==
    Sc.Server.compiled(~E, ~P, ~M, ~size, ~put, patches(st), after(st), ps, rev) : Sc.Turn<E, P, M>}

def server.done(~E: Data, ~P: Data, ~M: Data, ~put_m: M -> G.Bytes() -> G.Bytes(),
  ~step: Sc.Server<E, P> -> Sc.Cmd -> Sc.Turn<E, P, M>,
  ~size: P -> Nat, ~put: P -> G.Bytes() -> G.Bytes(),
  ~patches: E -> List<&2, P>, ~after: E -> E,
  sv: Sc.Server<E, P>, +t: Nat, drains: Drains(~E, ~P, ~M, ~step, ~size, ~put),
  same: Same(~E, ~P, ~M, ~step, ~size, ~put, ~patches, ~after)) ->
  Yes(G.Replies.are_done(T.Answers(~E, ~P, ~M, ~put_m, ~step, Con{G.Compile(), Nexts(More(~E, ~P, ~patches, sv))},
    Nat.add(T.Len(Con{G.Compile(), Nexts(More(~E, ~P, ~patches, sv))}), t), sv))):
  match sv:
    case Sc.Server{+st, +rev, +ps}:
      whole.done(~E, ~P, ~M, ~put_m, ~step, ~size, ~put, patches(st), after(st), ps, rev, t, st, same(st, rev, ps), drains)

# FACT: any requests but a halt, then C and so many N, for a server of any target. open: a
# server; live: its session; gives: that this gives the same replies
def finishes(~E: Data, ~P: Data, ~M: Data, ~put_m: M -> G.Bytes() -> G.Bytes(),
  ~step: Sc.Server<E, P> -> Sc.Cmd -> Sc.Turn<E, P, M>,
  ~size: P -> Nat, ~put: P -> G.Bytes() -> G.Bytes(),
  ~keeps: @sv: Sc.Server<E, P> -> @c: Sc.Cmd -> {G.Cmd.is_halt(c) == False{} : Bool} -> Yes(T.Goes.on(E, P, M, step(sv, c))),
  ~patches: E -> List<&2, P>, ~after: E -> E,
  ~open: Bd.Own -> Nat -> Sc.Server<E, P>,
  ~live: Nat -> Bd.Own -> Nat -> G.Bytes() -> Sc.Live,
  drains: Drains(~E, ~P, ~M, ~step, ~size, ~put), same: Same(~E, ~P, ~M, ~step, ~size, ~put, ~patches, ~after),
  gives: @+qs: T.List.of() -> @+t: Nat -> @+o: Bd.Own -> @+n: Nat ->
    {T.Answers(~E, ~P, ~M, ~put_m, ~step, qs, t, open(o, n)) == G.Server.replies(~live, t, o, n, qs) : T.List.of()}) ->
  G.Client.finishes(~live):
  +o => +n => +t => +before => on =>
  +sv = open(o, n)
  +to = T.Run(~E, ~P, ~M, ~step, before, sv)
  +m = More(~E, ~P, ~patches, to)
  +qs = G.Requests.whole(before, m)
  (m, (%gives(qs, Nat.add(T.Len(qs), t), o, n) : {G.Replies.are_done(_) == True{} : Bool};
    ends(~E, ~P, ~M, ~put_m, ~step, ~keeps, before, t, sv, on, m,
      server.done(~E, ~P, ~M, ~put_m, ~step, ~size, ~put, ~patches, ~after, to, t, drains, same))))
