# The compile server: after a compile
# ===================================
#
# The replies of the session are those of the steps of the server (answers.do). Once a compile
# is done, the module that the client gets does not change until the next one (after.good).

import Base
import ../../../Shared/queue.bend as Qu
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Incremental/Engine/spec.bend as Is
import ../../../Incremental/Engine/impl.bend as En
import ../impl.bend as Sv
import ../core.bend as Sc
import ../spec.bend as Sp
import ./parts.bend as P
import ./client.bend as C

def Yes(b: Bool) -> Data: {b == True{} : Bool}
def List.of() -> Data: List<&2, Sp.Bytes()>

# The replies of a server
# -----------------------

# those to the requests qs; t: how many it takes
def Answers(qs: List.of(), t: Nat, sv: Sc.Server<En.Engine, Lk.Patch>) -> List.of():
  match qs:
    case Nil{}: Nil{}
    case Con{q, rest}: Sp.Live.replies(rest, Sv.Live.run(t, sv, q))

# the empty replies after the end
def Empties(qs: List.of()) -> List.of():
  match qs:
    case Nil{}: Nil{}
    case Con{_, rest}: Sp.Live.replies(rest, Sc.End{})

# what follows the turn: the replies to the requests qs after it
def Turn.rest(tn: Sc.Turn<En.Engine, Lk.Patch, Sv.Made>, qs: List.of(), m: Nat) -> List.of():
  match tn:
    case Sc.Turn.halt{_}: Empties(qs)
    case Sc.Turn.do{_, sv}: Answers(qs, m, sv)

# the session of the laws after the turn tn, whose server takes m requests
def Then(tn: Sc.Turn<En.Engine, Lk.Patch, Sv.Made>, m: Nat) -> Sc.Live:
  Sv.Turn.session(~Sc.Live, ~(r => k => Sc.Do{r, k}), ~Sc.End{}, tn, x => q => Sv.Server.session(~Sc.Live, ~(r => k => Sc.Do{r, k}), ~Sc.End{}, m, x, q))

def do.is(qs: List.of(), +m: Nat, +r: Sc.Reply<Sv.Made>, +sv: Sc.Server<En.Engine, Lk.Patch>) -> {Sp.Live.replies(qs, Then(Sc.Turn.do{r, sv}, m)) == Con{Sv.Reply.put(r), Answers(qs, m, sv)} : List.of()}:
  match qs:
    case Nil{}: {==}
    case Con{+q, +rest}: {==}

def halt.is(qs: List.of(), +m: Nat, +r: Sc.Reply<Sv.Made>) -> {Sp.Live.replies(qs, Then(Sc.Turn.halt{r}, m)) == Con{Sv.Reply.put(r), Empties(qs)} : List.of()}:
  match qs:
    case Nil{}: {==}
    case Con{+q, +rest}: {==}

def turn.is(tn: Sc.Turn<En.Engine, Lk.Patch, Sv.Made>, +qs: List.of(), +m: Nat) -> {Sp.Live.replies(qs, Then(tn, m)) == Con{C.Turn.bytes(tn), Turn.rest(tn, qs, m)} : List.of()}:
  match tn:
    case Sc.Turn.halt{+r}: halt.is(qs, m, r)
    case Sc.Turn.do{+r, +sv}: do.is(qs, m, r, sv)

# FACT: the replies are those of the first step and of the rest
def answers.step(+q: Sp.Bytes(), +rest: List.of(), +m: Nat, +sv: Sc.Server<En.Engine, Lk.Patch>) -> {Answers(Con{q, rest}, 1n+m, sv) == Con{C.Turn.bytes(Sv.Server.step(sv, Sv.Cmd.read(q))), Turn.rest(Sv.Server.step(sv, Sv.Cmd.read(q)), rest, m)} : List.of()}:
  turn.is(Sv.Server.step(sv, Sv.Cmd.read(q)), rest, m)

def answers.none(+q: Sp.Bytes(), rest: List.of(), +sv: Sc.Server<En.Engine, Lk.Patch>) -> {Answers(Con{q, rest}, 0n, sv) == Con{Nil{}, Empties(rest)} : List.of()}:
  match rest:
    case Nil{}: {==}
    case Con{_, _}: {==}

# FACT: an empty reply is no last part
def empties.done(qs: List.of(), +l: Sp.Bytes(), no: {Sp.Reply.is_last(l) == False{} : Bool}) -> {Sp.Replies.are_done(Con{l, Empties(qs)}) == False{} : Bool}:
  match qs:
    case Nil{}: no
    case Con{+q, Nil{}}: {==}
    case Con{+q, Con{+x, +rest}}: empties.done(Con{x, rest}, Nil{}, {==})

# After a compile
# ---------------

def Module(rs: List.of(), +c: P.Pieces()) -> Sp.Bytes():
  Is.Host.join(Sp.Client.pieces(rs, c))

# after a last part nothing waits
def end.good(ps: P.Pending(), +c: P.Pieces(), +l: Sp.Bytes(), +p: Sp.Bytes(), e: {Is.Host.join(Is.Host.patches(P.Waiting(ps), c)) == p : Sp.Bytes()}, z: Yes(Bool.or(Bool.not(Sp.Reply.is_last(l)), C.None.left(ps))), done: Yes(Sp.Reply.is_last(l))) -> {Is.Host.join(c) == p : Sp.Bytes()}:
  match ps:
    case Qu.Queue{Nil{}, Nil{}}: e
    case Qu.Queue{Nil{}, Con{_, _}}:
      K.ff({Is.Host.join(c) == p : Sp.Bytes()}, (%done : Yes(Bool.or(Bool.not(_), False{})); z : Yes(Bool.or(Bool.not(Sp.Reply.is_last(l)), False{}))))
    case Qu.Queue{Con{_, _}, _}:
      K.ff({Is.Host.join(c) == p : Sp.Bytes()}, (%done : Yes(Bool.or(Bool.not(_), False{})); z : Yes(Bool.or(Bool.not(Sp.Reply.is_last(l)), False{}))))

# the turn tn, and then the requests rest
def turn.good(tn: Sc.Turn<En.Engine, Lk.Patch, Sv.Made>, +rest: List.of(), +m: Nat, +ps: P.Pending(), +c: P.Pieces(), +p: Sp.Bytes(), +e: {Is.Host.join(Is.Host.patches(P.Waiting(ps), c)) == p : Sp.Bytes()}, g: C.Goes(tn, ps, c), +done: Yes(Sp.Replies.are_done(Con{C.Turn.bytes(tn), Turn.rest(tn, rest, m)})), +small: Yes(Sp.Replies.are_small(Turn.rest(tn, rest, m))),
  ih: @+st: En.Engine -> @+rev: U32 -> @+qs: P.Pending() -> @+c2: P.Pieces() -> @+l: Sp.Bytes() -> @+e2: {Is.Host.join(Is.Host.patches(P.Waiting(qs), c2)) == p : Sp.Bytes()} -> @+h2: P.All.sized(P.Waiting(qs)) -> @+z2: Yes(Bool.or(Bool.not(Sp.Reply.is_last(l)), C.None.left(qs))) ->
    @+d2: Yes(Sp.Replies.are_done(Con{l, Answers(rest, m, Sc.Server{st, rev, qs})})) -> @+s2: Yes(Sp.Replies.are_small(Answers(rest, m, Sc.Server{st, rev, qs}))) -> {Module(Answers(rest, m, Sc.Server{st, rev, qs}), c2) == p : Sp.Bytes()}) ->
  {Module(Con{C.Turn.bytes(tn), Turn.rest(tn, rest, m)}, c) == p : Sp.Bytes()}:
  match tn:
    case Sc.Turn.halt{+r}:
      K.ff({Module(Con{Sv.Reply.put(r), Empties(rest)}, c) == p : Sp.Bytes()}, (%empties.done(rest, Sv.Reply.put(r), g) : Yes(_); done))
    case Sc.Turn.do{+r, Sc.Server{+st, +rev, +qs}}:
      (e1, x) = g
      (h2, z2) = x
      ih(st, rev, qs, Is.Host.pieces(Sp.Reply.pieces(Sv.Reply.put(r)), c), Sv.Reply.put(r), Equal.trans(Sp.Bytes(), Is.Host.join(Is.Host.patches(P.Waiting(qs), Is.Host.pieces(Sp.Reply.pieces(Sv.Reply.put(r)), c))), Is.Host.join(Is.Host.patches(P.Waiting(ps), c)), p,
        Equal.cong(P.Pieces(), Sp.Bytes(), y => Is.Host.join(y), Is.Host.patches(P.Waiting(qs), Is.Host.pieces(Sp.Reply.pieces(Sv.Reply.put(r)), c)), Is.Host.patches(P.Waiting(ps), c), e1), e), h2, z2, done, small)

# FACT: when all patches together make the module p, a client that has got a last part has p.
# l: the last reply so far
def after.good(qs: List.of(), t: Nat, +st: En.Engine, +rev: U32, +ps: P.Pending(), +c: P.Pieces(), +l: Sp.Bytes(), +p: Sp.Bytes(), +e: {Is.Host.join(Is.Host.patches(P.Waiting(ps), c)) == p : Sp.Bytes()}, +h: P.All.sized(P.Waiting(ps)), +z: Yes(Bool.or(Bool.not(Sp.Reply.is_last(l)), C.None.left(ps))),
  +once: {Sp.Requests.have_compile(qs) == False{} : Bool}, +done: Yes(Sp.Replies.are_done(Con{l, Answers(qs, t, Sc.Server{st, rev, ps})})), +small: Yes(Sp.Replies.are_small(Answers(qs, t, Sc.Server{st, rev, ps})))) ->
  {Module(Answers(qs, t, Sc.Server{st, rev, ps}), c) == p : Sp.Bytes()}:
  match qs t:
    case Nil{} _: end.good(ps, c, l, p, e, z, done)
    case Con{+q, +rest} 0n:
      K.ff({Module(Answers(Con{q, rest}, 0n, Sc.Server{st, rev, ps}), c) == p : Sp.Bytes()},
        (%empties.done(rest, Nil{}, {==}) : Yes(_); (%answers.none(q, rest, Sc.Server{st, rev, ps}) : Yes(Sp.Replies.are_done(Con{l, _})); done) : Yes(Sp.Replies.are_done(Con{l, Con{Nil{}, Empties(rest)}}))))
    case Con{+q, +rest} 1n++m:
      +sv = {Sc.Server{st, rev, ps} : Sc.Server<En.Engine, Lk.Patch>}
      +k = Sv.Cmd.read(q)
      +tn = Sv.Server.step(sv, k)
      +a = {answers.step(q, rest, m, sv) : {Answers(Con{q, rest}, 1n+m, sv) == Con{C.Turn.bytes(tn), Turn.rest(tn, rest, m)} : List.of()}}
      +d = {(%a : Yes(Sp.Replies.are_done(Con{l, _})); done) : Yes(Sp.Replies.are_done(Con{l, Con{C.Turn.bytes(tn), Turn.rest(tn, rest, m)}}))}
      +s = {(%a : Yes(Sp.Replies.are_small(_)); small) : Yes(Sp.Replies.are_small(Con{C.Turn.bytes(tn), Turn.rest(tn, rest, m)}))}
      +f = Nt.Nat.fits(List.length(&2, Word(8n), C.Turn.bytes(tn)))
      +r = Sp.Replies.are_small(Turn.rest(tn, rest, m))
      %Equal.sym(List.of(), Answers(Con{q, rest}, 1n+m, sv), Con{C.Turn.bytes(tn), Turn.rest(tn, rest, m)}, a) : {Module(_, c) == p : Sp.Bytes()}
      turn.good(tn, rest, m, ps, c, p, e, C.step.goes(k, st, rev, ps, c, h, Bo.or.f.l(Sp.Cmd.is_compile(k), Sp.Requests.have_compile(rest), once), K.and.l(f, r, s)), d, K.and.r(f, r, s),
        st2 => rev2 => qs2 => c2 => l2 => e2 => h2 => z2 => d2 => s2 => after.good(rest, m, st2, rev2, qs2, c2, l2, p, e2, h2, z2, Bo.or.f.r(Sp.Cmd.is_compile(k), Sp.Requests.have_compile(rest), once), d2, s2))

# whether there is a request
def some(qs: List.of()) -> Bool:
  match qs:
    case Nil{}: False{}
    case Con{_, _}: True{}

# FACT: when there are more requests, the last reply is one of theirs
def done.tail(qs: List.of(), t: Nat, +sv: Sc.Server<En.Engine, Lk.Patch>, +l: Sp.Bytes(), h: {some(qs) == True{} : Bool}, d: Yes(Sp.Replies.are_done(Con{l, Answers(qs, t, sv)}))) -> Yes(Sp.Replies.are_done(Answers(qs, t, sv))):
  match qs t:
    case Nil{} _:
      K.ff(Yes(Sp.Replies.are_done(Nil{})), h)
    case Con{+q, +rest} 0n:
      %Equal.sym(List.of(), Answers(Con{q, rest}, 0n, sv), Con{Nil{}, Empties(rest)}, answers.none(q, rest, sv)) : Yes(Sp.Replies.are_done(_))
      (%answers.none(q, rest, sv) : Yes(Sp.Replies.are_done(Con{l, _})); d)
    case Con{+q, +rest} 1n++m:
      +tn = Sv.Server.step(sv, Sv.Cmd.read(q))
      %Equal.sym(List.of(), Answers(Con{q, rest}, 1n+m, sv), Con{C.Turn.bytes(tn), Turn.rest(tn, rest, m)}, answers.step(q, rest, m, sv)) : Yes(Sp.Replies.are_done(_))
      (%answers.step(q, rest, m, sv) : Yes(Sp.Replies.are_done(Con{l, _})); d)

def read.compile() -> {Sv.Cmd.read(Sp.Compile()) == Sc.Cmd.compile{} : Sc.Cmd}:
  {==}

# the replies to C and to what comes after it
def compile.step(+after: List.of(), +m: Nat, +st: En.Engine, +rev: U32, +ps: P.Pending()) ->
  {Answers(Con{Sp.Compile(), after}, 1n+m, Sc.Server{st, rev, ps}) == Con{C.Turn.bytes(Sv.Server.compiled(En.Engine.compile(st), ps, rev)), Turn.rest(Sv.Server.compiled(En.Engine.compile(st), ps, rev), after, m)} : List.of()}:
  %read.compile() : {Answers(Con{Sp.Compile(), after}, 1n+m, Sc.Server{st, rev, ps}) == Con{C.Turn.bytes(Sv.Server.step(Sc.Server{st, rev, ps}, _)), Turn.rest(Sv.Server.step(Sc.Server{st, rev, ps}, _), after, m)} : List.of()}
  answers.step(Sp.Compile(), after, m, Sc.Server{st, rev, ps})

def read.next() -> {Sv.Cmd.read(Sp.Next()) == Sc.Cmd.next{} : Sc.Cmd}:
  {==}

# the replies to N and to what comes after it
def next.step(+qs: List.of(), +m: Nat, +st: En.Engine, +rev: U32, +ps: P.Pending()) ->
  {Answers(Con{Sp.Next(), qs}, 1n+m, Sc.Server{st, rev, ps}) == Con{C.Turn.bytes(Sv.Server.cut(Sv.Patches.cut(ps, Sv.Reply.room(), Nil{}), st, rev)), Turn.rest(Sv.Server.cut(Sv.Patches.cut(ps, Sv.Reply.room(), Nil{}), st, rev), qs, m)} : List.of()}:
  %read.next() : {Answers(Con{Sp.Next(), qs}, 1n+m, Sc.Server{st, rev, ps}) == Con{C.Turn.bytes(Sv.Server.step(Sc.Server{st, rev, ps}, _)), Turn.rest(Sv.Server.step(Sc.Server{st, rev, ps}, _), qs, m)} : List.of()}
  answers.step(Sp.Next(), qs, m, Sc.Server{st, rev, ps})
