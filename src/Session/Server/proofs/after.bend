# The compile server: after a compile
# ===================================
#
# The replies of the session are those of the steps of the server (answers.do). Once a compile
# is done, the module that the client gets does not change until the next one (after.good).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Incremental/Engine/spec.bend as Is
import ../../../Incremental/Engine/impl.bend as En
import ../impl.bend as Sv
import ../spec.bend as Sp
import ./parts.bend as P
import ./client.bend as C
import ../../../Shared/proofs/bools.bend as Bo

def List.of() -> Data:
  List<&2, Sp.Bytes()>

# The replies of a server
# -----------------------

# those to the requests qs; t: how many it takes
def Answers(qs: List.of(), t: Nat, sv: Sv.Server) -> List.of():
  match qs:
    case Nil{}:
      qs
    case Con{q, rest}:
      Sp.Live.replies(rest, Sv.Live.run(t, sv, q))

# the empty replies after the end
def Empties(qs: List.of()) -> List.of():
  match qs:
    case Nil{}:
      qs
    case Con{_, rest}:
      Sp.Live.replies(rest, Sv.End{})

# what follows the turn: the replies to the requests qs after it
def Turn.rest(tn: Sv.Turn, qs: List.of(), m: Nat) -> List.of():
  match tn:
    case Sv.Turn.halt{_}:
      Empties(qs)
    case Sv.Turn.do{_, sv}:
      Answers(qs, m, sv)

# FACT: the replies are those of the first step and of the rest
def answers.step(+q: Sp.Bytes(), +rest: List.of(), +m: Nat, +sv: Sv.Server) -> {Answers(Con{q, rest}, 1n+m, sv) == Con{C.Turn.bytes(Sv.Server.step(sv, Sv.Cmd.read(q))), Turn.rest(Sv.Server.step(sv, Sv.Cmd.read(q)), rest, m)} : List.of()}:
  {\{Sv.Turn.halt: r => \{Nil: {==}; \{Con: _ => _ => {==}; \{}}}; \{Sv.Turn.do: r => sv2 => \{Nil: {==}; \{Con: _ => _ => {==}; \{}}}; \{}}} : @tn2: Sv.Turn -> @+qs2: List.of() -> {Sp.Live.replies(qs2, Sv.Turn.session(~Sv.Live, ~(r => k => Sv.Do{r, k}), ~Sv.End{}, tn2, x => q => Sv.Server.session(~Sv.Live, ~(r => k => Sv.Do{r, k}), ~Sv.End{}, m, x, q))) == Con{C.Turn.bytes(tn2), Turn.rest(tn2, qs2, m)} : List.of()}}(Sv.Server.step(sv, Sv.Cmd.read(q)), rest)

def answers.none(+q: Sp.Bytes(), rest: List.of(), +sv: Sv.Server) -> {Answers(Con{q, rest}, 0n, sv) == Con{Nil{}, Empties(rest)} : List.of()}:
  match rest:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

# FACT: an empty reply is no last part
def empties.done(qs: List.of(), +l: Sp.Bytes(), no: K.No(Sp.Reply.is_last(l))) -> K.No(Sp.Replies.are_done(Con{l, Empties(qs)})):
  match qs:
    case Nil{}:
      no
    case Con{_, Nil{}}:
      {==}
    case Con{_, Con{+x, +rest}}:
      empties.done(Con{x, rest}, Nil{}, {==})

# After a compile
# ---------------

def Module(rs: List.of(), +c: P.Pieces()) -> Sp.Bytes():
  Is.Host.join(Sp.Client.pieces(rs, c))

# the turn tn, and then the requests rest
def turn.good(tn: Sv.Turn, +rest: List.of(), +m: Nat, +ps: P.Patches(), +c: P.Pieces(), +p: Sp.Bytes(), +e: {Is.Host.join(Is.Host.patches(ps, c)) == p : Sp.Bytes()}, g: C.Goes(tn, ps, c), +done: K.Yes(Sp.Replies.are_done(Con{C.Turn.bytes(tn), Turn.rest(tn, rest, m)})), +small: K.Yes(Sp.Replies.are_small(Turn.rest(tn, rest, m))),
  ih: @+st: En.Engine -> @+rev: U32 -> @+qs: P.Patches() -> @+c2: P.Pieces() -> @+l: Sp.Bytes() -> @+e2: {Is.Host.join(Is.Host.patches(qs, c2)) == p : Sp.Bytes()} -> @+h2: P.All.sized(qs) -> @+z2: K.Yes(Bool.or(Bool.not(Sp.Reply.is_last(l)), C.None.left(qs))) ->
    @+d2: K.Yes(Sp.Replies.are_done(Con{l, Answers(rest, m, Sv.Server{st, rev, qs})})) -> @+s2: K.Yes(Sp.Replies.are_small(Answers(rest, m, Sv.Server{st, rev, qs}))) -> {Module(Answers(rest, m, Sv.Server{st, rev, qs}), c2) == p : Sp.Bytes()}) ->
  {Module(Con{C.Turn.bytes(tn), Turn.rest(tn, rest, m)}, c) == p : Sp.Bytes()}:
  match tn:
    case Sv.Turn.halt{+r}:
      K.ff({Module(Con{Sv.Reply.put(r), Empties(rest)}, c) == p : Sp.Bytes()}, (%empties.done(rest, Sv.Reply.put(r), g) : K.Yes(_); done))
    case Sv.Turn.do{+r, Sv.Server{+st, +rev, +qs}}:
      (e1, x) = g
      (h2, z2) = x
      +t1 = Is.Host.pieces(Sp.Reply.pieces(Sv.Reply.put(r)), c)
      ih(st, rev, qs, t1, Sv.Reply.put(r), (%e : {Is.Host.join(Is.Host.patches(qs, t1)) == _ : Sp.Bytes()}; %e1 : {Is.Host.join(Is.Host.patches(qs, t1)) == Is.Host.join(_) : Sp.Bytes()}; {==}), h2, z2, done, small)

# FACT: when all patches together make the module p, a client that has got a last part has p.
# l: the last reply so far
def after.good(qs: List.of(), t: Nat, +st: En.Engine, +rev: U32, +ps: P.Patches(), +c: P.Pieces(), +l: Sp.Bytes(), +p: Sp.Bytes(), +e: {Is.Host.join(Is.Host.patches(ps, c)) == p : Sp.Bytes()}, +h: P.All.sized(ps), +z: K.Yes(Bool.or(Bool.not(Sp.Reply.is_last(l)), C.None.left(ps))),
  +once: K.No(Sp.Requests.have_compile(qs)), +done: K.Yes(Sp.Replies.are_done(Con{l, Answers(qs, t, Sv.Server{st, rev, ps})})), +small: K.Yes(Sp.Replies.are_small(Answers(qs, t, Sv.Server{st, rev, ps})))) ->
  {Module(Answers(qs, t, Sv.Server{st, rev, ps}), c) == p : Sp.Bytes()}:
  match qs t:
    case Nil{} _:
      match ps:
        case Nil{}:
          e
        case Con{_, +rest2}:
          K.ff({Is.Host.join(c) == p : Sp.Bytes()}, (%done : K.Yes(Bool.or(Bool.not(_), False{})); z : K.Yes(Bool.or(Bool.not(Sp.Reply.is_last(l)), False{}))))
    case Con{+q, +rest} 0n:
      K.ff({Module(Answers(qs, 0n, Sv.Server{st, rev, ps}), c) == p : Sp.Bytes()},
        (%empties.done(rest, Nil{}, {==}) : K.Yes(_); (%answers.none(q, rest, Sv.Server{st, rev, ps}) : K.Yes(Sp.Replies.are_done(Con{l, _})); done) : K.Yes(Sp.Replies.are_done(Con{l, Con{Nil{}, Empties(rest)}}))))
    case Con{+q, +rest} 1n++m:
      +sv = {Sv.Server{st, rev, ps} : Sv.Server}
      +k = Sv.Cmd.read(q)
      +tn = Sv.Server.step(sv, k)
      +t2 = C.Turn.bytes(tn)
      +t1 = Turn.rest(tn, rest, m)
      +a = {answers.step(q, rest, m, sv) : {Answers(qs, 1n+m, sv) == Con{t2, t1} : List.of()}}
      +d = {(%a : K.Yes(Sp.Replies.are_done(Con{l, _})); done) : K.Yes(Sp.Replies.are_done(Con{l, Con{t2, t1}}))}
      +s = {(%a : K.Yes(Sp.Replies.are_small(_)); small) : K.Yes(Sp.Replies.are_small(Con{t2, t1}))}
      +f = Nt.Nat.fits(List.length(&2, Word(8n), t2))
      +r = Sp.Replies.are_small(t1)
      %Equal.sym(List.of(), Answers(qs, 1n+m, sv), Con{t2, t1}, a) : {Module(_, c) == p : Sp.Bytes()}
      turn.good(tn, rest, m, ps, c, p, e, C.step.goes(k, st, rev, ps, c, h, K.or.l(Sp.Cmd.is_compile(k), Sp.Requests.have_compile(rest), once), K.and.l(f, r, s)), d, K.and.r(f, r, s),
        st2 => rev2 => qs2 => c2 => l2 => e2 => h2 => z2 => d2 => s2 => after.good(rest, m, st2, rev2, qs2, c2, l2, p, e2, h2, z2, K.or.r(Sp.Cmd.is_compile(k), Sp.Requests.have_compile(rest), once), d2, s2))

# whether there is a request
def some(qs: List.of()) -> Bool:
  match qs:
    case Nil{}:
      False{}
    case Con{_, _}:
      True{}

# FACT: when there are more requests, the last reply is one of theirs
def done.tail(qs: List.of(), t: Nat, +sv: Sv.Server, +l: Sp.Bytes(), h: K.Yes(some(qs)), d: K.Yes(Sp.Replies.are_done(Con{l, Answers(qs, t, sv)}))) -> K.Yes(Sp.Replies.are_done(Answers(qs, t, sv))):
  match qs t:
    case Nil{} _:
      K.ff(K.Yes(Sp.Replies.are_done(qs)), h)
    case Con{+q, +rest} 0n:
      %Equal.sym(List.of(), Answers(qs, 0n, sv), Con{Nil{}, Empties(rest)}, answers.none(q, rest, sv)) : K.Yes(Sp.Replies.are_done(_))
      (%answers.none(q, rest, sv) : K.Yes(Sp.Replies.are_done(Con{l, _})); d)
    case Con{+q, +rest} 1n++m:
      +tn = Sv.Server.step(sv, Sv.Cmd.read(q))
      %Equal.sym(List.of(), Answers(qs, 1n+m, sv), Con{C.Turn.bytes(tn), Turn.rest(tn, rest, m)}, answers.step(q, rest, m, sv)) : K.Yes(Sp.Replies.are_done(_))
      (%answers.step(q, rest, m, sv) : K.Yes(Sp.Replies.are_done(Con{l, _})); d)

def read.compile() -> {Sv.Cmd.read(Sp.Compile()) == Sv.Cmd.compile{} : Sv.Cmd}:
  {==}

# the replies to C and to what comes after it
def compile.step(+after: List.of(), +m: Nat, +st: En.Engine, +rev: U32, +ps: P.Patches()) ->
  {Answers(Con{Sp.Compile(), after}, 1n+m, Sv.Server{st, rev, ps}) == Con{C.Turn.bytes(Sv.Server.compiled(En.Engine.compile(st), ps, rev)), Turn.rest(Sv.Server.compiled(En.Engine.compile(st), ps, rev), after, m)} : List.of()}:
  +t1: Sv.Server = Sv.Server{st, rev, ps}
  %read.compile() : {Answers(Con{Sp.Compile(), after}, 1n+m, t1) == Con{C.Turn.bytes(Sv.Server.step(t1, _)), Turn.rest(Sv.Server.step(t1, _), after, m)} : List.of()}
  answers.step(Sp.Compile(), after, m, t1)
