# The compile server: a module has a last part
# ============================================
#
# The proof for any target is finish.bend. This is what it asks of the WASM server.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Incremental/Engine/impl.bend as En
import ../impl.bend as Sv
import ../core.bend as Sc
import ../spec.bend as Sp
import ./parts.bend as P
import ./client.bend as C
import ./after.bend as A
import ../contract.bend as G
import ../../../Compiler/Build/impl.bend as Bd
import ./transcript.bend as T
import ./finish.bend as F
import ./drain.bend as D
import ../../../Shared/queue.bend as Qu

def Yes(b: Bool) -> Data: {b == True{} : Bool}

# Requests without a halt
# -----------------------

def Turn.server(t: Sc.Turn<En.Engine, Lk.Patch, Sv.Made>, sv: Sc.Server<En.Engine, Lk.Patch>) -> Sc.Server<En.Engine, Lk.Patch>:
  match t:
    case Sc.Turn.halt{_}: sv
    case Sc.Turn.do{_, next}: next

# the server after the requests qs
def Run(qs: A.List.of(), +sv: Sc.Server<En.Engine, Lk.Patch>) -> Sc.Server<En.Engine, Lk.Patch>:
  match qs:
    case Nil{}: sv
    case Con{q, rest}: Run(rest, Turn.server(Sv.Server.step(sv, Sv.Cmd.read(q)), sv))

def Goes.on(t: Sc.Turn<En.Engine, Lk.Patch, Sv.Made>) -> Bool:
  T.Goes.on(En.Engine, Lk.Patch, Sv.Made, t)

def compiled.on(c: En.Compiled, +ps: P.Pending(), +rev: U32) -> Yes(Goes.on(Sv.Server.compiled(c, ps, rev))):
  match c:
    case En.Compiled{+qs, +st, _}:
      F.cut.on(~En.Engine, ~Lk.Patch, ~Sv.Made, ~Lk.Patch.put, Sv.Patches.cut(Sv.Patches.enqueue(ps, qs), Sv.Reply.room(), Nil{}), st, rev)

# FACT: only a halt ends the session
def step.on(sv: Sc.Server<En.Engine, Lk.Patch>, c: Sc.Cmd, no: {G.Cmd.is_halt(c) == False{} : Bool}) -> Yes(Goes.on(Sv.Server.step(sv, c))):
  F.step.on(~En.Engine, ~Lk.Patch, ~Sv.Made, ~(ds0 => s => En.Engine.load(ds0, s)), ~(es0 => s => En.Engine.edit(es0, s)), ~Sv.Compile.turn,
    ~(s => sd => k => En.Engine.log(s, sd, k)), ~(s => Sv.Engine.made(s)), ~Lk.Patch.room, ~Lk.Patch.put,
    st => +ps => +rev => compiled.on(En.Engine.compile(st), ps, rev), sv, c, no)

# the replies after a turn that goes on
def rest.on(t: Sc.Turn<En.Engine, Lk.Patch, Sv.Made>, +qs: A.List.of(), +m: Nat, +sv: Sc.Server<En.Engine, Lk.Patch>, on: Yes(Goes.on(t))) -> {A.Turn.rest(t, qs, m) == A.Answers(qs, m, Turn.server(t, sv)) : A.List.of()}:
  match t:
    case Sc.Turn.halt{+r}: K.ff({A.Turn.rest(Sc.Turn.halt{r}, qs, m) == A.Answers(qs, m, Turn.server(Sc.Turn.halt{r}, sv)) : A.List.of()}, on)
    case Sc.Turn.do{_, _}: {==}

def Len(qs: A.List.of()) -> Nat: List.length(&2, Sp.Bytes(), qs)

def some.app(xs: A.List.of(), +qs: A.List.of(), h: {A.some(qs) == True{} : Bool}) -> {A.some(List.append(&2, Sp.Bytes(), xs, qs)) == True{} : Bool}:
  match xs:
    case Nil{}: h
    case Con{_, _}: {==}

# FACT: a server that takes more requests answers these the same
def more.if(t: Sc.Turn<En.Engine, Lk.Patch, Sv.Made>, +qs: A.List.of(), +a: Nat, +b: Nat, go: @+sv: Sc.Server<En.Engine, Lk.Patch> -> {A.Answers(qs, a, sv) == A.Answers(qs, b, sv) : A.List.of()}) -> {A.Turn.rest(t, qs, a) == A.Turn.rest(t, qs, b) : A.List.of()}:
  match t:
    case Sc.Turn.halt{_}: {==}
    case Sc.Turn.do{_, +sv}: go(sv)

def more.same(qs: A.List.of(), +t: Nat, +u: Nat, +sv: Sc.Server<En.Engine, Lk.Patch>) -> {A.Answers(qs, Nat.add(Len(qs), t), sv) == A.Answers(qs, Nat.add(Len(qs), u), sv) : A.List.of()}:
  match qs:
    case Nil{}: {==}
    case Con{+q, +rest}:
      +tn = Sv.Server.step(sv, Sv.Cmd.read(q))
      +a = Nat.add(Len(rest), t)
      +b = Nat.add(Len(rest), u)
      %Equal.sym(A.List.of(), A.Answers(Con{q, rest}, 1n+a, sv), Con{C.Turn.bytes(tn), A.Turn.rest(tn, rest, a)}, A.answers.step(q, rest, a, sv)) : {_ == A.Answers(Con{q, rest}, 1n+b, sv) : A.List.of()}
      %Equal.sym(A.List.of(), A.Answers(Con{q, rest}, 1n+b, sv), Con{C.Turn.bytes(tn), A.Turn.rest(tn, rest, b)}, A.answers.step(q, rest, b, sv)) : {Con{C.Turn.bytes(tn), A.Turn.rest(tn, rest, a)} == _ : A.List.of()}
      Equal.cong(A.List.of(), A.List.of(), x => Con{C.Turn.bytes(tn), x}, A.Turn.rest(tn, rest, a), A.Turn.rest(tn, rest, b), more.if(tn, rest, a, b, sw => more.same(rest, t, u, sw)))

# What the shared proof asks of the server
# ----------------------------------------

def Compiled.patches(c: En.Compiled) -> P.Patches():
  match c:
    case En.Compiled{qs, _, _}: qs

def Compiled.engine(c: En.Compiled) -> En.Engine:
  match c:
    case En.Compiled{_, st, _}: st

def Engine.patches(st: En.Engine) -> P.Patches():
  Compiled.patches(En.Engine.compile(st))

def Engine.after(st: En.Engine) -> En.Engine:
  Compiled.engine(En.Engine.compile(st))

def compiled.is(c: En.Compiled, +ps: P.Pending(), +rev: U32) ->
  {Sv.Server.compiled(c, ps, rev) ==
    Sc.Server.compiled(~En.Engine, ~Lk.Patch, ~Sv.Made, ~Lk.Patch.room, ~Lk.Patch.put, Compiled.patches(c), Compiled.engine(c), ps, rev) : Sc.Turn<En.Engine, Lk.Patch, Sv.Made>}:
  match c:
    case En.Compiled{_, _, _}: {==}

def steps(m: Nat, +st: En.Engine, +rev: U32, +ps: Qu.Queue<Lk.Patch>) -> F.Steps(~En.Engine, ~Lk.Patch, ~Sv.Made, ~Sv.Server.step, ~Lk.Patch.room, ~Lk.Patch.put, m, st, rev, ps):
  match m:
    case 0n:
      Unit{}
    case 1n+k:
      ({==}, steps(k, st, rev, D.Cut.rest(Lk.Patch, Sc.Patches.cut(~Lk.Patch, ~Lk.Patch.room, ps, Sc.Reply.room(), Nil{}))))

def same() -> F.Same(~En.Engine, ~Lk.Patch, ~Sv.Made, ~Sv.Server.step, ~Lk.Patch.room, ~Lk.Patch.put, ~Engine.patches, ~Engine.after):
  +st => +rev => +ps => compiled.is(En.Engine.compile(st), ps, rev)

# FACT: a new server gives these replies. The words of its session are those of the law
def replies.is(qs: T.List.of(), +t: Nat, +o: Bd.Own, +n: Nat) ->
  {T.Answers(~En.Engine, ~Lk.Patch, ~Sv.Made, ~Sv.Made.put, ~Sv.Server.step, qs, t, Sv.Server.open(o, n)) == G.Server.replies(~(i => own => fuel => q => Sv.Live.run(i, Sv.Server.open(own, fuel), q)), t, o, n, qs) : T.List.of()}:
  match qs:
    case Nil{}: {==}
    case Con{_, _}: {==}

# FACT: a compile of a WASM server has a last part
def finishes() -> G.Client.finishes(~(i => own => fuel => q => Sv.Live.run(i, Sv.Server.open(own, fuel), q))):
  F.finishes(~En.Engine, ~Lk.Patch, ~Sv.Made, ~Sv.Made.put, ~Sv.Server.step, ~Lk.Patch.room, ~Lk.Patch.put, ~step.on,
    ~Engine.patches, ~Engine.after, ~Sv.Server.open, ~(i => own => fuel => q => Sv.Live.run(i, Sv.Server.open(own, fuel), q)), +m => +st => +rev => +ps => steps(m, st, rev, ps), same(), +qs => +t => +o => +n => replies.is(qs, t, o, n))
