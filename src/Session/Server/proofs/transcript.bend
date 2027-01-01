# Replies to a finite request list. The first answer is the actual
# reply of step, including on the last turn.

import Base
import ../../../Shared/queue.bend as Qu
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/bools.bend as Bo
import ../core.bend as Sc
import ../contract.bend as G

def Yes(b: Bool) -> Data: {b == True{} : Bool}

def List.of() -> Data: List<&2, G.Bytes()>

def Turn.bytes(~E: Data, ~P: Data, ~M: Data, ~put_m: M -> G.Bytes() -> G.Bytes(), t: Sc.Turn<E, P, M>) -> G.Bytes():
  match t:
    case Sc.Turn.halt{r}:
      Sc.Reply.put(~M, ~put_m, r)
    case Sc.Turn.do{r, _}:
      Sc.Reply.put(~M, ~put_m, r)

def Empties(qs: List.of()) -> List.of():
  match qs:
    case Nil{}: Nil{}
    case Con{_, rest}: G.Live.replies(rest, Sc.End{})

def Answers(~E: Data, ~P: Data, ~M: Data, ~put_m: M -> G.Bytes() -> G.Bytes(),
  ~step: Sc.Server<E, P> -> Sc.Cmd -> Sc.Turn<E, P, M>,
  qs: List.of(), t: Nat, sv: Sc.Server<E, P>) -> List.of():
  match qs:
    case Nil{}: Nil{}
    case Con{q, rest}: G.Live.replies(rest, Sc.Live.run(~E, ~P, ~M, ~put_m, ~step, t, sv, q))

def Turn.rest(~E: Data, ~P: Data, ~M: Data, ~put_m: M -> G.Bytes() -> G.Bytes(),
  ~step: Sc.Server<E, P> -> Sc.Cmd -> Sc.Turn<E, P, M>,
  tn: Sc.Turn<E, P, M>, qs: List.of(), m: Nat) -> List.of():
  match tn:
    case Sc.Turn.halt{_}: Empties(qs)
    case Sc.Turn.do{_, sv}: Answers(~E, ~P, ~M, ~put_m, ~step, qs, m, sv)

def Then(~E: Data, ~P: Data, ~M: Data, ~put_m: M -> G.Bytes() -> G.Bytes(),
  ~step: Sc.Server<E, P> -> Sc.Cmd -> Sc.Turn<E, P, M>,
  tn: Sc.Turn<E, P, M>, m: Nat) -> Sc.Live:
  Sc.Turn.session(~E, ~P, ~M, ~put_m, ~Sc.Live, ~(r => k => Sc.Do{r, k}), ~Sc.End{}, tn, x => q => Sc.Server.session(~E, ~P, ~M, ~put_m, ~step, ~Sc.Live, ~(r => k => Sc.Do{r, k}), ~Sc.End{}, m, x, q))

def do.is(~E: Data, ~P: Data, ~M: Data, ~put_m: M -> G.Bytes() -> G.Bytes(),
  ~step: Sc.Server<E, P> -> Sc.Cmd -> Sc.Turn<E, P, M>,
  qs: List.of(), +m: Nat, +r: Sc.Reply<M>, +sv: Sc.Server<E, P>) -> {G.Live.replies(qs, Then(~E, ~P, ~M, ~put_m, ~step, Sc.Turn.do{r, sv}, m)) == Con{Sc.Reply.put(~M, ~put_m, r), Answers(~E, ~P, ~M, ~put_m, ~step, qs, m, sv)} : List.of()}:
  match qs:
    case Nil{}: {==}
    case Con{+q, +rest}: {==}

def halt.is(~E: Data, ~P: Data, ~M: Data, ~put_m: M -> G.Bytes() -> G.Bytes(),
  ~step: Sc.Server<E, P> -> Sc.Cmd -> Sc.Turn<E, P, M>,
  qs: List.of(), +m: Nat, +r: Sc.Reply<M>) -> {G.Live.replies(qs, Then(~E, ~P, ~M, ~put_m, ~step, Sc.Turn.halt{r}, m)) == Con{Sc.Reply.put(~M, ~put_m, r), Empties(qs)} : List.of()}:
  match qs:
    case Nil{}: {==}
    case Con{+q, +rest}: {==}

def turn.is(~E: Data, ~P: Data, ~M: Data, ~put_m: M -> G.Bytes() -> G.Bytes(),
  ~step: Sc.Server<E, P> -> Sc.Cmd -> Sc.Turn<E, P, M>,
  tn: Sc.Turn<E, P, M>, +qs: List.of(), +m: Nat) -> {G.Live.replies(qs, Then(~E, ~P, ~M, ~put_m, ~step, tn, m)) == Con{Turn.bytes(~E, ~P, ~M, ~put_m, tn), Turn.rest(~E, ~P, ~M, ~put_m, ~step, tn, qs, m)} : List.of()}:
  match tn:
    case Sc.Turn.halt{+r}: halt.is(~E, ~P, ~M, ~put_m, ~step, qs, m, r)
    case Sc.Turn.do{+r, +sv}: do.is(~E, ~P, ~M, ~put_m, ~step, qs, m, r, sv)

def answers.step(~E: Data, ~P: Data, ~M: Data, ~put_m: M -> G.Bytes() -> G.Bytes(),
  ~step: Sc.Server<E, P> -> Sc.Cmd -> Sc.Turn<E, P, M>,
  +q: G.Bytes(), +rest: List.of(), +m: Nat, +sv: Sc.Server<E, P>) -> {Answers(~E, ~P, ~M, ~put_m, ~step, Con{q, rest}, 1n+m, sv) == Con{Turn.bytes(~E, ~P, ~M, ~put_m, step(sv, Sc.Cmd.read(q))), Turn.rest(~E, ~P, ~M, ~put_m, ~step, step(sv, Sc.Cmd.read(q)), rest, m)} : List.of()}:
  turn.is(~E, ~P, ~M, ~put_m, ~step, step(sv, Sc.Cmd.read(q)), rest, m)

def answers.none(~E: Data, ~P: Data, ~M: Data, ~put_m: M -> G.Bytes() -> G.Bytes(),
  ~step: Sc.Server<E, P> -> Sc.Cmd -> Sc.Turn<E, P, M>,
  +q: G.Bytes(), rest: List.of(), +sv: Sc.Server<E, P>) -> {Answers(~E, ~P, ~M, ~put_m, ~step, Con{q, rest}, 0n, sv) == Con{Nil{}, Empties(rest)} : List.of()}:
  match rest:
    case Nil{}: {==}
    case Con{_, _}: {==}

def some(qs: List.of()) -> Bool:
  match qs:
    case Nil{}: False{}
    case Con{_, _}: True{}

def read.compile() -> {Sc.Cmd.read(G.Compile()) == Sc.Cmd.compile{} : Sc.Cmd}:
  {==}

def read.next() -> {Sc.Cmd.read(G.Next()) == Sc.Cmd.next{} : Sc.Cmd}:
  {==}

def Turn.server(-E: Data, -P: Data, -M: Data, t: Sc.Turn<E, P, M>, sv: Sc.Server<E, P>) -> Sc.Server<E, P>:
  match t:
    case Sc.Turn.halt{_}: sv
    case Sc.Turn.do{_, next}: next

def Run(~E: Data, ~P: Data, ~M: Data, ~step: Sc.Server<E, P> -> Sc.Cmd -> Sc.Turn<E, P, M>, qs: List.of(), +sv: Sc.Server<E, P>) -> Sc.Server<E, P>:
  match qs:
    case Nil{}: sv
    case Con{q, rest}: Run(~E, ~P, ~M, ~step, rest, Turn.server(E, P, M, step(sv, Sc.Cmd.read(q)), sv))

def Goes.on(-E: Data, -P: Data, -M: Data, t: Sc.Turn<E, P, M>) -> Bool:
  match t:
    case Sc.Turn.halt{_}: False{}
    case Sc.Turn.do{_, _}: True{}

def rest.on(~E: Data, ~P: Data, ~M: Data, ~put_m: M -> G.Bytes() -> G.Bytes(),
  ~step: Sc.Server<E, P> -> Sc.Cmd -> Sc.Turn<E, P, M>,
  t: Sc.Turn<E, P, M>, +qs: List.of(), +m: Nat, +sv: Sc.Server<E, P>, on: Yes(Goes.on(E, P, M, t))) -> {Turn.rest(~E, ~P, ~M, ~put_m, ~step, t, qs, m) == Answers(~E, ~P, ~M, ~put_m, ~step, qs, m, Turn.server(E, P, M, t, sv)) : List.of()}:
  match t:
    case Sc.Turn.halt{+r}: K.ff({Turn.rest(~E, ~P, ~M, ~put_m, ~step, Sc.Turn.halt{r}, qs, m) == Answers(~E, ~P, ~M, ~put_m, ~step, qs, m, Turn.server(E, P, M, Sc.Turn.halt{r}, sv)) : List.of()}, on)
    case Sc.Turn.do{_, _}: {==}

def Len(qs: List.of()) -> Nat: List.length(&2, G.Bytes(), qs)

def done.con(~E: Data, ~P: Data, ~M: Data, ~put_m: M -> G.Bytes() -> G.Bytes(),
  ~step: Sc.Server<E, P> -> Sc.Cmd -> Sc.Turn<E, P, M>,
  qs: List.of(), t: Nat, +sv: Sc.Server<E, P>, +l: G.Bytes(), h: {some(qs) == True{} : Bool}, d: Yes(G.Replies.are_done(Answers(~E, ~P, ~M, ~put_m, ~step, qs, t, sv)))) -> Yes(G.Replies.are_done(Con{l, Answers(~E, ~P, ~M, ~put_m, ~step, qs, t, sv)})):
  match qs t:
    case Nil{} _: K.ff(Yes(G.Reply.is_last(l)), h)
    case Con{+q, +rest} 0n:
      %Equal.sym(List.of(), Answers(~E, ~P, ~M, ~put_m, ~step, Con{q, rest}, 0n, sv), Con{Nil{}, Empties(rest)}, answers.none(~E, ~P, ~M, ~put_m, ~step, q, rest, sv)) : Yes(G.Replies.are_done(Con{l, _}))
      (%answers.none(~E, ~P, ~M, ~put_m, ~step, q, rest, sv) : Yes(G.Replies.are_done(_)); d)
    case Con{+q, +rest} 1n++m:
      +tn = step(sv, Sc.Cmd.read(q))
      %Equal.sym(List.of(), Answers(~E, ~P, ~M, ~put_m, ~step, Con{q, rest}, 1n+m, sv), Con{Turn.bytes(~E, ~P, ~M, ~put_m, tn), Turn.rest(~E, ~P, ~M, ~put_m, ~step, tn, rest, m)}, answers.step(~E, ~P, ~M, ~put_m, ~step, q, rest, m, sv)) : Yes(G.Replies.are_done(Con{l, _}))
      (%answers.step(~E, ~P, ~M, ~put_m, ~step, q, rest, m, sv) : Yes(G.Replies.are_done(_)); d)

def some.app(xs: List.of(), +qs: List.of(), h: {some(qs) == True{} : Bool}) -> {some(List.append(&2, G.Bytes(), xs, qs)) == True{} : Bool}:
  match xs:
    case Nil{}: h
    case Con{_, _}: {==}

def run.done(~E: Data, ~P: Data, ~M: Data, ~put_m: M -> G.Bytes() -> G.Bytes(),
  ~step: Sc.Server<E, P> -> Sc.Cmd -> Sc.Turn<E, P, M>,
  ~keeps: @sv: Sc.Server<E, P> -> @c: Sc.Cmd -> {G.Cmd.is_halt(c) == False{} : Bool} -> Yes(Goes.on(E, P, M, step(sv, c))),
  xs: List.of(), +qs: List.of(), +t: Nat, +sv: Sc.Server<E, P>, +more: {some(qs) == True{} : Bool}, +on: {G.Requests.have_halt(xs) == False{} : Bool}, d: Yes(G.Replies.are_done(Answers(~E, ~P, ~M, ~put_m, ~step, qs, Nat.add(Len(qs), t), Run(~E, ~P, ~M, ~step, xs, sv))))) ->
  Yes(G.Replies.are_done(Answers(~E, ~P, ~M, ~put_m, ~step, List.append(&2, G.Bytes(), xs, qs), Nat.add(Len(List.append(&2, G.Bytes(), xs, qs)), t), sv))):
  match xs:
    case Nil{}: d
    case Con{+q, +rest}:
      +k = Sc.Cmd.read(q)
      +tn = step(sv, k)
      +ys = List.append(&2, G.Bytes(), rest, qs)
      +m = Nat.add(Len(ys), t)
      %Equal.sym(List.of(), Answers(~E, ~P, ~M, ~put_m, ~step, Con{q, ys}, 1n+m, sv), Con{Turn.bytes(~E, ~P, ~M, ~put_m, tn), Turn.rest(~E, ~P, ~M, ~put_m, ~step, tn, ys, m)}, answers.step(~E, ~P, ~M, ~put_m, ~step, q, ys, m, sv)) : Yes(G.Replies.are_done(_))
      %Equal.sym(List.of(), Turn.rest(~E, ~P, ~M, ~put_m, ~step, tn, ys, m), Answers(~E, ~P, ~M, ~put_m, ~step, ys, m, Turn.server(E, P, M, tn, sv)), rest.on(~E, ~P, ~M, ~put_m, ~step, tn, ys, m, sv, keeps(sv, k, Bo.or.f.l(G.Cmd.is_halt(k), G.Requests.have_halt(rest), on)))) : Yes(G.Replies.are_done(Con{Turn.bytes(~E, ~P, ~M, ~put_m, tn), _}))
      done.con(~E, ~P, ~M, ~put_m, ~step, ys, m, Turn.server(E, P, M, tn, sv), Turn.bytes(~E, ~P, ~M, ~put_m, tn), some.app(rest, qs, more), run.done(~E, ~P, ~M, ~put_m, ~step, ~keeps, rest, qs, t, Turn.server(E, P, M, tn, sv), more, Bo.or.f.r(G.Cmd.is_halt(k), G.Requests.have_halt(rest), on), d))
