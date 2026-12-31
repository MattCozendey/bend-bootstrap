# The loop of the coordinator, and the session of the pair
# ========================================================

import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/proofs/kit.bend as K
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../Model/host.bend as H
import ../Model/bind.bend as Bi
import ../control.bend as C
import ../instances.bend as I
import ../link.bend as L
import ../nest.bend as N
import ../read.bend as Rd
import ../role.bend as Ro
import ../top.bend as To
import ./link/message.bend as Me
import ./top_text.bend as X
import ./top_mem.bend as M
import ./top_heap.bend as He
import ./top_facts.bend as Fa
import ./top_flags.bend as F
import ./top_tells.bend as Te
import ./top_moves.bend as Mo
import ./top_packet.bend as Pa
import ./top_heard.bend as Hd
import ./top_host.bend as Ho
import ./top_loop.bend as Lo
import ./top_nest.bend as Ne
import ./top_rel.bend as Re
import ./top_go.bend as Go
import ./top_out.bend as Ou
import ./top_sim.bend as Si
import ./top_turn.bend as Tu
import ./top_help.bend as Hp
import ./top_main.bend as Ma
import ./top_one.bend as On
import ./top_pick.bend as Pi

# A message without a request leaves nothing asked
# ------------------------------------------------

def Calm(x: Ro.Last, l: L.Link) -> Data:
  match x:
    case Ro.Last.ask{_}: Unit
    case _: {On.asked(l) == Nil{} : L.Us()}

def said.calm(q: Maybe<&2, L.Body>, on: Maybe<&2, L.Us()>, +l: L.Link, e: {On.asked(l) == L.Body.name(q) : L.Us()}) -> Calm(L.Last.of(q, on), l):
  match q on:
    case Some{L.Body{_, _}} _: Unit{}
    case None{} Some{_}: e
    case None{} None{}: e

def ask.said(l: L.Link) -> {On.asked(L.Link.ask_said(l)) == L.Body.name(L.Link.ask(l)) : L.Us()}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def OutCalm(o: L.Out) -> Data:
  match o:
    case L.Out{+l, Ro.Tell{_, _, last}}: Calm(last, l)

def end.calm(x: L.Said, y: L.Rest) -> OutCalm(L.Said.end(x, y)):
  match x y:
    case L.Said{_, _} L.Rest{+l, on}: said.calm(L.Link.ask(l), on, L.Link.ask_said(l), ask.said(l))

def line.calm(x: L.Line, +is_last: Bool) -> OutCalm(L.Line.out(x, is_last)):
  match x:
    case L.Line{+l, +rev, _, _}:
      end.calm(L.Puts.tell(rev, L.Said{Nil{}, Nil{}}), L.Rest.all(L.Link.rest(L.Link.main(l), l, is_last), Bool.not(L.News.is_some(L.Side.news(L.Link.side(l, L.Who.out{}))))))

def out.calm(+l: L.Link) -> OutCalm(L.Link.out_of(l, False{})):
  line.calm(L.Link.line(L.Who.out{}, L.Line.evict(L.Line{l, Nil{}, L.Link.cap(l), True{}}, L.Who.out{})), False{})

def gone.asked(l: L.Link) -> {On.asked(L.Link.with_gone(l, Nil{})) == On.asked(l) : L.Us()}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def calm.gone(x: Ro.Last, +l: L.Link, h: Calm(x, l)) -> Calm(x, L.Link.with_gone(l, Nil{})):
  match x:
    case Ro.Last.ask{_}: h
    case Ro.Last.go{}: Equal.trans(L.Us(), On.asked(L.Link.with_gone(l, Nil{})), On.asked(l), Nil{}, gone.asked(l), h)
    case Ro.Last.wait{_}: Equal.trans(L.Us(), On.asked(L.Link.with_gone(l, Nil{})), On.asked(l), Nil{}, gone.asked(l), h)

def left.calm(o: L.Out, y: Ne.Y, h: OutCalm(o)) -> Calm(Hd.Tell.last(Ne.Out.w(o)), Ne.link(Ne.left(o, y))):
  match o y:
    case L.Out{+l, Ro.Tell{_, _, +last}} Ne.Y{_, _, _, _, _, _, _, _}: calm.gone(last, l, h)

# The session after the message
# -----------------------------

# the pair y said w, and its user goes on
def Next(+f: Ho.Fix, +o: Oc.Outcome, +y: Ne.Y, +w: Ro.Tell, +rs: Si.Bytes(), +qs: Si.Bytes()) -> Data:
  Si.Ends(f, o, cs => n => X.heard(Some{w}, Ne.both(y, cs), rs, qs, row => rest => all => X.session(n, Ne.both(y, cs), row, rest, all)))

def rev.more(+q: T.Bytes(), +seen: Si.Bytes()) -> {List.append(&2, T.Bytes(), List.reverse(&2, T.Bytes(), seen), [q]) == List.reverse(&2, T.Bytes(), Con{q, seen}) : Si.Bytes()}:
  K.rev.app(T.Bytes(), seen, Nil{}, [q])

def read.is(y: Ne.Y, -cs: Si.Cs(), -a: Nat, -n: Nat) -> {N.Both.read(~I.X, ~I.X, Ne.both(y, cs), a, n) == Ro.Bytes.exact(N.Heap.get(~T.Bytes(), Ne.heap(y), U32.from_nat(a)), n) : Maybe<&2, T.Bytes()>}:
  match y:
    case Ne.Y{_, _, _, _, _, _, _, _}: {==}

def Get(-y: Ne.Y, -a: Nat, -n: Nat, -bs: T.Bytes()) -> Data:
  {Ro.Bytes.exact(N.Heap.get(~T.Bytes(), Ne.heap(y), U32.from_nat(a)), n) == Some{bs} : Maybe<&2, T.Bytes()>}

def read.at(+y: Ne.Y, -cs: Si.Cs(), +a: Nat, +n: Nat, +bs: T.Bytes(), e: Get(y, a, n, bs)) -> {N.Both.read(~I.X, ~I.X, Ne.both(y, cs), a, n) == Some{bs} : Maybe<&2, T.Bytes()>}:
  Equal.trans(Maybe<&2, T.Bytes()>, N.Both.read(~I.X, ~I.X, Ne.both(y, cs), a, n), Ro.Bytes.exact(N.Heap.get(~T.Bytes(), Ne.heap(y), U32.from_nat(a)), n), Some{bs}, read.is(y, cs, a, n), e)

def yield.is(f: Ho.Fix, -qs: Si.Bytes()) -> {Oc.Outcome.yield{qs} == Si.outcome(f, X.End{qs, Oc.Outcome.yield{Nil{}}}) : Oc.Outcome}:
  match f:
    case Ho.Fix{_, _, _, _}: {==}

# the session of y, when it says a request with the bytes bs
def quests(+y: Ne.Y, +cs: Si.Cs(), +a: Nat, +n: Nat, rs: Si.Bytes(), qs: Si.Bytes(), k: Nat) -> Si.ME():
  X.asked(N.Both.read(~I.X, ~I.X, Ne.both(y, cs), a, n), rs, qs, r => rest => all => X.session(k, Ne.both(y, cs), [Ro.Say.response{r}], rest, all))

# a step without a take
def answers(+y: Ne.Y, +q: T.Bytes(), +cs: Si.Cs(), +k: Nat, +rest: Si.Bytes(), +qs: Si.Bytes()) ->
  {X.session(1n+k, Ne.both(y, Con{Ne.choice(Nil{}, 0n), cs}), [Ro.Say.response{q}], rest, qs) == Si.after(k, Ne.said(Ne.answered(y, q), cs), rest, qs) : Si.ME()}:
  +p: X.P() = Ne.both(y, Con{Ne.choice(Nil{}, 0n), cs})
  +row: Ne.Row() = [Ro.Say.response{q}]
  Equal.cong(Ne.MP(), Si.ME(), z => Si.after(k, z, rest, qs), X.drive(p, row), Ne.said(Ne.answered(y, q), cs),
    K.trans3(Ne.MP(), X.drive(p, row), N.Both.say(~I.X, ~I.X, Fa.heard(p, row, 0n, cs), Nil{}, False{}), N.Both.say(~I.X, ~I.X, Ne.both(Ne.answered(y, q), cs), Nil{}, False{}), Ne.said(Ne.answered(y, q), cs),
      Ne.drive(y, row, Nil{}, 0n, cs), Equal.cong(X.P(), Ne.MP(), z => N.Both.say(~I.X, ~I.X, z, Nil{}, False{}), Fa.heard(p, row, 0n, cs), Ne.both(Ne.answered(y, q), cs), Ne.answered.is(y, q, Con{Ne.choice(Nil{}, 0n), cs}, cs)),
      Ne.say.is(Ne.answered(y, q), cs)))

def asked.if(rs: Si.Bytes(), +f: Ho.Fix, +o: Oc.Outcome, +y: Ne.Y, +a: Nat, +n: Nat, +bs: T.Bytes(), +seen: Si.Bytes(), +e: Get(y, a, n, bs), h: Si.Asked(f, o, y, bs, rs, seen)) ->
  Si.Ends(f, o, cs => k => quests(y, cs, a, n, rs, List.reverse(&2, T.Bytes(), seen), k)):
  match rs:
    case Nil{}:
      +qs: Si.Bytes() = List.append(&2, T.Bytes(), List.reverse(&2, T.Bytes(), seen), [bs])
      Tuple{Nil{}, Tuple{0n, Tuple{X.End{qs, Oc.Outcome.yield{Nil{}}}, Tuple{
        (%Equal.sym(Maybe<&2, T.Bytes()>, N.Both.read(~I.X, ~I.X, Ne.both(y, Nil{}), a, n), Some{bs}, read.at(y, Nil{}, a, n, bs, e)) :
          {X.asked(_, Nil{}, List.reverse(&2, T.Bytes(), seen), r => rest => all => X.session(0n, Ne.both(y, Nil{}), [Ro.Say.response{r}], rest, all)) == Some{X.End{qs, Oc.Outcome.yield{Nil{}}}} : Si.ME()}; {==}),
        K.trans3(Oc.Outcome, o, Oc.Outcome.yield{List.reverse(&2, T.Bytes(), Con{bs, seen})}, Oc.Outcome.yield{qs}, Si.outcome(f, X.End{qs, Oc.Outcome.yield{Nil{}}}), h,
          Equal.cong(Si.Bytes(), Oc.Outcome, z => Oc.Outcome.yield{z}, List.reverse(&2, T.Bytes(), Con{bs, seen}), qs, Equal.sym(Si.Bytes(), qs, List.reverse(&2, T.Bytes(), Con{bs, seen}), rev.more(bs, seen))), yield.is(f, qs))}}}}
    case Con{+q, +rest}:
      +all: Si.Bytes() = List.reverse(&2, T.Bytes(), Con{bs, seen})
      Si.ends.as(f, o, cs => k => Si.after(k, Ne.said(Ne.answered(y, q), cs), rest, all), cs => k => quests(y, cs, a, n, Con{q, rest}, List.reverse(&2, T.Bytes(), seen), k), h,
        cs => Con{Ne.choice(Nil{}, 0n), cs}, k => 1n+k,
        +cs => +k =>
          (+c2: Si.Cs() = Con{Ne.choice(Nil{}, 0n), cs};
           %Equal.sym(Maybe<&2, T.Bytes()>, N.Both.read(~I.X, ~I.X, Ne.both(y, c2), a, n), Some{bs}, read.at(y, c2, a, n, bs, e)) :
             {X.asked(_, Con{q, rest}, List.reverse(&2, T.Bytes(), seen), r => rest => all => X.session(1n+k, Ne.both(y, c2), [Ro.Say.response{r}], rest, all)) == Si.after(k, Ne.said(Ne.answered(y, q), cs), rest, all) : Si.ME()};
           %Equal.sym(Si.Bytes(), List.append(&2, T.Bytes(), List.reverse(&2, T.Bytes(), seen), [bs]), all, rev.more(bs, seen)) : {X.session(1n+k, Ne.both(y, c2), [Ro.Say.response{q}], rest, _) == Si.after(k, Ne.said(Ne.answered(y, q), cs), rest, all) : Si.ME()};
           answers(y, q, cs, k, rest, all)))

# a step after an empty row
def hears(+y: Ne.Y, +ts: List<&2, N.Take>, +j: Nat, +cs: Si.Cs(), +k: Nat, +rs: Si.Bytes(), +qs: Si.Bytes()) ->
  {X.session(1n+k, Ne.both(y, Con{Ne.choice(ts, j), cs}), Nil{}, rs, qs) == Si.after(k, Ne.takes(ts, Ne.both(Ne.quiet(y, j), cs), Ne.says()), rs, qs) : Si.ME()}:
  +c2: Si.Cs() = Con{Ne.choice(ts, j), cs}
  +p: X.P() = Ne.both(y, c2)
  Equal.cong(Ne.MP(), Si.ME(), z => Si.after(k, z, rs, qs), X.drive(p, Nil{}), Ne.takes(ts, Ne.both(Ne.quiet(y, j), cs), Ne.says()),
    Equal.trans(Ne.MP(), X.drive(p, Nil{}), Ne.takes(ts, Fa.heard(p, Nil{}, j, cs), Ne.says()), Ne.takes(ts, Ne.both(Ne.quiet(y, j), cs), Ne.says()), Ne.drive(y, Nil{}, ts, j, cs),
      Equal.cong(X.P(), Ne.MP(), z => Ne.takes(ts, z, Ne.says()), Fa.heard(p, Nil{}, j, cs), Ne.both(Ne.quiet(y, j), cs), Ne.quiet.is(y, j, c2, cs))))

def turn.hears(+f: Ho.Fix, +o: Oc.Outcome, +y: Ne.Y, +rs: Si.Bytes(), +qs: Si.Bytes(), h: On.Turn(f, o, y, rs, qs)) -> Si.Hears(f, o, y, Nil{}, rs, qs):
  match h:
    case Tuple{+j, Tuple{+ts, more}}:
      Si.ends.as(f, o, cs => k => Si.after(k, Ne.takes(ts, Ne.both(Ne.quiet(y, j), cs), Ne.says()), rs, qs), cs => k => X.session(k, Ne.both(y, cs), Nil{}, rs, qs), more, cs => Con{Ne.choice(ts, j), cs}, k => 1n+k,
        +cs => +k => hears(y, ts, j, cs, k, rs, qs))

# the pair speaks, and a number is left
def next.says(+f: Ho.Fix, +o: Oc.Outcome, +y: Ne.Y, +rs: Si.Bytes(), +qs: Si.Bytes(), +e: {Ne.full(y) == False{} : Bool}, h: Next(f, o, Ne.spoke(y), Ne.Out.w(Ne.out(y)), rs, qs)) -> Si.Says(f, o, y, rs, qs):
  +w: Ro.Tell = Ne.Out.w(Ne.out(y))
  Si.ends.as(f, o, cs => n => X.heard(Some{w}, Ne.both(Ne.spoke(y), cs), rs, qs, row => rest => all => X.session(n, Ne.both(Ne.spoke(y), cs), row, rest, all)), cs => n => Si.after(n, Ne.said(y, cs), rs, qs), h, cs => cs, n => n,
    +cs => +n =>
      (+p: X.P() = Ne.both(Ne.spoke(y), cs);
       %Equal.sym(Bool, Ne.full(y), False{}, e) :
         {Si.after(n, Some{Bool.pick(H.Pulse<X.P()>, _, H.Pulse.end{p, Oc.Outcome.out_of_memory{}}, H.Pulse.reply{p, Ro.Tell.bytes(w)})}, rs, qs) == X.heard(Some{w}, p, rs, qs, row => rest => all => X.session(n, p, row, rest, all)) : Si.ME()};
       Equal.cong(Maybe<&2, Ro.Tell>, Si.ME(), z => X.heard(z, p, rs, qs, row => rest => all => X.session(n, p, row, rest, all)), Rd.Tell.read(Ro.Tell.bytes(w)), Some{w}, Me.tell.back(w))))

# and when no number is left
def full.is(f: Ho.Fix, r: Ho.Run) -> {Lo.old(f, Lo.Run.seen(r)) == Si.outcome(f, X.End{Si.qs(r), Oc.Outcome.out_of_memory{}}) : Oc.Outcome}:
  match f:
    case Ho.Fix{_, _, _, _}: {==}

def full.says(+f: Ho.Fix, +r: Ho.Run, -o: Oc.Outcome, +y: Ne.Y, e: {Ne.full(y) == True{} : Bool}, h: {o == Lo.old(f, Lo.Run.seen(r)) : Oc.Outcome}) -> Si.Says(f, o, y, Si.Run.rs(r), Si.qs(r)):
  +p: X.P() = Ne.both(Ne.spoke(y), Nil{})
  Tuple{Nil{}, Tuple{0n, Tuple{X.End{Si.qs(r), Oc.Outcome.out_of_memory{}}, Tuple{
    (%Equal.sym(Bool, Ne.full(y), True{}, e) :
      {Si.after(0n, Some{Bool.pick(H.Pulse<X.P()>, _, H.Pulse.end{p, Oc.Outcome.out_of_memory{}}, H.Pulse.reply{p, Ro.Tell.bytes(Ne.Out.w(Ne.out(y)))})}, Si.Run.rs(r), Si.qs(r)) == Some{X.End{Si.qs(r), Oc.Outcome.out_of_memory{}}} : Si.ME()}; {==}),
    Equal.trans(Oc.Outcome, o, Lo.old(f, Lo.Run.seen(r)), Si.outcome(f, X.End{Si.qs(r), Oc.Outcome.out_of_memory{}}), h, full.is(f, r))}}}}
