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
import ./top_exact.bend as Ex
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
import ./top_flat.bend as Fl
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

# the pair y goes on with the row
def Hears(+f: Ho.Fix, +v: Lo.Fin, +gg: Nat, +m: Nat, +y: Ne.Y, +row: Ne.Row(), +rs: Si.Bytes(), +qs: Si.Bytes()) -> Data:
  Si.Ends(f, v, gg, 1n, m, qs, cs => n => Si.session(n, Ne.both(y, cs), row, rs, qs), Unit)

# the pair y said w, and its user goes on
def Next(+f: Ho.Fix, +v: Lo.Fin, +gg: Nat, +m: Nat, +y: Ne.Y, +w: Ro.Tell, +rs: Si.Bytes(), +qs: Si.Bytes()) -> Data:
  Si.Ends(f, v, gg, 1n, m, qs, cs => n => Ex.heard(~X.P(), ~Si.rd, Some{w}, Ne.both(y, cs), rs, qs, row => rest => all => Si.session(n, Ne.both(y, cs), row, rest, all)), Unit)

# i choices after this one are at most m with it. Without an entry of the machines there is none
def Fit(fate: Si.Vs(), +i: Nat, +m: Nat) -> Data:
  match fate:
    case Nil{}: {i == 0n : Nat}
    case Con{_, _}: Si.NLe(1n+i, m)

def cs.nil(cs: Si.Cs(), +i: Nat, e: {i == 0n : Nat}, l: Si.NLe(Si.len(cs), i)) -> {cs == Nil{} : Si.Cs()}:
  match cs:
    case Nil{}: {==}
    case Con{+c, +rest}: K.ff({Con{c, rest} == Nil{} : Si.Cs()}, (%e : Si.NLe(1n+Si.len(rest), _); l))

# one step of the pair more
def is.more(r: Ex.Run, +f: Ho.Fix, +v: Lo.Fin, +gg: Nat, +n: Nat, h: Si.Is(r, f, v, gg, 2n, n)) -> Si.Is(r, f, v, gg, 1n, 1n+n):
  match r h:
    case Ex.Run.end{_, _} e: e
    case Ex.Run.short{_} Tuple{e, l}: Tuple{e, l}
    case Ex.Run.other{} no: no

# the fuel ends in the next step of the pair
def hears.cut(+f: Ho.Fix, +v: Lo.Fin, +gg: Nat, +m: Nat, +y: Ne.Y, +row: Ne.Row(), +rs: Si.Bytes(), +qs: Si.Bytes(), h: Si.Cut(v, gg, 2n, qs)) -> Hears(f, v, gg, m, y, row, rs, qs):
  match h:
    case Tuple{e, l}: Si.Alt.live{Tuple{Nil{}, Tuple{0n, M.P3{K.le.of_zero(m), Tuple{e, l}, Unit{}}}}}

# the step with a choice c, or without one
def hears.by(fate: Si.Vs(), +f: Ho.Fix, +v: Lo.Fin, +gg: Nat, +i: Nat, +m: Nat, +y: Ne.Y, +row: Ne.Row(), +rs: Si.Bytes(), +qs: Si.Bytes(), +c: N.Choice, +cs: Si.Cs(), +n: Nat, -next: Si.Cs() -> Ne.MP(), fit: Fit(fate, i, m), +l: Si.NLe(Si.len(cs), i), +r: Ex.Run, +er: {r == Si.after(n, next(cs), rs, qs) : Ex.Run},
  con: Unit -> {X.drive(Ne.both(y, Con{c, cs}), row) == next(cs) : Ne.MP()}, nil: {fate == Nil{} : Si.Vs()} -> {X.drive(Ne.both(y, Nil{}), row) == next(Nil{}) : Ne.MP()},
  h: Si.Is(r, f, v, gg, 2n, n)) -> Hears(f, v, gg, m, y, row, rs, qs):
  match fate:
    case Con{_, _}:
      Si.Alt.live{Tuple{Con{c, cs}, Tuple{1n+n, M.P3{K.le.trans(1n+Si.len(cs), 1n+i, m, l, fit),
        (%Equal.sym(Ne.MP(), X.drive(Ne.both(y, Con{c, cs}), row), next(cs), con(Unit{})) : Si.Is(Si.after(n, _, rs, qs), f, v, gg, 1n, 1n+n); %er : Si.Is(_, f, v, gg, 1n, 1n+n); is.more(r, f, v, gg, n, h)), Unit{}}}}}
    case Nil{}:
      +e: {cs == Nil{} : Si.Cs()} = cs.nil(cs, i, fit, l)
      Si.Alt.live{Tuple{Nil{}, Tuple{1n+n, M.P3{K.le.of_zero(m),
        (%Equal.sym(Ne.MP(), X.drive(Ne.both(y, Nil{}), row), next(Nil{}), nil({==})) : Si.Is(Si.after(n, _, rs, qs), f, v, gg, 1n, 1n+n);
         %e : Si.Is(Si.after(n, next(_), rs, qs), f, v, gg, 1n, 1n+n); %er : Si.Is(_, f, v, gg, 1n, 1n+n); is.more(r, f, v, gg, n, h)), Unit{}}}}}

# A request
# ---------

def rev.more(+q: T.Bytes(), +seen: Si.Bytes()) -> {List.append(&2, T.Bytes(), List.reverse(&2, T.Bytes(), seen), [q]) == List.reverse(&2, T.Bytes(), Con{q, seen}) : Si.Bytes()}:
  K.rev.app(T.Bytes(), seen, Nil{}, [q])

def yield.is(f: Ho.Fix, -qs: Si.Bytes()) -> {Lo.Fin{Oc.Outcome.yield{qs}, qs} == Si.ended(f, Oc.Outcome.yield{Nil{}}, qs) : Lo.Fin}:
  match f:
    case Ho.Fix{_, _, _, _}: {==}

# a step without a take, with a choice and without one
def answers.con(+y: Ne.Y, +q: T.Bytes(), +cs: Si.Cs()) -> {X.drive(Ne.both(y, Con{Ne.choice(Nil{}, 0n), cs}), [Ro.Say.response{q}]) == Ne.said(Ne.answered(y, q), cs) : Ne.MP()}:
  +p: X.P() = Ne.both(y, Con{Ne.choice(Nil{}, 0n), cs})
  +row: Ne.Row() = [Ro.Say.response{q}]
  K.trans3(Ne.MP(), X.drive(p, row), N.Both.say(~I.X, ~I.X, Fa.heard(p, row, 0n, cs), Nil{}, False{}), N.Both.say(~I.X, ~I.X, Ne.both(Ne.answered(y, q), cs), Nil{}, False{}), Ne.said(Ne.answered(y, q), cs),
    Ne.drive(y, row, Nil{}, 0n, cs), Equal.cong(X.P(), Ne.MP(), z => N.Both.say(~I.X, ~I.X, z, Nil{}, False{}), Fa.heard(p, row, 0n, cs), Ne.both(Ne.answered(y, q), cs), Ne.answered.is(y, q, Con{Ne.choice(Nil{}, 0n), cs}, cs)),
    Ne.say.is(Ne.answered(y, q), cs))

def answers.nil(+y: Ne.Y, +q: T.Bytes(), flat: Si.Flat(Ne.answered(y, q))) -> {X.drive(Ne.both(y, Nil{}), [Ro.Say.response{q}]) == Ne.said(Ne.answered(y, q), Nil{}) : Ne.MP()}:
  +p: X.P() = Ne.both(y, Nil{})
  +row: Ne.Row() = [Ro.Say.response{q}]
  K.trans3(Ne.MP(), X.drive(p, row), N.Both.say(~I.X, ~I.X, Fa.heard(p, row, 0n, Nil{}), Nil{}, True{}), N.Both.say(~I.X, ~I.X, Ne.both(Ne.answered(y, q), Nil{}), Nil{}, True{}), Ne.said(Ne.answered(y, q), Nil{}),
    Fl.drive(y, row), Equal.cong(X.P(), Ne.MP(), z => N.Both.say(~I.X, ~I.X, z, Nil{}, True{}), Fa.heard(p, row, 0n, Nil{}), Ne.both(Ne.answered(y, q), Nil{}), Ne.answered.is(y, q, Nil{}, Nil{})), flat)

def answers(+fate: Si.Vs(), +f: Ho.Fix, +v: Lo.Fin, +gg: Nat, +i: Nat, +m: Nat, +y: Ne.Y, +q: T.Bytes(), +rest: Si.Bytes(), +all: Si.Bytes(), +fit: Fit(fate, i, m), h: Si.Says(f, v, gg, 2n, i, Ne.answered(y, q), rest, all)) -> Hears(f, v, gg, m, y, [Ro.Say.response{q}], rest, all):
  match h:
    case Si.Alt.cut{c}: hears.cut(f, v, gg, m, y, [Ro.Say.response{q}], rest, all, c)
    case Si.Alt.live{Tuple{+cs, Tuple{+n, M.P3{+l, is0, +flat}}}}:
      hears.by(fate, f, v, gg, i, m, y, [Ro.Say.response{q}], rest, all, Ne.choice(Nil{}, 0n), cs, n, cs => Ne.said(Ne.answered(y, q), cs), fit, l, Si.after(n, Ne.said(Ne.answered(y, q), cs), rest, all), {==}, u => answers.con(y, q, cs), e => answers.nil(y, q, flat), is0)

def read.is(y: Ne.Y, -cs: Si.Cs(), -a: Nat, -n: Nat) -> {N.Both.read(~I.X, ~I.X, Ne.both(y, cs), a, n) == Ro.Bytes.exact(N.Heap.get(~T.Bytes(), Ne.heap(y), U32.from_nat(a)), n) : Maybe<&2, T.Bytes()>}:
  match y:
    case Ne.Y{_, _, _, _, _, _, _, _}: {==}

def Get(-y: Ne.Y, -a: Nat, -n: Nat, -bs: T.Bytes()) -> Data:
  {Ro.Bytes.exact(N.Heap.get(~T.Bytes(), Ne.heap(y), U32.from_nat(a)), n) == Some{bs} : Maybe<&2, T.Bytes()>}

def read.at(+y: Ne.Y, -cs: Si.Cs(), +a: Nat, +n: Nat, +bs: T.Bytes(), e: Get(y, a, n, bs)) -> {N.Both.read(~I.X, ~I.X, Ne.both(y, cs), a, n) == Some{bs} : Maybe<&2, T.Bytes()>}:
  Equal.trans(Maybe<&2, T.Bytes()>, N.Both.read(~I.X, ~I.X, Ne.both(y, cs), a, n), Ro.Bytes.exact(N.Heap.get(~T.Bytes(), Ne.heap(y), U32.from_nat(a)), n), Some{bs}, read.is(y, cs, a, n), e)

# the session of y, when it says a request
def quests(+y: Ne.Y, +cs: Si.Cs(), +a: Nat, +n: Nat, rs: Si.Bytes(), qs: Si.Bytes(), k: Nat) -> Ex.Run:
  Ex.asked(N.Both.read(~I.X, ~I.X, Ne.both(y, cs), a, n), rs, qs, row => rest => all => Si.session(k, Ne.both(y, cs), row, rest, all))

def Quests(+f: Ho.Fix, +v: Lo.Fin, +gg: Nat, +m: Nat, +y: Ne.Y, +a: Nat, +n: Nat, +rs: Si.Bytes(), +seen: Si.Bytes()) -> Data:
  Si.Ends(f, v, gg, 1n, m, List.reverse(&2, T.Bytes(), seen), cs => k => quests(y, cs, a, n, rs, List.reverse(&2, T.Bytes(), seen), k), Unit)

# the choices after a response
def fit.word(fate: Si.Vs(), +q: T.Bytes(), +rest: Si.Bytes(), +e: Nat) -> Fit(fate, Si.Need(fate, rest, 1n), Si.Need(fate, Con{q, rest}, e)):
  match fate:
    case Nil{}: {==}
    case Con{_, +more}:
      +n: Nat = List.length(&2, Bool, more)
      +k: Nat = Si.rslen(rest)
      %Equal.sym(Nat, Nat.add(n, 1n+k), 1n+Nat.add(n, k), K.add.succ(n, k)) : Si.NLe(4n+Nat.double(Nat.add(n, k)), Nat.add(e, Nat.double(1n+_)))
      K.le.right(e, 4n+Nat.double(Nat.add(n, k)))

def asked.con(+f: Ho.Fix, +v: Lo.Fin, +gg: Nat, +m: Nat, +y: Ne.Y, +a: Nat, +n: Nat, +bs: T.Bytes(), +q: T.Bytes(), +rest: Si.Bytes(), +seen: Si.Bytes(), +e: Get(y, a, n, bs), h: Hears(f, v, gg, m, y, [Ro.Say.response{q}], rest, List.reverse(&2, T.Bytes(), Con{bs, seen}))) -> Quests(f, v, gg, m, y, a, n, Con{q, rest}, seen):
  match h:
    case Si.Alt.cut{Tuple{ev, l}}:
      +all: Si.Bytes() = List.reverse(&2, T.Bytes(), Con{bs, seen})
      Si.Alt.live{Tuple{Nil{}, Tuple{0n, M.P3{K.le.of_zero(m),
        (%Equal.sym(Maybe<&2, T.Bytes()>, N.Both.read(~I.X, ~I.X, Ne.both(y, Nil{}), a, n), Some{bs}, read.at(y, Nil{}, a, n, bs, e)) :
          Si.Is(Ex.asked(_, Con{q, rest}, List.reverse(&2, T.Bytes(), seen), row => rest => all => Si.session(0n, Ne.both(y, Nil{}), row, rest, all)), f, v, gg, 1n, 0n);
         %Equal.sym(Si.Bytes(), List.append(&2, T.Bytes(), List.reverse(&2, T.Bytes(), seen), [bs]), all, rev.more(bs, seen)) : K.P2({v == Lo.Fin{Oc.Outcome.not_done{}, _} : Lo.Fin}, Si.Room(gg, 2n));
         Tuple{ev, K.le.trans(gg, Nat.mul(1n, Go.Most()), Nat.mul(2n, Go.Most()), l, {==})}), Unit{}}}}}
    case Si.Alt.live{Tuple{+cs, Tuple{+k, M.P3{+l, is0, _}}}}:
      +all: Si.Bytes() = List.reverse(&2, T.Bytes(), Con{bs, seen})
      Si.Alt.live{Tuple{cs, Tuple{k, M.P3{l,
        (%Equal.sym(Maybe<&2, T.Bytes()>, N.Both.read(~I.X, ~I.X, Ne.both(y, cs), a, n), Some{bs}, read.at(y, cs, a, n, bs, e)) :
          Si.Is(Ex.asked(_, Con{q, rest}, List.reverse(&2, T.Bytes(), seen), row => rest => all => Si.session(k, Ne.both(y, cs), row, rest, all)), f, v, gg, 1n, k);
         %Equal.sym(Si.Bytes(), List.append(&2, T.Bytes(), List.reverse(&2, T.Bytes(), seen), [bs]), all, rev.more(bs, seen)) : Si.Is(Si.session(k, Ne.both(y, cs), [Ro.Say.response{q}], rest, _), f, v, gg, 1n, k);
         is0), Unit{}}}}}

def asked.if(rs: Si.Bytes(), +f: Ho.Fix, +v: Lo.Fin, +gg: Nat, +y: Ne.Y, +a: Nat, +n: Nat, +bs: T.Bytes(), +fate: Si.Vs(), +e1: Nat, +seen: Si.Bytes(), +e: Get(y, a, n, bs), h: Si.Asked(f, v, gg, y, bs, fate, rs, seen)) -> Quests(f, v, gg, Si.Need(fate, rs, e1), y, a, n, rs, seen):
  match rs h:
    case Nil{} Si.Alt.cut{c}: Si.Alt.cut{c}
    case Con{_, _} Si.Alt.cut{c}: Si.Alt.cut{c}
    case Nil{} Si.Alt.live{d}:
      +all: Si.Bytes() = List.reverse(&2, T.Bytes(), Con{bs, seen})
      Si.Alt.live{Tuple{Nil{}, Tuple{0n, M.P3{K.le.of_zero(Si.Need(fate, Nil{}, e1)),
        (%Equal.sym(Maybe<&2, T.Bytes()>, N.Both.read(~I.X, ~I.X, Ne.both(y, Nil{}), a, n), Some{bs}, read.at(y, Nil{}, a, n, bs, e)) :
          Si.Is(Ex.asked(_, Nil{}, List.reverse(&2, T.Bytes(), seen), row => rest => all => Si.session(0n, Ne.both(y, Nil{}), row, rest, all)), f, v, gg, 1n, 0n);
         %Equal.sym(Si.Bytes(), List.append(&2, T.Bytes(), List.reverse(&2, T.Bytes(), seen), [bs]), all, rev.more(bs, seen)) : {v == Si.ended(f, Oc.Outcome.yield{Nil{}}, _) : Lo.Fin};
         Equal.trans(Lo.Fin, v, Lo.Fin{Oc.Outcome.yield{all}, all}, Si.ended(f, Oc.Outcome.yield{Nil{}}, all), d, yield.is(f, all))), Unit{}}}}}
    case Con{+q, +rest} Si.Alt.live{d}:
      +all: Si.Bytes() = List.reverse(&2, T.Bytes(), Con{bs, seen})
      +m: Nat = Si.Need(fate, Con{q, rest}, e1)
      asked.con(f, v, gg, m, y, a, n, bs, q, rest, seen, e, answers(fate, f, v, gg, Si.Need(fate, rest, 1n), m, y, q, rest, all, fit.word(fate, q, rest, e1), d))

# A message without a request
# ---------------------------

def hears.con(+y: Ne.Y, +ts: List<&2, N.Take>, +j: Nat, +cs: Si.Cs()) -> {X.drive(Ne.both(y, Con{Ne.choice(ts, j), cs}), Nil{}) == Ne.takes(ts, Ne.both(Ne.quiet(y, j), cs), Ne.says()) : Ne.MP()}:
  +p: X.P() = Ne.both(y, Con{Ne.choice(ts, j), cs})
  Equal.trans(Ne.MP(), X.drive(p, Nil{}), Ne.takes(ts, Fa.heard(p, Nil{}, j, cs), Ne.says()), Ne.takes(ts, Ne.both(Ne.quiet(y, j), cs), Ne.says()), Ne.drive(y, Nil{}, ts, j, cs),
    Equal.cong(X.P(), Ne.MP(), z => Ne.takes(ts, z, Ne.says()), Fa.heard(p, Nil{}, j, cs), Ne.both(Ne.quiet(y, j), cs), Ne.quiet.is(y, j, Con{Ne.choice(ts, j), cs}, cs)))

def hears.nil(+y: Ne.Y, flat: Si.FlatT(Ne.quiet(y, 0n), [Ne.taker(L.Who.one{}, False{})])) -> {X.drive(Ne.both(y, Nil{}), Nil{}) == Ne.takes([Ne.taker(L.Who.one{}, False{})], Ne.both(Ne.quiet(y, 0n), Nil{}), Ne.says()) : Ne.MP()}:
  +p: X.P() = Ne.both(y, Nil{})
  +ts: List<&2, N.Take> = [Ne.taker(L.Who.one{}, False{})]
  K.trans3(Ne.MP(), X.drive(p, Nil{}), Ne.takes(ts, Fa.heard(p, Nil{}, 0n, Nil{}), Si.last()), Ne.takes(ts, Ne.both(Ne.quiet(y, 0n), Nil{}), Si.last()), Ne.takes(ts, Ne.both(Ne.quiet(y, 0n), Nil{}), Ne.says()),
    Fl.drive(y, Nil{}), Equal.cong(X.P(), Ne.MP(), z => Ne.takes(ts, z, Si.last()), Fa.heard(p, Nil{}, 0n, Nil{}), Ne.both(Ne.quiet(y, 0n), Nil{}), Ne.quiet.is(y, 0n, Nil{}, Nil{})), flat)

def default.same(fate: Si.Vs(), +y: Ne.Y, +j: Nat, +ts: List<&2, N.Take>, d: Pi.Default(fate, j, ts), +flat: Si.FlatT(Ne.quiet(y, j), ts), e: {fate == Nil{} : Si.Vs()}) ->
  {X.drive(Ne.both(y, Nil{}), Nil{}) == Ne.takes(ts, Ne.both(Ne.quiet(y, j), Nil{}), Ne.says()) : Ne.MP()}:
  match fate d:
    case Con{+b0, +more} _: Fl.con.nil(Bool, {X.drive(Ne.both(y, Nil{}), Nil{}) == Ne.takes(ts, Ne.both(Ne.quiet(y, j), Nil{}), Ne.says()) : Ne.MP()}, b0, more, e)
    case Nil{} Tuple{+ej, +et}:
      +ts0: List<&2, N.Take> = [Ne.taker(L.Who.one{}, False{})]
      %Equal.sym(Nat, j, 0n, ej) : {X.drive(Ne.both(y, Nil{}), Nil{}) == Ne.takes(ts, Ne.both(Ne.quiet(y, _), Nil{}), Ne.says()) : Ne.MP()}
      %Equal.sym(List<&2, N.Take>, ts, ts0, et) : {X.drive(Ne.both(y, Nil{}), Nil{}) == Ne.takes(_, Ne.both(Ne.quiet(y, 0n), Nil{}), Ne.says()) : Ne.MP()}
      hears.nil(y, (%ej : Si.FlatT(Ne.quiet(y, _), ts0); %et : Si.FlatT(Ne.quiet(y, j), _); flat))

def turn.hears(+f: Ho.Fix, +v: Lo.Fin, +gg: Nat, +i: Nat, +m: Nat, +r: Ho.Run, +y: Ne.Y, +fit: Fit(Si.Run.fate(r), i, m), h: Pi.Turn(f, v, gg, i, r, y)) -> Hears(f, v, gg, m, y, Nil{}, Si.Run.rs(r), Si.qs(r)):
  match h:
    case Tuple{+j, Tuple{+ts, Tuple{+d, Si.Alt.cut{c}}}}: hears.cut(f, v, gg, m, y, Nil{}, Si.Run.rs(r), Si.qs(r), c)
    case Tuple{+j, Tuple{+ts, Tuple{+d, Si.Alt.live{Tuple{+cs, Tuple{+n, M.P3{+l, is0, +flat}}}}}}}:
      hears.by(Si.Run.fate(r), f, v, gg, i, m, y, Nil{}, Si.Run.rs(r), Si.qs(r), Ne.choice(ts, j), cs, n, cs => Ne.takes(ts, Ne.both(Ne.quiet(y, j), cs), Ne.says()), fit, l, Si.after(n, Ne.takes(ts, Ne.both(Ne.quiet(y, j), cs), Ne.says()), Si.Run.rs(r), Si.qs(r)), {==}, u => hears.con(y, ts, j, cs), e => default.same(Si.Run.fate(r), y, j, ts, d, flat, e), is0)

# The pair speaks
# ---------------

# a number is left
def next.says(+f: Ho.Fix, +v: Lo.Fin, +gg: Nat, +m: Nat, +y: Ne.Y, +rs: Si.Bytes(), +qs: Si.Bytes(), +flat: Si.Flat(y), +e: {Ne.full(y) == False{} : Bool}, h: Next(f, v, gg, m, Ne.spoke(y), Ne.Out.w(Ne.out(y)), rs, qs)) -> Si.Says(f, v, gg, 1n, m, y, rs, qs):
  +w: Ro.Tell = Ne.Out.w(Ne.out(y))
  Si.ends.as(f, v, gg, 1n, m, qs, cs => n => Ex.heard(~X.P(), ~Si.rd, Some{w}, Ne.both(Ne.spoke(y), cs), rs, qs, row => rest => all => Si.session(n, Ne.both(Ne.spoke(y), cs), row, rest, all)), cs => n => Si.after(n, Ne.said(y, cs), rs, qs), Unit, Si.Flat(y), h,
    +cs => +n =>
      (+p: X.P() = Ne.both(Ne.spoke(y), cs);
       %Equal.sym(Bool, Ne.full(y), False{}, e) :
         {Si.after(n, Some{Bool.pick(H.Pulse<X.P()>, _, H.Pulse.end{p, Oc.Outcome.out_of_memory{}}, H.Pulse.reply{p, Ro.Tell.bytes(w)})}, rs, qs) == Ex.heard(~X.P(), ~Si.rd, Some{w}, p, rs, qs, row => rest => all => Si.session(n, p, row, rest, all)) : Ex.Run};
       Equal.cong(Maybe<&2, Ro.Tell>, Ex.Run, z => Ex.heard(~X.P(), ~Si.rd, z, p, rs, qs, row => rest => all => Si.session(n, p, row, rest, all)), Rd.Tell.read(Ro.Tell.bytes(w)), Some{w}, Me.tell.back(w))),
    u => flat)

# and when no number is left
def full.says(+f: Ho.Fix, +r: Ho.Run, +gg: Nat, +m: Nat, +y: Ne.Y, flat: Si.Flat(y), e: {Ne.full(y) == True{} : Bool}) -> Si.Says(f, Lo.Old(f, r), gg, 1n, m, y, Si.Run.rs(r), Si.qs(r)):
  +p: X.P() = Ne.both(Ne.spoke(y), Nil{})
  Si.Alt.live{Tuple{Nil{}, Tuple{0n, M.P3{K.le.of_zero(m),
    (%Equal.sym(Bool, Ne.full(y), True{}, e) :
      Si.Is(Si.after(0n, Some{Bool.pick(H.Pulse<X.P()>, _, H.Pulse.end{p, Oc.Outcome.out_of_memory{}}, H.Pulse.reply{p, Ro.Tell.bytes(Ne.Out.w(Ne.out(y)))})}, Si.Run.rs(r), Si.qs(r)), f, Lo.Old(f, r), gg, 1n, 0n); On.old.out_of_memory(f, r)), flat}}}}
