# The engine: its search only asks for objects
# ============================================
#
# Asked: an engine is the one after the operations h when some homes were asked for. A walk
# asks for its homes (go), and the search walks from the defs that changed (Loss). What it does
# with the homes in doubt does not touch the engine (lose).

import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Build/impl.bend as Bd
import ../impl.bend as En
import ./ops.bend as Op
import ./laws.bend as La
import ../../../Compiler/Wasm/Build/impl.bend as Bui

def Name() -> Data:
  List<&2, Word(8n)>

def Eng() -> Data:
  En.Engine

# the engine st is that of h after some homes were asked for
def Asked(+st: Eng(), +n: Op.Seed, +h: Op.Ops()) -> Data:
  Sigma<&2, &2, List<&2, Nt.Home>, as => {st == Op.run(Op.asks(as, h), n) : Eng()}>

def asked.none(+n: Op.Seed, +h: Op.Ops()) -> Asked(Op.run(h, n), n, h):
  (Nil{}, {==})

def asked.eq(-st: Eng(), -su: Eng(), +n: Op.Seed, +h: Op.Ops(), e: {st == su : Eng()}, a: Asked(su, n, h)) -> Asked(st, n, h):
  %Equal.sym(Eng(), st, su, e) : Asked(_, n, h)
  a

def asked.get(+st: Eng(), i: Nt.Home, +n: Op.Seed, +h: Op.Ops(), a: Asked(st, n, h)) -> Asked(Op.Got.state(En.Engine.get(st, i)), n, h):
  match i a:
    case Nt.Home.rt{} _:
      a
    case Nt.Home.def{+s, +k} Tuple{+as, e}:
      (Con{Nt.Home.def{s, k}, as}, (%Equal.sym(Eng(), st, Op.run(Op.asks(as, h), n), e) : {Op.Got.state(En.Engine.made(_, s, k)) == Op.run(Op.asks(Con{Nt.Home.def{s, k}, as}, h), n) : Eng()}; {==}))

# Walks
# -----

def Walk() -> Data:
  Bui.Walk<Eng()>

def State(w: Walk()) -> Eng():
  La.Walk.state(Eng(), w)

def got.state(g: Bui.Got<Eng()>, +i: Nt.Home, +p: Maybe<&2, Nt.Home>, +ns: List<&2, Bd.Want>, +hs: Lk.Homes<Bui.Seen>, +k: Nat, +ts: List<&2, Nt.Home>) -> {State(Bui.Walk.got(~Eng(), g, i, p, ns, hs, k, ts)) == Op.Got.state(g) : Eng()}:
  match g:
    case Bui.Got{Some{Bui.Out{_, _, _}}, _}:
      {==}
    case Bui.Got{None{}, _}:
      {==}

def if.asked(has: Bool, +i: Nt.Home, +p: Maybe<&2, Nt.Home>, +ns: List<&2, Bd.Want>, +hs: Lk.Homes<Bui.Seen>, +k: Nat, +ts: List<&2, Nt.Home>, +st: Eng(), +n: Op.Seed, +h: Op.Ops(), a: Asked(st, n, h)) ->
  Asked(State(Bui.Walk.if(~Eng(), ~En.Engine.get, has, i, p, ns, hs, k, ts, st)), n, h):
  match has:
    case True{}:
      a
    case False{}:
      asked.eq(State(Bui.Walk.got(~Eng(), En.Engine.get(st, i), i, p, ns, hs, k, ts)), Op.Got.state(En.Engine.get(st, i)), n, h, got.state(En.Engine.get(st, i), i, p, ns, hs, k, ts), asked.get(st, i, n, h, a))

def round.asked(js: List<&2, Bd.Want>, w: Walk(), +n: Op.Seed, +h: Op.Ops(), a: Asked(State(w), n, h)) -> Asked(State(Bui.Walk.round(~Eng(), ~En.Engine.get, js, w)), n, h):
  match js w:
    case Nil{} Bui.Walk{_, _, _, _, _}:
      a
    case Con{Bd.Want{+i, +p}, +rest} Bui.Walk{+ns, +hs, +k, +ts, +st}:
      round.asked(rest, Bui.Walk.if(~Eng(), ~En.Engine.get, Bui.Homes.has(Bui.Seen, i, hs), i, p, ns, hs, k, ts, st), n, h, if.asked(Bui.Homes.has(Bui.Seen, i, hs), i, p, ns, hs, k, ts, st, n, h, a))

# FACT: a walk only asks
def go.asked(f: Nat, w: Walk(), +n: Op.Seed, +h: Op.Ops(), a: Asked(State(w), n, h)) -> Asked(State(Bui.Walk.go(~Eng(), ~En.Engine.get, f, w)), n, h):
  match f w:
    case 0n Bui.Walk{_, _, _, _, _}:
      a
    case 1n+_ Bui.Walk{Nil{}, _, _, _, _}:
      a
    case 1n+(+m) Bui.Walk{Con{+x, +ns}, +hs, +k, +ts, +st}:
      +w1 = {Bui.Walk{Nil{}, hs, k, ts, st} : Walk()}
      go.asked(m, Bui.Walk.round(~Eng(), ~En.Engine.get, Con{x, ns}, w1), n, h, round.asked(Con{x, ns}, w1, n, h, a))

# The defs that changed
# ---------------------

def Loss.state(r: En.Loss) -> Eng():
  match r:
    case En.Loss{w, _}:
      State(w)

def loss.got(g: Bui.Got<Eng()>, +i: Nt.Home, +o: Ob.Obj, +k: Nat, +p: Maybe<&2, Nt.Home>, +js: List<&2, Bd.Want>, +hs: Lk.Homes<Bui.Seen>, +m: Nat, +ts: List<&2, Nt.Home>, +ls: List<&2, Nt.Home>) -> {Loss.state(En.Loss.got(g, i, o, k, p, js, hs, m, ts, ls)) == Op.Got.state(g) : Eng()}:
  match g:
    case Bui.Got{Some{Bui.Out{_, _, _}}, _}:
      {==}
    case Bui.Got{None{}, _}:
      {==}

def loss.again(m: Maybe<&2, Bui.Seen>, +i: Nt.Home, r: En.Loss, +n: Op.Seed, +h: Op.Ops(), a: Asked(Loss.state(r), n, h)) -> Asked(Loss.state(En.Loss.again(m, i, r)), n, h):
  match m r:
    case Some{Bui.Seen{+o, +k, +p}} En.Loss{Bui.Walk{+js, +hs, +c, +ts, +st}, +ls}:
      asked.eq(Loss.state(En.Loss.got(En.Engine.get(st, i), i, o, k, p, js, hs, c, ts, ls)), Op.Got.state(En.Engine.get(st, i)), n, h, loss.got(En.Engine.get(st, i), i, o, k, p, js, hs, c, ts, ls), asked.get(st, i, n, h, a))
    case None{} En.Loss{_, _}:
      a

def loss.home(+i: Nt.Home, +r: En.Loss, +n: Op.Seed, +h: Op.Ops(), a: Asked(Loss.state(r), n, h)) -> Asked(Loss.state(En.Loss.home(i, r)), n, h):
  loss.again(Lk.Homes.get(Bui.Seen, i, En.Loss.homes(r)), i, r, n, h, a)

def loss.all(ks: List<&2, Name()>, +r: En.Loss, +n: Op.Seed, +h: Op.Ops(), a: Asked(Loss.state(r), n, h)) -> Asked(Loss.state(En.Loss.all(ks, r)), n, h):
  match ks:
    case Nil{}:
      a
    case Con{+k, +rest}:
      +c = {Nt.Home.def{Nt.Side.call{}, k} : Nt.Home}
      +v = {Nt.Home.def{Nt.Side.value{}, k} : Nt.Home}
      +t = {Nt.Home.def{Nt.Side.tree{}, k} : Nt.Home}
      +r1 = En.Loss.home(t, r)
      +r2 = En.Loss.home(v, r1)
      loss.all(rest, En.Loss.home(c, r2), n, h, loss.home(c, r2, n, h, loss.home(v, r1, n, h, loss.home(t, r, n, h, a))))

# The homes in doubt
# ------------------

def gone.if(b: Bool, +i: Nt.Home, +hs: Lk.Homes<Bui.Seen>, +ts: List<&2, Nt.Home>, +st: Eng(), -next: Lk.Homes<Bui.Seen> -> List<&2, Nt.Home> -> Walk(), all: (@+u: Lk.Homes<Bui.Seen> -> @+ns: List<&2, Nt.Home> -> {State(next(u, ns)) == st : Eng()})) -> {State(En.Homes.gone.if(b, i, hs, ts, next)) == st : Eng()}:
  match b:
    case True{}:
      all(Lk.Homes.set(Bui.Seen, i, None{}, hs))(Con{i, ts})
    case False{}:
      all(hs)(ts)

def gone(ds: List<&2, Nt.Home>, +qs: Lk.Homes<Unit>, +hs: Lk.Homes<Bui.Seen>, +k: Nat, +ts: List<&2, Nt.Home>, +st: Eng()) -> {State(En.Homes.gone(ds, qs, hs, k, ts, st)) == st : Eng()}:
  match ds:
    case Nil{}:
      {==}
    case Con{+i, +rest}:
      gone.if(Bui.Homes.has(Unit, i, qs), i, hs, ts, st, u => ns => En.Homes.gone(rest, qs, u, k, ns, st), +u => +ns => gone(rest, qs, u, k, ns, st))

def held(r: En.Hold, +ds: List<&2, Nt.Home>, +st: Eng()) -> {State(En.Reach.held(r, ds, st)) == st : Eng()}:
  match r:
    case En.Hold{_, +hs, +k, +qs, +ts}:
      gone(ds, qs, hs, k, ts, st)

def doubt(d: En.Doubt, +ss: List<&2, Nt.Home>, +hs: Lk.Homes<Bui.Seen>, +k: Nat, +ts: List<&2, Nt.Home>, +st: Eng()) -> {State(En.Reach.doubt(d, ss, hs, k, ts, st)) == st : Eng()}:
  match d:
    case En.Doubt{_, +qs, +ds}:
      held(En.Hold.all(ds, En.Engine.users(st), En.Hold.go(32n, En.Hold{Bd.Homes.wants(ss, None{}, Nil{}), hs, k, qs, ts})), ds, st)

# FACT: this part of the search does not touch the engine
def lose(w: Walk(), +ls: List<&2, Nt.Home>, +ss: List<&2, Nt.Home>) -> {State(En.Reach.lose(w, ls, ss)) == State(w) : Eng()}:
  match w:
    case Bui.Walk{_, +hs, +k, +ts, +st}:
      doubt(En.Doubt.go(32n, hs, En.Doubt{ls, Lk.Homes.none(Unit), Nil{}}), ss, hs, k, ts, st)

# The search
# ----------

# f: the rounds of the walk
def loss.reach(+f: U32, r: En.Loss, +ss: List<&2, Nt.Home>, +n: Op.Seed, +h: Op.Ops(), a: Asked(Loss.state(r), n, h)) -> Asked(State(En.Loss.reach(f, r, ss)), n, h):
  match r:
    case En.Loss{+w, +ls}:
      +v = Bui.Walk.go(~Eng(), ~En.Engine.get, U32.to_nat(f), w)
      asked.eq(State(En.Reach.lose(v, ls, ss)), State(v), n, h, lose(v, ls, ss), go.asked(U32.to_nat(f), w, n, h, a))

def next(+f: U32, la: En.Last, +st: Eng(), +ss: List<&2, Nt.Home>, +n: Op.Seed, +h: Op.Ops(), a: Asked(st, n, h)) -> Asked(State(En.Reach.next(f, la, st, ss)), n, h):
  match la:
    case En.Last{_, +hs, +k, +ps, _, +ch}:
      +r = {En.Loss{Bui.Walk{Bd.Homes.wants(ss, None{}, Nil{}), hs, k, Nil{}, st}, En.Homes.below(En.Homes.minus(ps, En.Homes.list(ss, Lk.Homes.none(Unit)), Nil{}), None{}, hs, Nil{})} : En.Loss}
      loss.reach(f, En.Loss.all(En.Picked.names(ch), r), ss, n, h, loss.all(En.Picked.names(ch), r, n, h, a))

# LAW: the search of the engine only asks for objects
def La.the_search_only_asks(n, h, ss):
  next(4294967295, En.Engine.last(Op.run(h, n)), Op.run(h, n), ss, n, h, asked.none(n, h))
