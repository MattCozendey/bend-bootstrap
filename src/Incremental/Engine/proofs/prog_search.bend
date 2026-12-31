# The engine: its search only asks for objects
# ============================================
#
# Asked: an engine is the one after the operations h when some homes were asked for. A walk
# asks for its homes (go), and the search walks from the defs that changed (Loss). What it does
# with the homes in doubt does not touch the engine (lose).

import Base
import ../../../Targets/Wasm/tuning.bend as Tune
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/shared/homes.bend as Hm
import ../../../Compiler/Build/impl.bend as Bd
import ../impl.bend as En
import ../core.bend as Co
import ./ops.bend as Op
import ./laws.bend as La
import ../../../Targets/Wasm/Build/impl.bend as Bui
import ../../../Targets/shared/walk.bend as Wk
import ../../../Targets/shared/backend.bend as Be
import ../../../Shared/proofs/nums.bend as Nu

def Name() -> Data:
  List<&2, Word(8n)>

def Eng(-R: Data, -O: Data, -L: Data) -> Data:
  Co.Engine<R, O, L>

# the engine st is that of h after some homes were asked for
def Asked(+st: Eng(Ob.Obj, Ob.Obj, Lk.Linked), +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked)) -> Data:
  Sigma<&2, &2, List<&2, Nt.Home>, as => {st == Op.run(Op.asks(Ob.Obj, Lk.Linked, as, h), n) : Eng(Ob.Obj, Ob.Obj, Lk.Linked)}>

def asked.none(+n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked)) -> Asked(Op.run(h, n), n, h):
  (Nil{}, {==})

def asked.eq(-st: Eng(Ob.Obj, Ob.Obj, Lk.Linked), -su: Eng(Ob.Obj, Ob.Obj, Lk.Linked), +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), e: {st == su : Eng(Ob.Obj, Ob.Obj, Lk.Linked)}, a: Asked(su, n, h)) -> Asked(st, n, h):
  %Equal.sym(Eng(Ob.Obj, Ob.Obj, Lk.Linked), st, su, e) : Asked(_, n, h)
  a

def asked.get(+st: Eng(Ob.Obj, Ob.Obj, Lk.Linked), i: Nt.Home, +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), a: Asked(st, n, h)) -> Asked(Op.Got.state(Ob.Obj, Ob.Obj, Lk.Linked, En.Engine.get(st, i)), n, h):
  match i a:
    case Nt.Home.rt{} _:
      a
    case Nt.Home.def{+s, +k} Tuple{+as, e}:
      (Con{Nt.Home.def{s, k}, as}, (%Equal.sym(Eng(Ob.Obj, Ob.Obj, Lk.Linked), st, Op.run(Op.asks(Ob.Obj, Lk.Linked, as, h), n), e) : {Op.Got.state(Ob.Obj, Ob.Obj, Lk.Linked, En.Engine.made(_, s, k)) == Op.run(Op.asks(Ob.Obj, Lk.Linked, Con{Nt.Home.def{s, k}, as}, h), n) : Eng(Ob.Obj, Ob.Obj, Lk.Linked)}; {==}))

# Walks
# -----

def Walk(-R: Data, -O: Data, -L: Data) -> Data:
  Wk.Walk<Eng(R, O, L), O>

def State(-R: Data, -O: Data, -L: Data, w: Walk(R, O, L)) -> Eng(R, O, L):
  La.Walk.state(O, Eng(R, O, L), w)

def got.state(g: Wk.Got<Eng(Ob.Obj, Ob.Obj, Lk.Linked), Ob.Obj>, +i: Nt.Home, +p: Maybe<&2, Nt.Home>, +ns: List<&2, Bd.Want>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +k: Nat, +ts: List<&2, Nt.Home>) -> {State(Ob.Obj, Ob.Obj, Lk.Linked, Wk.Walk.got(~Eng(Ob.Obj, Ob.Obj, Lk.Linked), ~Ob.Obj, ~Bui.Obj.homes, g, i, p, ns, hs, k, ts)) == Op.Got.state(Ob.Obj, Ob.Obj, Lk.Linked, g) : Eng(Ob.Obj, Ob.Obj, Lk.Linked)}:
  match g:
    case Wk.Got{Some{Wk.Out{_, _, _}}, _}:
      {==}
    case Wk.Got{None{}, _}:
      {==}

def if.asked(has: Bool, +i: Nt.Home, +p: Maybe<&2, Nt.Home>, +ns: List<&2, Bd.Want>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +k: Nat, +ts: List<&2, Nt.Home>, +st: Eng(Ob.Obj, Ob.Obj, Lk.Linked), +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), a: Asked(st, n, h)) ->
  Asked(State(Ob.Obj, Ob.Obj, Lk.Linked, Wk.Walk.if(~Eng(Ob.Obj, Ob.Obj, Lk.Linked), ~Ob.Obj, ~Bui.Obj.homes, ~(s => h => Co.Engine.get(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, s, h)), has, i, p, ns, hs, k, ts, st)), n, h):
  match has:
    case True{}:
      a
    case False{}:
      asked.eq(State(Ob.Obj, Ob.Obj, Lk.Linked, Wk.Walk.got(~Eng(Ob.Obj, Ob.Obj, Lk.Linked), ~Ob.Obj, ~Bui.Obj.homes, En.Engine.get(st, i), i, p, ns, hs, k, ts)), Op.Got.state(Ob.Obj, Ob.Obj, Lk.Linked, En.Engine.get(st, i)), n, h, got.state(En.Engine.get(st, i), i, p, ns, hs, k, ts), asked.get(st, i, n, h, a))

def round.asked(js: List<&2, Bd.Want>, w: Walk(Ob.Obj, Ob.Obj, Lk.Linked), +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), a: Asked(State(Ob.Obj, Ob.Obj, Lk.Linked, w), n, h)) -> Asked(State(Ob.Obj, Ob.Obj, Lk.Linked, Wk.Walk.round(~Eng(Ob.Obj, Ob.Obj, Lk.Linked), ~Ob.Obj, ~Bui.Obj.homes, ~(s => h => Co.Engine.get(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, s, h)), js, w)), n, h):
  match js w:
    case Nil{} Wk.Walk{_, _, _, _, _}:
      a
    case Con{Bd.Want{+i, +p}, +rest} Wk.Walk{+ns, +hs, +k, +ts, +st}:
      round.asked(rest, Wk.Walk.if(~Eng(Ob.Obj, Ob.Obj, Lk.Linked), ~Ob.Obj, ~Bui.Obj.homes, ~(s => h => Co.Engine.get(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, s, h)), Wk.Homes.has(Wk.Seen<Ob.Obj>, i, hs), i, p, ns, hs, k, ts, st), n, h, if.asked(Wk.Homes.has(Wk.Seen<Ob.Obj>, i, hs), i, p, ns, hs, k, ts, st, n, h, a))

# FACT: a walk only asks
def go.asked(f: Nat, w: Walk(Ob.Obj, Ob.Obj, Lk.Linked), +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), a: Asked(State(Ob.Obj, Ob.Obj, Lk.Linked, w), n, h)) -> Asked(State(Ob.Obj, Ob.Obj, Lk.Linked, Wk.Walk.go(~Eng(Ob.Obj, Ob.Obj, Lk.Linked), ~Ob.Obj, ~Bui.Obj.homes, ~(s => h => Co.Engine.get(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, s, h)), f, w)), n, h):
  match f w:
    case 0n Wk.Walk{_, _, _, _, _}:
      a
    case 1n+_ Wk.Walk{Nil{}, _, _, _, _}:
      a
    case 1n+(+m) Wk.Walk{Con{+x, +ns}, +hs, +k, +ts, +st}:
      +w1 = {Wk.Walk{Nil{}, hs, k, ts, st} : Walk(Ob.Obj, Ob.Obj, Lk.Linked)}
      go.asked(m, Wk.Walk.round(~Eng(Ob.Obj, Ob.Obj, Lk.Linked), ~Ob.Obj, ~Bui.Obj.homes, ~(s => h => Co.Engine.get(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, s, h)), Con{x, ns}, w1), n, h, round.asked(Con{x, ns}, w1, n, h, a))

# The defs that changed
# ---------------------

def Loss.state(-R: Data, -O: Data, -L: Data, r: Co.Loss<Co.Engine<R, O, L>, O>) -> Eng(R, O, L):
  match r:
    case Co.Loss{w, _}:
      State(R, O, L, w)

def loss.got(g: Wk.Got<Eng(Ob.Obj, Ob.Obj, Lk.Linked), Ob.Obj>, +i: Nt.Home, +o: Ob.Obj, +k: Nat, +p: Maybe<&2, Nt.Home>, +js: List<&2, Bd.Want>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +m: Nat, +ts: List<&2, Nt.Home>, +ls: List<&2, Nt.Home>) -> {Loss.state(Ob.Obj, Ob.Obj, Lk.Linked, En.Loss.got(g, i, o, k, p, js, hs, m, ts, ls)) == Op.Got.state(Ob.Obj, Ob.Obj, Lk.Linked, g) : Eng(Ob.Obj, Ob.Obj, Lk.Linked)}:
  match g:
    case Wk.Got{Some{Wk.Out{_, _, _}}, _}:
      {==}
    case Wk.Got{None{}, _}:
      {==}

def loss.again(m: Maybe<&2, Wk.Seen<Ob.Obj>>, +i: Nt.Home, r: Co.Loss<En.Engine, Ob.Obj>, +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), a: Asked(Loss.state(Ob.Obj, Ob.Obj, Lk.Linked, r), n, h)) -> Asked(Loss.state(Ob.Obj, Ob.Obj, Lk.Linked, En.Loss.again(m, i, r)), n, h):
  match m r:
    case Some{Wk.Seen{+o, +k, +p}} Co.Loss{Wk.Walk{+js, +hs, +c, +ts, +st}, +ls}:
      asked.eq(Loss.state(Ob.Obj, Ob.Obj, Lk.Linked, En.Loss.got(En.Engine.get(st, i), i, o, k, p, js, hs, c, ts, ls)), Op.Got.state(Ob.Obj, Ob.Obj, Lk.Linked, En.Engine.get(st, i)), n, h, loss.got(En.Engine.get(st, i), i, o, k, p, js, hs, c, ts, ls), asked.get(st, i, n, h, a))
    case None{} Co.Loss{_, _}:
      a

def loss.home(+i: Nt.Home, +r: Co.Loss<En.Engine, Ob.Obj>, +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), a: Asked(Loss.state(Ob.Obj, Ob.Obj, Lk.Linked, r), n, h)) -> Asked(Loss.state(Ob.Obj, Ob.Obj, Lk.Linked, En.Loss.home(i, r)), n, h):
  loss.again(Hm.Homes.get(Wk.Seen<Ob.Obj>, i, Co.Loss.homes(En.Engine, Ob.Obj, r)), i, r, n, h, a)

def loss.all(ks: List<&2, Name()>, +r: Co.Loss<En.Engine, Ob.Obj>, +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), a: Asked(Loss.state(Ob.Obj, Ob.Obj, Lk.Linked, r), n, h)) -> Asked(Loss.state(Ob.Obj, Ob.Obj, Lk.Linked, En.Loss.all(ks, r)), n, h):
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

def gone.if(b: Bool, +i: Nt.Home, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +ts: List<&2, Nt.Home>, +st: Eng(Ob.Obj, Ob.Obj, Lk.Linked), -next: Hm.Homes<Wk.Seen<Ob.Obj>> -> List<&2, Nt.Home> -> Walk(Ob.Obj, Ob.Obj, Lk.Linked), all: (@+u: Hm.Homes<Wk.Seen<Ob.Obj>> -> @+ns: List<&2, Nt.Home> -> {State(Ob.Obj, Ob.Obj, Lk.Linked, next(u, ns)) == st : Eng(Ob.Obj, Ob.Obj, Lk.Linked)})) -> {State(Ob.Obj, Ob.Obj, Lk.Linked, Co.Homes.gone.if(En.Engine, Ob.Obj, b, i, hs, ts, next)) == st : Eng(Ob.Obj, Ob.Obj, Lk.Linked)}:
  match b:
    case True{}:
      all(Hm.Homes.set(Wk.Seen<Ob.Obj>, i, None{}, hs))(Con{i, ts})
    case False{}:
      all(hs)(ts)

def gone(ds: List<&2, Nt.Home>, +qs: Hm.Homes<Unit>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +k: Nat, +ts: List<&2, Nt.Home>, +st: Eng(Ob.Obj, Ob.Obj, Lk.Linked)) -> {State(Ob.Obj, Ob.Obj, Lk.Linked, Co.Homes.gone(En.Engine, Ob.Obj, ds, qs, hs, k, ts, st)) == st : Eng(Ob.Obj, Ob.Obj, Lk.Linked)}:
  match ds:
    case Nil{}:
      {==}
    case Con{+i, +rest}:
      gone.if(Wk.Homes.has(Unit, i, qs), i, hs, ts, st, u => ns => Co.Homes.gone(En.Engine, Ob.Obj, rest, qs, u, k, ns, st), +u => +ns => gone(rest, qs, u, k, ns, st))

def held(r: Co.Hold<Ob.Obj>, +ds: List<&2, Nt.Home>, +st: Eng(Ob.Obj, Ob.Obj, Lk.Linked)) -> {State(Ob.Obj, Ob.Obj, Lk.Linked, Co.Reach.held(En.Engine, Ob.Obj, r, ds, st)) == st : Eng(Ob.Obj, Ob.Obj, Lk.Linked)}:
  match r:
    case Co.Hold{_, +hs, +k, +qs, +ts}:
      gone(ds, qs, hs, k, ts, st)

def doubt(d: Co.Doubt, +ss: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +k: Nat, +ts: List<&2, Nt.Home>, +st: Eng(Ob.Obj, Ob.Obj, Lk.Linked)) -> {State(Ob.Obj, Ob.Obj, Lk.Linked, En.Reach.doubt(d, ss, hs, k, ts, st)) == st : Eng(Ob.Obj, Ob.Obj, Lk.Linked)}:
  match d:
    case Co.Doubt{_, +qs, +ds}:
      held(En.Hold.all(ds, En.Engine.users(st), En.Hold.go(Nu.n32(), Co.Hold{Bd.Homes.wants(ss, None{}, Nil{}), hs, k, qs, ts})), ds, st)

# FACT: this part of the search does not touch the engine
def lose(w: Walk(Ob.Obj, Ob.Obj, Lk.Linked), +ls: List<&2, Nt.Home>, +ss: List<&2, Nt.Home>) -> {State(Ob.Obj, Ob.Obj, Lk.Linked, En.Reach.lose(w, ls, ss)) == State(Ob.Obj, Ob.Obj, Lk.Linked, w) : Eng(Ob.Obj, Ob.Obj, Lk.Linked)}:
  match w:
    case Wk.Walk{_, +hs, +k, +ts, +st}:
      doubt(En.Doubt.go(Nu.n32(), hs, Co.Doubt{ls, Hm.Homes.none(Unit), Nil{}}), ss, hs, k, ts, st)

# The search
# ----------

# f: the rounds of the walk
def loss.reach(+f: U32, r: Co.Loss<En.Engine, Ob.Obj>, +ss: List<&2, Nt.Home>, +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), a: Asked(Loss.state(Ob.Obj, Ob.Obj, Lk.Linked, r), n, h)) -> Asked(State(Ob.Obj, Ob.Obj, Lk.Linked, En.Loss.reach(f, r, ss)), n, h):
  match r:
    case Co.Loss{+w, +ls}:
      +v = Wk.Walk.go(~Eng(Ob.Obj, Ob.Obj, Lk.Linked), ~Ob.Obj, ~Bui.Obj.homes, ~(s => h => Co.Engine.get(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, s, h)), U32.to_nat(f), w)
      asked.eq(State(Ob.Obj, Ob.Obj, Lk.Linked, En.Reach.lose(v, ls, ss)), State(Ob.Obj, Ob.Obj, Lk.Linked, v), n, h, lose(v, ls, ss), go.asked(U32.to_nat(f), w, n, h, a))

def next(+f: U32, la: Co.Last<Ob.Obj, Lk.Linked>, +st: Eng(Ob.Obj, Ob.Obj, Lk.Linked), +ss: List<&2, Nt.Home>, +n: Op.Seed<Ob.Obj>, +h: Op.Ops(Ob.Obj, Lk.Linked), a: Asked(st, n, h)) -> Asked(State(Ob.Obj, Ob.Obj, Lk.Linked, En.Reach.next(f, la, st, ss)), n, h):
  match la:
    case Co.Last{_, +hs, +k, +ps, _, +ch}:
      +r = {Co.Loss{Wk.Walk{Bd.Homes.wants(ss, None{}, Nil{}), hs, k, Nil{}, st}, En.Homes.below(Be.Homes.minus(ps, Be.Homes.list(ss, Hm.Homes.none(Unit)), Nil{}), None{}, hs, Nil{})} : Co.Loss<En.Engine, Ob.Obj>}
      loss.reach(f, En.Loss.all(Co.Picked.names(ch), r), ss, n, h, loss.all(Co.Picked.names(ch), r, n, h, a))

# LAW: the search of the engine only asks for objects
def La.the_search_only_asks(n, h, ss):
  next(4294967295, En.Engine.last(Op.run(h, n)), Op.run(h, n), ss, n, h, asked.none(n, h))
