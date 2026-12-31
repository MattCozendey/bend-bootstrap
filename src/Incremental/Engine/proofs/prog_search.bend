# The engine: its search only asks for objects
# ============================================
#
# Asked: an engine is the one after the operations h when some homes were asked for. A walk
# asks for its homes (go), and the search walks from the defs that changed (Loss). What it does
# with the homes in doubt does not touch the engine (lose).

import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/shared/homes.bend as Hm
import ../../../Compiler/Build/impl.bend as Bd
import ../core.bend as Co
import ./ops.bend as Op
import ./laws.bend as La
import ../../../Targets/shared/walk.bend as Wk
import ../../../Targets/shared/backend.bend as Be
import ../../../Shared/proofs/nums.bend as Nu
import ../../../Compiler/shared.bend as Cfg

def Name() -> Data:
  List<&2, Word(8n)>

def Eng(-R: Data, -O: Data, -L: Data) -> Data:
  Co.Engine<R, O, L>

# the engine st is that of h after some homes were asked for
def Asked(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, +st: Eng(TR, TO, TL), +n: Op.Seed<TR>, +h: Op.Ops(TO, TL)) -> Data:
  Sigma<&2, &2, List<&2, Nt.Home>, as => {st == Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Op.asks(TO, TL, as, h), n) : Eng(TR, TO, TL)}>

def asked.none(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, +n: Op.Seed<TR>, +h: Op.Ops(TO, TL)) -> Asked(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), n, h):
  (Nil{}, {==})

def asked.eq(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, -st: Eng(TR, TO, TL), -su: Eng(TR, TO, TL), +n: Op.Seed<TR>, +h: Op.Ops(TO, TL), e: {st == su : Eng(TR, TO, TL)}, a: Asked(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, su, n, h)) -> Asked(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, st, n, h):
  %Equal.sym(Eng(TR, TO, TL), st, su, e) : Asked(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, _, n, h)
  a

def asked.get(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, +st: Eng(TR, TO, TL), i: Nt.Home, +n: Op.Seed<TR>, +h: Op.Ops(TO, TL), a: Asked(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, st, n, h)) -> Asked(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Op.Got.state(TR, TO, TL, Co.Engine.get(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, st, i)), n, h):
  match i a:
    case Nt.Home.rt{} _:
      a
    case Nt.Home.def{+s, +k} Tuple{+as, e}:
      (Con{Nt.Home.def{s, k}, as}, (%Equal.sym(Eng(TR, TO, TL), st, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Op.asks(TO, TL, as, h), n), e) : {Op.Got.state(TR, TO, TL, Co.Engine.made(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, _, s, k)) == Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Op.asks(TO, TL, Con{Nt.Home.def{s, k}, as}, h), n) : Eng(TR, TO, TL)}; {==}))

# Walks
# -----

def Walk(-R: Data, -O: Data, -L: Data) -> Data:
  Wk.Walk<Eng(R, O, L), O>

def State(-R: Data, -O: Data, -L: Data, w: Walk(R, O, L)) -> Eng(R, O, L):
  La.Walk.state(O, Eng(R, O, L), w)

def got.state(~TR: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, g: Wk.Got<Eng(TR, TO, TL), TO>, +i: Nt.Home, +p: Maybe<&2, Nt.Home>, +ns: List<&2, Bd.Want>, +hs: Hm.Homes<Wk.Seen<TO>>, +k: Nat, +ts: List<&2, Nt.Home>) -> {State(TR, TO, TL, Wk.Walk.got(~Eng(TR, TO, TL), ~TO, ~hom, g, i, p, ns, hs, k, ts)) == Op.Got.state(TR, TO, TL, g) : Eng(TR, TO, TL)}:
  match g:
    case Wk.Got{Some{Wk.Out{_, _, _}}, _}:
      {==}
    case Wk.Got{None{}, _}:
      {==}

def if.asked(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, has: Bool, +i: Nt.Home, +p: Maybe<&2, Nt.Home>, +ns: List<&2, Bd.Want>, +hs: Hm.Homes<Wk.Seen<TO>>, +k: Nat, +ts: List<&2, Nt.Home>, +st: Eng(TR, TO, TL), +n: Op.Seed<TR>, +h: Op.Ops(TO, TL), a: Asked(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, st, n, h)) ->
  Asked(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, State(TR, TO, TL, Wk.Walk.if(~Eng(TR, TO, TL), ~TO, ~hom, ~(s => h => Co.Engine.get(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, s, h)), has, i, p, ns, hs, k, ts, st)), n, h):
  match has:
    case True{}:
      a
    case False{}:
      asked.eq(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, State(TR, TO, TL, Wk.Walk.got(~Eng(TR, TO, TL), ~TO, ~hom, Co.Engine.get(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, st, i), i, p, ns, hs, k, ts)), Op.Got.state(TR, TO, TL, Co.Engine.get(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, st, i)), n, h, got.state(~TR, ~TO, ~TL, ~hom, Co.Engine.get(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, st, i), i, p, ns, hs, k, ts), asked.get(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, st, i, n, h, a))

def round.asked(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, js: List<&2, Bd.Want>, w: Walk(TR, TO, TL), +n: Op.Seed<TR>, +h: Op.Ops(TO, TL), a: Asked(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, State(TR, TO, TL, w), n, h)) -> Asked(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, State(TR, TO, TL, Wk.Walk.round(~Eng(TR, TO, TL), ~TO, ~hom, ~(s => h => Co.Engine.get(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, s, h)), js, w)), n, h):
  match js w:
    case Nil{} Wk.Walk{_, _, _, _, _}:
      a
    case Con{Bd.Want{+i, +p}, +rest} Wk.Walk{+ns, +hs, +k, +ts, +st}:
      round.asked(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, Wk.Walk.if(~Eng(TR, TO, TL), ~TO, ~hom, ~(s => h => Co.Engine.get(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, s, h)), Wk.Homes.has(Wk.Seen<TO>, i, hs), i, p, ns, hs, k, ts, st), n, h, if.asked(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Wk.Homes.has(Wk.Seen<TO>, i, hs), i, p, ns, hs, k, ts, st, n, h, a))

# FACT: a walk only asks
def go.asked(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, f: Nat, w: Walk(TR, TO, TL), +n: Op.Seed<TR>, +h: Op.Ops(TO, TL), a: Asked(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, State(TR, TO, TL, w), n, h)) -> Asked(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, State(TR, TO, TL, Wk.Walk.go(~Eng(TR, TO, TL), ~TO, ~hom, ~(s => h => Co.Engine.get(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, s, h)), f, w)), n, h):
  match f w:
    case 0n Wk.Walk{_, _, _, _, _}:
      a
    case 1n+_ Wk.Walk{Nil{}, _, _, _, _}:
      a
    case 1n+(+m) Wk.Walk{Con{+x, +ns}, +hs, +k, +ts, +st}:
      +w1 = {Wk.Walk{Nil{}, hs, k, ts, st} : Walk(TR, TO, TL)}
      go.asked(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, m, Wk.Walk.round(~Eng(TR, TO, TL), ~TO, ~hom, ~(s => h => Co.Engine.get(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, s, h)), Con{x, ns}, w1), n, h, round.asked(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Con{x, ns}, w1, n, h, a))

# The defs that changed
# ---------------------

def Loss.state(-R: Data, -O: Data, -L: Data, r: Co.Loss<Co.Engine<R, O, L>, O>) -> Eng(R, O, L):
  match r:
    case Co.Loss{w, _}:
      State(R, O, L, w)

def loss.got(~TR: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, g: Wk.Got<Eng(TR, TO, TL), TO>, +i: Nt.Home, +o: TO, +k: Nat, +p: Maybe<&2, Nt.Home>, +js: List<&2, Bd.Want>, +hs: Hm.Homes<Wk.Seen<TO>>, +m: Nat, +ts: List<&2, Nt.Home>, +ls: List<&2, Nt.Home>) -> {Loss.state(TR, TO, TL, Co.Loss.got(~Co.Engine<TR, TO, TL>, ~TO, ~hom, ~nam, ~Nt.Home.is_eq, g, i, o, k, p, js, hs, m, ts, ls)) == Op.Got.state(TR, TO, TL, g) : Eng(TR, TO, TL)}:
  match g:
    case Wk.Got{Some{Wk.Out{_, _, _}}, _}:
      {==}
    case Wk.Got{None{}, _}:
      {==}

def loss.again(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~emp: TR -> TL, m: Maybe<&2, Wk.Seen<TO>>, +i: Nt.Home, r: Co.Loss<Co.Engine<TR, TO, TL>, TO>, +n: Op.Seed<TR>, +h: Op.Ops(TO, TL), a: Asked(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Loss.state(TR, TO, TL, r), n, h)) -> Asked(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Loss.state(TR, TO, TL, Co.Loss.again(~Co.Engine<TR, TO, TL>, ~TO, ~hom, ~nam, ~Nt.Home.is_eq, ~(s => i => Co.Engine.get(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, s, i)), m, i, r)), n, h):
  match m r:
    case Some{Wk.Seen{+o, +k, +p}} Co.Loss{Wk.Walk{+js, +hs, +c, +ts, +st}, +ls}:
      asked.eq(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Loss.state(TR, TO, TL, Co.Loss.got(~Co.Engine<TR, TO, TL>, ~TO, ~hom, ~nam, ~Nt.Home.is_eq, Co.Engine.get(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, st, i), i, o, k, p, js, hs, c, ts, ls)), Op.Got.state(TR, TO, TL, Co.Engine.get(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, st, i)), n, h, loss.got(~TR, ~TO, ~TL, ~hom, ~nam, Co.Engine.get(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, st, i), i, o, k, p, js, hs, c, ts, ls), asked.get(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, st, i, n, h, a))
    case None{} Co.Loss{_, _}:
      a

def loss.home(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~emp: TR -> TL, +i: Nt.Home, +r: Co.Loss<Co.Engine<TR, TO, TL>, TO>, +n: Op.Seed<TR>, +h: Op.Ops(TO, TL), a: Asked(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Loss.state(TR, TO, TL, r), n, h)) -> Asked(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Loss.state(TR, TO, TL, Co.Loss.home(~Co.Engine<TR, TO, TL>, ~TO, ~hom, ~nam, ~Nt.Home.is_eq, ~(s => i => Co.Engine.get(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, s, i)), i, r)), n, h):
  loss.again(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~nam, ~emp, Hm.Homes.get(Wk.Seen<TO>, i, Co.Loss.homes(Co.Engine<TR, TO, TL>, TO, r)), i, r, n, h, a)

def loss.all(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~emp: TR -> TL, ks: List<&2, Name()>, +r: Co.Loss<Co.Engine<TR, TO, TL>, TO>, +n: Op.Seed<TR>, +h: Op.Ops(TO, TL), a: Asked(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Loss.state(TR, TO, TL, r), n, h)) -> Asked(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Loss.state(TR, TO, TL, Co.Loss.all(~Co.Engine<TR, TO, TL>, ~TO, ~hom, ~nam, ~Nt.Home.is_eq, ~(s => h => Co.Engine.get(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, s, h)), ks, r)), n, h):
  match ks:
    case Nil{}:
      a
    case Con{+k, +rest}:
      +c = {Nt.Home.def{Nt.Side.call{}, k} : Nt.Home}
      +v = {Nt.Home.def{Nt.Side.value{}, k} : Nt.Home}
      +t = {Nt.Home.def{Nt.Side.tree{}, k} : Nt.Home}
      +r1 = Co.Loss.home(~Co.Engine<TR, TO, TL>, ~TO, ~hom, ~nam, ~Nt.Home.is_eq, ~(s => t => Co.Engine.get(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, s, t)), t, r)
      +r2 = Co.Loss.home(~Co.Engine<TR, TO, TL>, ~TO, ~hom, ~nam, ~Nt.Home.is_eq, ~(s => v => Co.Engine.get(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, s, v)), v, r1)
      loss.all(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~nam, ~emp, rest, Co.Loss.home(~Co.Engine<TR, TO, TL>, ~TO, ~hom, ~nam, ~Nt.Home.is_eq, ~(s => c => Co.Engine.get(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, s, c)), c, r2), n, h, loss.home(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~nam, ~emp, c, r2, n, h, loss.home(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~nam, ~emp, v, r1, n, h, loss.home(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~nam, ~emp, t, r, n, h, a))))

# The homes in doubt
# ------------------

def gone.if(-TR: Data, -TO: Data, -TL: Data, b: Bool, +i: Nt.Home, +hs: Hm.Homes<Wk.Seen<TO>>, +ts: List<&2, Nt.Home>, +st: Eng(TR, TO, TL), -next: Hm.Homes<Wk.Seen<TO>> -> List<&2, Nt.Home> -> Walk(TR, TO, TL), all: (@+u: Hm.Homes<Wk.Seen<TO>> -> @+ns: List<&2, Nt.Home> -> {State(TR, TO, TL, next(u, ns)) == st : Eng(TR, TO, TL)})) -> {State(TR, TO, TL, Co.Homes.gone.if(Co.Engine<TR, TO, TL>, TO, b, i, hs, ts, next)) == st : Eng(TR, TO, TL)}:
  match b:
    case True{}:
      all(Hm.Homes.set(Wk.Seen<TO>, i, None{}, hs))(Con{i, ts})
    case False{}:
      all(hs)(ts)

def gone(-TR: Data, -TO: Data, -TL: Data, ds: List<&2, Nt.Home>, +qs: Hm.Homes<Unit>, +hs: Hm.Homes<Wk.Seen<TO>>, +k: Nat, +ts: List<&2, Nt.Home>, +st: Eng(TR, TO, TL)) -> {State(TR, TO, TL, Co.Homes.gone(Co.Engine<TR, TO, TL>, TO, ds, qs, hs, k, ts, st)) == st : Eng(TR, TO, TL)}:
  match ds:
    case Nil{}:
      {==}
    case Con{+i, +rest}:
      gone.if(TR, TO, TL, Wk.Homes.has(Unit, i, qs), i, hs, ts, st, u => ns => Co.Homes.gone(Co.Engine<TR, TO, TL>, TO, rest, qs, u, k, ns, st), +u => +ns => gone(TR, TO, TL, rest, qs, u, k, ns, st))

def held(-TR: Data, -TO: Data, -TL: Data, r: Co.Hold<TO>, +ds: List<&2, Nt.Home>, +st: Eng(TR, TO, TL)) -> {State(TR, TO, TL, Co.Reach.held(Co.Engine<TR, TO, TL>, TO, r, ds, st)) == st : Eng(TR, TO, TL)}:
  match r:
    case Co.Hold{_, +hs, +k, +qs, +ts}:
      gone(TR, TO, TL, ds, qs, hs, k, ts, st)

def doubt(~TR: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, d: Co.Doubt, +ss: List<&2, Nt.Home>, +hs: Hm.Homes<Wk.Seen<TO>>, +k: Nat, +ts: List<&2, Nt.Home>, +st: Eng(TR, TO, TL)) -> {State(TR, TO, TL, Co.Reach.doubt(~Co.Engine<TR, TO, TL>, ~TO, ~hom, ~nam, ~(s => Co.Engine.users(TR, TO, TL, s)), d, ss, hs, k, ts, st)) == st : Eng(TR, TO, TL)}:
  match d:
    case Co.Doubt{_, +qs, +ds}:
      held(TR, TO, TL, Co.Hold.all(~TO, ~hom, ~nam, ds, Co.Engine.users(TR, TO, TL, st), Co.Hold.go(~TO, ~hom, Nu.n32(), Co.Hold{Bd.Homes.wants(ss, None{}, Nil{}), hs, k, qs, ts})), ds, st)

# FACT: this part of the search does not touch the engine
def lose(~TR: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, w: Walk(TR, TO, TL), +ls: List<&2, Nt.Home>, +ss: List<&2, Nt.Home>) -> {State(TR, TO, TL, Co.Reach.lose(~Co.Engine<TR, TO, TL>, ~TO, ~hom, ~nam, ~Nt.Home.is_eq, ~(s => Co.Engine.users(TR, TO, TL, s)), w, ls, ss)) == State(TR, TO, TL, w) : Eng(TR, TO, TL)}:
  match w:
    case Wk.Walk{_, +hs, +k, +ts, +st}:
      doubt(~TR, ~TO, ~TL, ~hom, ~nam, Co.Doubt.go(~TO, ~hom, ~Nt.Home.is_eq, Nu.n32(), hs, Co.Doubt{ls, Hm.Homes.none(Unit), Nil{}}), ss, hs, k, ts, st)

# The search
# ----------

# f: the rounds of the walk
def loss.reach(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~emp: TR -> TL, +f: U32, r: Co.Loss<Co.Engine<TR, TO, TL>, TO>, +ss: List<&2, Nt.Home>, +n: Op.Seed<TR>, +h: Op.Ops(TO, TL), a: Asked(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Loss.state(TR, TO, TL, r), n, h)) -> Asked(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, State(TR, TO, TL, Co.Loss.reach(~Co.Engine<TR, TO, TL>, ~TO, ~hom, ~nam, ~Nt.Home.is_eq, ~(s => h => Co.Engine.get(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, s, h)), ~(s => Co.Engine.users(TR, TO, TL, s)), f, r, ss)), n, h):
  match r:
    case Co.Loss{+w, +ls}:
      +v = Wk.Walk.go(~Eng(TR, TO, TL), ~TO, ~hom, ~(s => h => Co.Engine.get(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, s, h)), U32.to_nat(f), w)
      asked.eq(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, State(TR, TO, TL, Co.Reach.lose(~Co.Engine<TR, TO, TL>, ~TO, ~hom, ~nam, ~Nt.Home.is_eq, ~(s => Co.Engine.users(TR, TO, TL, s)), v, ls, ss)), State(TR, TO, TL, v), n, h, lose(~TR, ~TO, ~TL, ~hom, ~nam, v, ls, ss), go.asked(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, U32.to_nat(f), w, n, h, a))

def next(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~emp: TR -> TL, +f: U32, la: Co.Last<TO, TL>, +st: Eng(TR, TO, TL), +ss: List<&2, Nt.Home>, +n: Op.Seed<TR>, +h: Op.Ops(TO, TL), a: Asked(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, st, n, h)) -> Asked(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, State(TR, TO, TL, Co.Reach.next(~Co.Engine<TR, TO, TL>, ~TO, ~TL, ~hom, ~nam, ~Nt.Home.is_eq, ~(s => h => Co.Engine.get(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, s, h)), ~(s => Co.Engine.users(TR, TO, TL, s)), f, la, st, ss)), n, h):
  match la:
    case Co.Last{_, +hs, +k, +ps, _, +ch}:
      +r = {Co.Loss{Wk.Walk{Bd.Homes.wants(ss, None{}, Nil{}), hs, k, Nil{}, st}, Co.Homes.below(~TO, ~Nt.Home.is_eq, Be.Homes.minus(ps, Be.Homes.list(ss, Hm.Homes.none(Unit)), Nil{}), None{}, hs, Nil{})} : Co.Loss<Co.Engine<TR, TO, TL>, TO>}
      loss.reach(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~nam, ~emp, f, Co.Loss.all(~Co.Engine<TR, TO, TL>, ~TO, ~hom, ~nam, ~Nt.Home.is_eq, ~(s => h => Co.Engine.get(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, s, h)), Co.Picked.names(ch), r), ss, n, h, loss.all(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~nam, ~emp, Co.Picked.names(ch), r, n, h, a))

# LAW: the search of the engine only asks for objects
def La.the_search_only_asks(lim, TR, TO, TL, mk, hom, nam, emp, n, h, ss):
  next(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~nam, ~emp, 4294967295, Co.Engine.last(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), ss, n, h, asked.none(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, n, h))
