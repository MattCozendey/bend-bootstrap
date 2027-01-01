# The pair starts its roles
# =========================
#
# The first half of Facts (2) of top_facts.bend, for the F of top_state.bend: the bodies of a row that starts are there, the steps that start are fine, and each body goes once. Each FACT uses
# the state once.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../shared/target.bend as T
import ../../shared/reach.bend as R
import ../Model/host.bend as H
import ../body.bend as B
import ../instances.bend as I
import ../role.bend as Ro
import ../link.bend as L
import ../nest.bend as N
import ./top_text.bend as X
import ./top_heap.bend as He
import ./top_full.bend as Fu
import ./top_facts.bend as Fa
import ./top_fair.bend as Fr
import ./top_take.bend as Tk
import ./top_state.bend as S
import ./top_there.bend as Th
import ./top_once.bend as On
import ./link/inv.bend as In
import ./link/whole.bend as W
import ./link/free.bend as Free
import ./link/rows.bend as Rs
import ./link/row_start.bend as Rw
import ./link/roles.bend as Rk
import ./link/pair_state.bend as Ps
import ./link/pair_law.bend as Pl
import ./link/pair_parts.bend as Pp
import ./link/pair_step.bend as St
import ./link/pair_sight.bend as Sh

# The pair with its parts
# -----------------------

def Rows() -> Data:
  Maybe<&2, List<&2, Ro.Say<L.Body>>>

def Heap() -> Data:
  N.Heap<T.Bytes()>

# the links while the roles start
def l2(+l: L.Link) -> L.Link:
  Pp.Launch.link(L.Link.launch(L.Link.clean(l), L.Who.two{}))

def l1(+l: L.Link) -> L.Link:
  Pp.Launch.link(L.Link.launch(l2(l), L.Who.one{}))

def h2(+l: L.Link, hb: N.Held, h: Heap()) -> N.Held:
  N.Held.start(St.Launch.row(L.Link.launch(L.Link.clean(l), L.Who.two{})), hb, h)

def h1(+l: L.Link, ha: N.Held, h: Heap()) -> N.Held:
  N.Held.start(St.Launch.row(L.Link.launch(l2(l), L.Who.one{})), ha, h)

def two.is(+a: I.X, +b: I.X, +l: L.Link, +h: Heap(), +ha: N.Held, +hb: N.Held, +cs: List<&2, N.Choice>) -> {N.Both.two(~I.X, ~I.X, Fa.cleaned(N.Both{a, b, l, h, ha, hb, cs})) == N.Both{a, b, l2(l), h, ha, h2(l, hb, h), cs} : X.P()}:
  St.launch.is.two(~I.X, ~I.X, L.Link.launch(L.Link.clean(l), L.Who.two{}), a, b, L.Link.clean(l), h, ha, hb, cs)

def started.is(+a: I.X, +b: I.X, +l: L.Link, +h: Heap(), +ha: N.Held, +hb: N.Held, +cs: List<&2, N.Choice>) -> {Fa.started(N.Both{a, b, l, h, ha, hb, cs}) == N.Both{a, b, l1(l), h, h1(l, ha, h), h2(l, hb, h), cs} : X.P()}:
  %Equal.sym(X.P(), N.Both.two(~I.X, ~I.X, Fa.cleaned(N.Both{a, b, l, h, ha, hb, cs})), N.Both{a, b, l2(l), h, ha, h2(l, hb, h), cs}, two.is(a, b, l, h, ha, hb, cs)) : {N.Both.one(~I.X, ~I.X, _) == N.Both{a, b, l1(l), h, h1(l, ha, h), h2(l, hb, h), cs} : X.P()}
  St.launch.is.one(~I.X, ~I.X, L.Link.launch(l2(l), L.Who.one{}), a, b, l2(l), h, ha, h2(l, hb, h), cs)

# While the roles start
# ---------------------

def Stage(+r: Ro.Run, +ns: B.Names, +cap: Nat, +t: Ro.Talk, +a: I.X, +b: I.X, +l: L.Link, +h: Heap(), +ha: N.Held, +hb: N.Held) -> Type:
  St.Stage(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, 1n, None{}, Tk.env(r, ns, cap), t, a, b, l, h, ha, hb)

def covers() -> K.P2(Unit, K.P2(Unit, Unit)):
  (Unit{}, (Unit{}, Unit{}))

def Full(+l: L.Link, +h: Heap()) -> Bool:
  L.Link.is_full(l) || N.Heap.is_full(T.Bytes(), h)

def clean.full(+l: L.Link, +h: Heap(), hf: {Full(l, h) == False{} : Bool}) -> {St.full(L.Link.clean(l), h) == False{} : Bool}:
  %Equal.sym(U32, Fu.top(L.Link.clean(l)), Fu.top(l), Fu.clean(l)) : {U32.is_eq(_, 4294967295) || N.Heap.is_full(T.Bytes(), h) == False{} : Bool}
  hf

def Seen(+r: Ro.Run, +ns: B.Names, +cap: Nat, +t: Ro.Talk, +a: I.X, +b: I.X, +l: L.Link, +h: Heap(), +ha: N.Held, +hb: N.Held) -> Type:
  Sh.Sight(l) & Stage(r, ns, cap, t, a, b, l, h, ha, hb)

def seen(+r: Ro.Run, +ns: B.Names, +cap: Nat, +t: Ro.Talk, +a: I.X, +b: I.X, +l: L.Link, +h: Heap(), +ha: N.Held, +hb: N.Held, +ta: Ro.Talk, +tb: Ro.Talk, g: St.Right(Unit, Tk.env(r, ns, cap), t, l, h, ta, tb),
  z: St.Side_a(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, l, 1n, 1n, None{}, Tk.env(r, ns, cap), a, ha, ta) & St.Side_b(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, l, 1n, 1n, None{}, Tk.env(r, ns, cap), b, hb, tb)) -> Seen(r, ns, cap, t, a, b, l, h, ha, hb):
  match g:
    case Tuple{g1, Tuple{+e, _}}: (e, (ta, (tb, (g1, z))))

def second(-P: Data, -B: Type, h: P & B) -> B:
  (_, b) = h
  b

# the state that is no longer full or not
def opened(+r: Ro.Run, +ns: B.Names, +cap: Nat, +cs: List<&2, N.Choice>, +t: Ro.Talk, +a: I.X, +b: I.X, +l: L.Link, +h: Heap(), +ha: N.Held, +hb: N.Held, +cz: List<&2, N.Choice>, hf: {St.full(l, h) == False{} : Bool},
  s: St.Known(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, 1n, 1n, None{}, cs, Unit, Tk.env(r, ns, cap), t, N.Both{a, b, l, h, ha, hb, cz})) -> Seen(r, ns, cap, t, a, b, l, h, ha, hb):
  match s:
    case Tuple{+ta, Tuple{+tb, Tuple{g, Tuple{_, Tuple{_, z}}}}}: seen(r, ns, cap, t, a, b, l, h, ha, hb, ta, tb, St.good.open(St.full(l, h), St.Right(Unit, Tk.env(r, ns, cap), t, l, h, ta, tb), hf, g), z)

# before the first start, with what main sees
def stage.seen(+r: Ro.Run, +ns: B.Names, +cap: Nat, +cs: List<&2, N.Choice>, +t: Ro.Talk, +a: I.X, +b: I.X, +l: L.Link, +h: Heap(), +ha: N.Held, +hb: N.Held, +cz: List<&2, N.Choice>, hf: {Full(l, h) == False{} : Bool},
  s: Tk.Known(1n, r, ns, cap, cs, t, N.Both{a, b, l, h, ha, hb, cz})) -> Seen(r, ns, cap, t, a, b, L.Link.clean(l), h, ha, hb):
  opened(r, ns, cap, cs, t, a, b, L.Link.clean(l), h, ha, hb, cz, clean.full(l, h, hf),
    St.cleaned(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, N.Both{a, b, l, h, ha, hb, cz}, l, 1n, None{}, cs, Unit, Tk.env(r, ns, cap), t, St.less(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, 1n, None{}, cs, Unit, Tk.env(r, ns, cap), t, N.Both{a, b, l, h, ha, hb, cz}, s)))

def stage.none(+r: Ro.Run, +ns: B.Names, +cap: Nat, +cs: List<&2, N.Choice>, +t: Ro.Talk, +a: I.X, +b: I.X, +l: L.Link, +h: Heap(), +ha: N.Held, +hb: N.Held, +cz: List<&2, N.Choice>, hf: {Full(l, h) == False{} : Bool},
  s: Tk.Known(1n, r, ns, cap, cs, t, N.Both{a, b, l, h, ha, hb, cz})) -> Stage(r, ns, cap, t, a, b, L.Link.clean(l), h, ha, hb):
  second(Sh.Sight(L.Link.clean(l)), Stage(r, ns, cap, t, a, b, L.Link.clean(l), h, ha, hb), stage.seen(r, ns, cap, cs, t, a, b, l, h, ha, hb, cz, hf, s))

def first(-A: Type, -P: Data, h: A & P) -> A:
  (a, _) = h
  a

# after the start of the helper
def stage.two(+r: Ro.Run, +ns: B.Names, +cap: Nat, +t: Ro.Talk, +a: I.X, +b: I.X, +l: L.Link, +h: Heap(), +ha: N.Held, +hb: N.Held, s: Stage(r, ns, cap, t, a, b, L.Link.clean(l), h, ha, hb)) -> Stage(r, ns, cap, t, a, b, l2(l), h, ha, h2(l, hb, h)):
  first(Stage(r, ns, cap, t, a, b, l2(l), h, ha, h2(l, hb, h)), St.No.word(l2(l), L.Who.two{}), St.launch.two(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, 1n, None{}, Tk.env(r, ns, cap), t, a, b, L.Link.clean(l), h, ha, hb, covers(), s))

# after the start of main
def stage.one(+r: Ro.Run, +ns: B.Names, +cap: Nat, +t: Ro.Talk, +a: I.X, +b: I.X, +l: L.Link, +h: Heap(), +ha: N.Held, +hb: N.Held, s: Stage(r, ns, cap, t, a, b, l2(l), h, ha, h2(l, hb, h))) ->
  Stage(r, ns, cap, t, a, b, l1(l), h, h1(l, ha, h), h2(l, hb, h)):
  first(Stage(r, ns, cap, t, a, b, l1(l), h, h1(l, ha, h), h2(l, hb, h)), St.No.word(l1(l), L.Who.one{}), St.launch.one(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, 1n, None{}, Tk.env(r, ns, cap), t, a, b, l2(l), h, ha, h2(l, hb, h), covers(), s))

# The bodies of the rows
# ----------------------

def stage.there(+r: Ro.Run, +ns: B.Names, +cap: Nat, +t: Ro.Talk, +a: I.X, +b: I.X, +l: L.Link, +h: Heap(), +ha: N.Held, +hb: N.Held, +w: L.Who, hw: Rk.is.role(w), s: Stage(r, ns, cap, t, a, b, l, h, ha, hb)) -> Fa.Launch.is_there(L.Link.launch(l, w), h):
  match s:
    case Tuple{+ta, Tuple{+tb, Tuple{g, _}}}: Th.proven()(Tk.env(r, ns, cap))(t)(l)(h)(ta)(tb)(w)(hw)(g)

def There.two(x: X.P()) -> Type:
  match x:
    case N.Both{+a, +b, +l, +h, +ha, +hb, +cs}: Fa.Launch.is_there(L.Link.launch(Fa.link(Fa.cleaned(N.Both{a, b, l, h, ha, hb, cs})), L.Who.two{}), h)

def There.one(x: X.P()) -> Type:
  match x:
    case N.Both{+a, +b, +l, +h, +ha, +hb, +cs}: Fa.Launch.is_there(L.Link.launch(Fa.link(N.Both.two(~I.X, ~I.X, Fa.cleaned(N.Both{a, b, l, h, ha, hb, cs}))), L.Who.one{}), h)

def Has.room(+x: X.P()) -> Data:
  {Fa.is_full(x) == False{} : Bool}

# FACT
def there.two(+r: Ro.Run, +ns: B.Names, +cap: Nat, +cs: List<&2, N.Choice>, +t: Ro.Talk, x: X.P(), hf: Has.room(x), s: Tk.Known(1n, r, ns, cap, cs, t, x)) -> There.two(x):
  match x hf s:
    case N.Both{+a, +b, +l, +h, +ha, +hb, +cz} hf1 s1: stage.there(r, ns, cap, t, a, b, L.Link.clean(l), h, ha, hb, L.Who.two{}, Unit{}, stage.none(r, ns, cap, cs, t, a, b, l, h, ha, hb, cz, hf1, s1))

# FACT
def there.one(+r: Ro.Run, +ns: B.Names, +cap: Nat, +cs: List<&2, N.Choice>, +t: Ro.Talk, x: X.P(), hf: Has.room(x), s: Tk.Known(1n, r, ns, cap, cs, t, x)) -> There.one(x):
  match x hf s:
    case N.Both{+a, +b, +l, +h, +ha, +hb, +cz} hf1 s1:
      %Equal.sym(X.P(), N.Both.two(~I.X, ~I.X, Fa.cleaned(N.Both{a, b, l, h, ha, hb, cz})), N.Both{a, b, l2(l), h, ha, h2(l, hb, h), cz}, two.is(a, b, l, h, ha, hb, cz)) : Fa.Launch.is_there(L.Link.launch(Fa.link(_), L.Who.one{}), h)
      stage.there(r, ns, cap, t, a, b, l2(l), h, ha, h2(l, hb, h), L.Who.one{}, Unit{}, stage.two(r, ns, cap, t, a, b, l, h, ha, hb, stage.none(r, ns, cap, cs, t, a, b, l, h, ha, hb, cz, hf1, s1)))

# The bodies that go
# ------------------

def stage.once(+r: Ro.Run, +ns: B.Names, +cap: Nat, +t: Ro.Talk, +a: I.X, +b: I.X, +l: L.Link, +h: Heap(), +ha: N.Held, +hb: N.Held, s: Stage(r, ns, cap, t, a, b, l, h, ha, hb)) -> He.Once(Fa.Out.gone(L.Link.out_of(l, False{}))):
  match s:
    case Tuple{+ta, Tuple{+tb, Tuple{g, _}}}: On.proven()(Tk.env(r, ns, cap))(t)(l)(h)(ta)(tb)(g)

def stage.all(+r: Ro.Run, +ns: B.Names, +cap: Nat, +cs: List<&2, N.Choice>, +t: Ro.Talk, +a: I.X, +b: I.X, +l: L.Link, +h: Heap(), +ha: N.Held, +hb: N.Held, +cz: List<&2, N.Choice>, hf: {Full(l, h) == False{} : Bool}, s: Tk.Known(1n, r, ns, cap, cs, t, N.Both{a, b, l, h, ha, hb, cz})) ->
  Stage(r, ns, cap, t, a, b, l1(l), h, h1(l, ha, h), h2(l, hb, h)):
  stage.one(r, ns, cap, t, a, b, l, h, ha, hb, stage.two(r, ns, cap, t, a, b, l, h, ha, hb, stage.none(r, ns, cap, cs, t, a, b, l, h, ha, hb, cz, hf, s)))

# FACT
def once(+r: Ro.Run, +ns: B.Names, +cap: Nat, +cs: List<&2, N.Choice>, +t: Ro.Talk, x: X.P(), hf: Has.room(x), s: Tk.Known(1n, r, ns, cap, cs, t, x)) -> He.Once(Fa.gone(x)):
  match x hf s:
    case N.Both{+a, +b, +l, +h, +ha, +hb, +cz} hf1 s1:
      %Equal.sym(X.P(), Fa.started(N.Both{a, b, l, h, ha, hb, cz}), N.Both{a, b, l1(l), h, h1(l, ha, h), h2(l, hb, h), cz}, started.is(a, b, l, h, ha, hb, cz)) : He.Once(Fa.Out.gone(L.Link.out_of(Fa.link(_), False{})))
      stage.once(r, ns, cap, t, a, b, l1(l), h, h1(l, ha, h), h2(l, hb, h), stage.all(r, ns, cap, cs, t, a, b, l, h, ha, hb, cz, hf1, s1))

# The steps that start
# --------------------

# a role that ended does not run
def alive.at(+f: Rs.Fix, +a: Ro.Talk, +b: Ro.Talk, +v: L.Who, h: Ps.Mid(f, a, b)) -> St.Alive(Rs.Fix.l0(f), v):
  match h:
    case Tuple{Tuple{_, Tuple{Tuple{+fl, _}, _}}, _}:
      St.dead.runs(Rs.Fix.l0(f), Rs.Fix.d(f), Rs.Fix.g(f), v, Free.fine.spots(Rs.Fix.l0(f), Rw.base(f), Nil{}, 0n, 0n, fl))

def alive(+r: Ro.Run, +ns: B.Names, +cap: Nat, +t: Ro.Talk, +l: L.Link, h: Heap(), +a: Ro.Talk, +b: Ro.Talk, +v: L.Who, g: Pp.Good(Tk.env(r, ns, cap), t, l, h, a, b)) -> St.Alive(l, v):
  match h g:
    case N.Heap{+names, +bs} Tuple{+d, Tuple{+x, Tuple{+z, Tuple{+o, Tuple{m, _}}}}}: alive.at(Pp.fix(Tk.env(r, ns, cap), t, l, N.Heap{names, bs}, d, x, z, o), a, b, v, m)

def pulse.some(m: Maybe<&2, H.Pulse<I.X>>, +r: Ro.Run, +main: Bool, +ns: B.Names, +t: Ro.Talk, -next: I.X -> Ro.Talk -> Type, h: Ro.Pulse.is_right(~I.X, ~I.read, m, r, main, Pl.free(), ns, t, next)) -> {Maybe.is_some(&2, H.Pulse<I.X>, m) == True{} : Bool}:
  match m h:
    case Some{_} _: {==}
    case None{} no: Empty.absurd({False{} == True{} : Bool}, no)

def busy.some(+w: L.Who, +r: Ro.Run, +main: Bool, +ns: B.Names, +a: I.X, +row: T.Bytes(), +u: Ro.Talk, h: Sigma<Nat, j => Pl.In(0n, None{}, j) & Ro.Pulse.is_right(~I.X, ~I.read, I.step(Fa.live(w), False{}, a, row), r, main, Pl.free(), ns, u, y => v => S.Goes(j, r, main, ns, y, v))>) ->
  {Maybe.is_some(&2, H.Pulse<I.X>, I.step(Fa.live(w), False{}, a, row)) == True{} : Bool}:
  match h:
    case Tuple{+j, Tuple{_, z}}: pulse.some(I.step(Fa.live(w), False{}, a, row), r, main, ns, u, y => v => S.Goes(j, r, main, ns, y, v), z)

def Fine(+w: L.Who, p: Bool, +a: I.X, h: N.Held) -> Data:
  match h:
    case N.Held{_, +row}: {Bool.not(p) || Maybe.is_some(&2, H.Pulse<I.X>, I.step(Fa.live(w), False{}, a, row)) == True{} : Bool}

# d: whether the role ended, p: whether it runs
def side(+w: L.Who, d: Bool, p: Bool, +r: Ro.Run, +main: Bool, +ns: B.Names, +cap: Nat, +a: I.X, h: N.Held, +u: Ro.Talk, al: {d && p == False{} : Bool}, s: Pl.Does(~I.X, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, d, p, 1n, 1n, None{}, r, main, Pl.free(), ns, a, h, u)) -> Fine(w, p, a, h):
  match d p h al s:
    case True{} True{} N.Held{+lent, +row} no _: K.ft(Fine(w, True{}, a, N.Held{lent, row}), no)
    case True{} False{} N.Held{_, _} _ _: {==}
    case False{} False{} N.Held{_, _} _ _: {==}
    case False{} True{} N.Held{+lent, +row} _ Tuple{+el, b}: busy.some(w, r, main, ns, a, row, u, St.busy.step(~I.X, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, 1n, 0n, {==}, None{}, r, main, Pl.free(), ns, a, Unit{}, row, u, 0n, Fa.live(w), False{}, lent, el, Pl.free(), cap, 0n, Unit{}, Unit{}, b))

def stage.fine(w: L.Who, +r: Ro.Run, +ns: B.Names, +cap: Nat, +t: Ro.Talk, +a: I.X, +b: I.X, +l: L.Link, +h: Heap(), ha: N.Held, hb: N.Held, +cs: List<&2, N.Choice>, hw: Rk.is.role(w), s: Stage(r, ns, cap, t, a, b, l, h, ha, hb)) -> Fa.Runs.fine(N.Both{a, b, l, h, ha, hb, cs}, w):
  match w ha hb hw s:
    case L.Who.out{} +ha1 +hb1 no _: Empty.absurd(Fa.Runs.fine(N.Both{a, b, l, h, ha1, hb1, cs}, L.Who.out{}), no)
    case L.Who.one{} N.Held{+la, +ra} N.Held{+lb, +rb} _ Tuple{+ta, Tuple{+tb, Tuple{g, Tuple{sa, _}}}}:
      side(L.Who.one{}, In.s.dead(l, L.Who.one{}), In.s.runs(l, L.Who.one{}), r, True{}, ns, cap, a, N.Held{la, ra}, ta, alive(r, ns, cap, t, l, h, ta, tb, L.Who.one{}, g), sa)
    case L.Who.two{} N.Held{+la, +ra} N.Held{+lb, +rb} _ Tuple{+ta, Tuple{+tb, Tuple{g, Tuple{_, sb}}}}:
      side(L.Who.two{}, In.s.dead(l, L.Who.two{}), In.s.runs(l, L.Who.two{}), r, False{}, ns, cap, b, N.Held{lb, rb}, tb, alive(r, ns, cap, t, l, h, ta, tb, L.Who.two{}, g), sb)

# FACT
def fine(+w: L.Who, +hw: Rk.is.role(w), +r: Ro.Run, +ns: B.Names, +cap: Nat, +cs: List<&2, N.Choice>, +t: Ro.Talk, x: X.P(), hf: Has.room(x), s: Tk.Known(1n, r, ns, cap, cs, t, x)) -> Fa.Runs.fine(Fa.started(x), w):
  match x hf s:
    case N.Both{+a, +b, +l, +h, +ha, +hb, +cz} hf1 s1:
      %Equal.sym(X.P(), Fa.started(N.Both{a, b, l, h, ha, hb, cz}), N.Both{a, b, l1(l), h, h1(l, ha, h), h2(l, hb, h), cz}, started.is(a, b, l, h, ha, hb, cz)) : Fa.Runs.fine(_, w)
      stage.fine(w, r, ns, cap, t, a, b, l1(l), h, h1(l, ha, h), h2(l, hb, h), cz, hw, stage.all(r, ns, cap, cs, t, a, b, l, h, ha, hb, cz, hf1, s1))
