# The whole run of the coordinator
# ================================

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
import ./top_says.bend as Sa
import ./top_all.bend as Al

# The second fact
# ---------------

def There(+x: X.P(), +w: L.Who, +l: L.Link) -> Type:
  Fa.Launch.is_there(L.Link.launch(l, w), N.Both.heap(~I.X, ~I.X, x))

def Rest(-F: Si.Bytes() -> X.P() -> Type, +rs: Si.Bytes(), +x: X.P()) -> Type:
  There(x, L.Who.two{}, Fa.link(Fa.cleaned(x))) & (There(x, L.Who.one{}, Fa.link(N.Both.two(~I.X, ~I.X, Fa.cleaned(x)))) & (Fa.Runs.fine(Fa.started(x), L.Who.one{}) & (Fa.Runs.fine(Fa.started(x), L.Who.two{}) &
    (He.Once(Fa.gone(x)) & Fa.Said.goes_on(F, rs, N.Both.say(~I.X, ~I.X, x, Nil{}, False{}))))))

def fact.two(-F: Si.Bytes() -> X.P() -> Type, h: Fa.Facts(F)) -> @+rs: Si.Bytes() -> @+x: X.P() -> F(rs)(x) -> Rest(F, rs, x):
  (_, two) = h
  two

# One step, for the fuel n
# ------------------------

def step(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, ~facts: Ma.FF(~Ctx, ~F), +n: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +c: Ctx,
  below: Si.Below(~Ctx, ~F, n), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b), h: Rest(F(c), Si.Run.rs(r), Ne.both(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{}))) ->
  Go.Goal(n, f, r, t, m, +o => Si.Says(f, o, Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Si.Run.rs(r), Si.qs(r)), a, b, To.Top.say(l, x)):
  (there2, h1) = h
  (there1, h2) = h1
  (+fine1, h3) = h2
  (+fine2, h4) = h3
  (+once, goes) = h4
  +y: Ne.Y = Ne.Y{ya, yb, l, z, la, ra, lb, rb}
  +e: {Fa.started(Ne.both(y, Nil{})) == Ne.both(Ne.started(y), Nil{}) : X.P()} = Ne.started.is(y, Nil{})
  Go.starts(y, n, f, r, t, m, x, a, b, +o => Si.Says(f, o, y, Si.Run.rs(r), Si.qs(r)), rel, there2,
    (%Ne.two.is(y, Nil{}) : Fa.Launch.is_there(L.Link.launch(Fa.link(_), L.Who.one{}), z); there1),
    (%e : Fa.Runs.fine(_, L.Who.one{}); fine1), (%e : Fa.Runs.fine(_, L.Who.two{}); fine2),
    +k => +le => +a2 => +b2 => +rel2 => Al.speaks(~Ctx, ~F, ~facts, y, k, f, r, t, m, x, a2, b2, c, +g => lg => below(g)(K.lt.le.lt(g, k, n, lg, le)), rel2,
      (%e : He.Once(Fa.Out.gone(L.Link.out_of(Fa.link(_), False{}))); once), (%Ne.say.is(y, Nil{}) : Fa.Said.goes_on(F(c), Si.Run.rs(r), _); goes)))

def says.at(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, ~facts: Ma.FF(~Ctx, ~F), +n: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act, y: Ne.Y, +c: Ctx,
  below: Si.Below(~Ctx, ~F, n), +rel: Re.Rel(y, t, m, x, a, b), keeps: F(c)(Si.Run.rs(r))(Ne.both(y, Nil{}))) -> Go.Goal(n, f, r, t, m, +o => Si.Says(f, o, y, Si.Run.rs(r), Si.qs(r)), a, b, To.Top.say(Ne.link(y), x)):
  match y:
    case Ne.Y{+ya, +yb, +l, +z, +la, +ra, +lb, +rb}:
      step(~Ctx, ~F, ~facts, n, f, r, t, m, x, a, b, ya, yb, l, z, la, ra, lb, rb, c, below, rel, fact.two(F(c), facts(c))(Si.Run.rs(r))(Ne.both(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{}))(keeps))

def says(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, ~facts: Ma.FF(~Ctx, ~F), +n: Nat, below: Si.Below(~Ctx, ~F, n)) -> Si.Sim(~Ctx, ~F, n):
  +f => +r => +t => +m => +x => +a => +b => +y => +c => rel => keeps => says.at(~Ctx, ~F, ~facts, n, f, r, t, m, x, a, b, y, c, below, rel, keeps)

# For all the fuel
# ----------------

def last.or(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, b: Bool, +g: Nat, +m: Nat, e: {Nat.is_eq(g, m) == b : Bool}, lt: {Nat.is_lt(g, 1n+m) == True{} : Bool}, here: Unit -> Si.Sim(~Ctx, ~F, m), under: {Nat.is_lt(g, m) == True{} : Bool} -> Si.Sim(~Ctx, ~F, g)) -> Si.Sim(~Ctx, ~F, g):
  match b:
    case False{}: under(K.lt.before(g, m, lt, e))
    case True{}:
      %Equal.sym(Nat, g, m, K.eq.nat(g, m, e)) : Si.Sim(~Ctx, ~F, _)
      here(Unit{})

def below(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, ~facts: Ma.FF(~Ctx, ~F), n: Nat) -> Si.Below(~Ctx, ~F, n):
  match n:
    case 0n: +g => lt => K.lt.zero(Si.Sim(~Ctx, ~F, g), g, lt)
    case 1n+(+m): +g => lt => last.or(~Ctx, ~F, Nat.is_eq(g, m), g, m, {==}, lt, u => says(~Ctx, ~F, ~facts, m, below(~Ctx, ~F, ~facts, m)), l => below(~Ctx, ~F, ~facts, m)(g)(l))

# LEMMA: from the same point both end in the same way
def sim(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, ~facts: Ma.FF(~Ctx, ~F), +n: Nat) -> Si.Sim(~Ctx, ~F, n):
  says(~Ctx, ~F, ~facts, n, below(~Ctx, ~F, ~facts, n))

def use.sim(+n: Nat) -> Si.Sim(~Unit, ~Si.use.F, n):
  sim(~Unit, ~Si.use.F, ~Ma.use.facts, n)
