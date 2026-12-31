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
import ./top_says.bend as Sa
import ./top_all.bend as Al

# The second fact
# ---------------

def There(+x: X.P(), +w: L.Who, +l: L.Link) -> Type:
  Fa.Launch.is_there(L.Link.launch(l, w), N.Both.heap(~I.X, ~I.X, x))

def Rest(-F: Si.Bytes() -> X.P() -> Type, +rs: Si.Bytes(), +x: X.P()) -> Type:
  There(x, L.Who.two{}, Fa.link(Fa.cleaned(x))) & (There(x, L.Who.one{}, Fa.link(N.Both.two(~I.X, ~I.X, Fa.cleaned(x)))) & (Fa.Runs.fine(Fa.started(x), L.Who.one{}) & (Fa.Runs.fine(Fa.started(x), L.Who.two{}) &
    (He.Once(Fa.gone(x)) & (@+is_last: Bool -> Fa.Said.goes_on(F, rs, N.Both.say(~I.X, ~I.X, x, Nil{}, is_last)))))))

def fact.two(-F: Si.Bytes() -> X.P() -> Type, h: Fa.Facts(F)) -> @+rs: Si.Bytes() -> @+x: X.P() -> {Fa.is_full(x) == False{} : Bool} -> F(rs)(x) -> Rest(F, rs, x):
  (_, two) = h
  two

# One step, for the fuel n
# ------------------------

# the start, with what the pair says
def step(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, ~facts: Ma.FF(~Ctx, ~F), +n: Nat, +uu: Nat, +gg: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +c: Ctx,
  below: Si.Below(~Ctx, ~F, n), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b), there2: There(Ne.both(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{}), L.Who.two{}, Fa.link(Fa.cleaned(Ne.both(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{})))),
  there1: There(Ne.both(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{}), L.Who.one{}, Fa.link(N.Both.two(~I.X, ~I.X, Fa.cleaned(Ne.both(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{}))))),
  +fine1: Fa.Runs.fine(Fa.started(Ne.both(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{})), L.Who.one{}), +fine2: Fa.Runs.fine(Fa.started(Ne.both(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{})), L.Who.two{}), +once: He.Once(Fa.gone(Ne.both(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{}))), +few: {Ne.full(Ne.Y{ya, yb, l, z, la, ra, lb, rb}) == False{} : Bool},
  h: Si.Flat(Ne.Y{ya, yb, l, z, la, ra, lb, rb}) & Fa.Said.goes_on(F(c), Si.Run.rs(r), Ne.said(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{}))) ->
  Go.Goal(gg, 8n+uu, n, f, r, t, m, +v => Si.Says(f, v, gg, 1n, Si.Needs(r, Si.rests(Ne.Y{ya, yb, l, z, la, ra, lb, rb})), Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Si.Run.rs(r), Si.qs(r)), a, b, To.Top.starts(False{}, l, x)):
  (+flat, goes) = h
  +y: Ne.Y = Ne.Y{ya, yb, l, z, la, ra, lb, rb}
  +e: {Fa.started(Ne.both(y, Nil{})) == Ne.both(Ne.started(y), Nil{}) : X.P()} = Ne.started.is(y, Nil{})
  Go.starts(y, n, gg, 6n+uu, f, r, t, m, x, a, b, +v => Si.Says(f, v, gg, 1n, Si.Needs(r, Si.rests(y)), y, Si.Run.rs(r), Si.qs(r)), Al.says.zero(gg, f, Si.Needs(r, Si.rests(y)), y, r), rel, there2,
    (%Ne.two.is(y, Nil{}) : Fa.Launch.is_there(L.Link.launch(Fa.link(_), L.Who.one{}), z); there1),
    (%e : Fa.Runs.fine(_, L.Who.one{}); fine1), (%e : Fa.Runs.fine(_, L.Who.two{}); fine2),
    +k => +le => +a2 => +b2 => +rel2 => Al.speaks(~Ctx, ~F, ~facts, y, k, gg, uu, f, r, t, m, x, a2, b2, c, +g => lg => below(g)(K.lt.le.lt(g, k, n, lg, le)), rel2,
      (%e : He.Once(Fa.Out.gone(L.Link.out_of(Fa.link(_), False{}))); once), flat, few, goes))

def step.of(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, ~facts: Ma.FF(~Ctx, ~F), +n: Nat, +uu: Nat, +gg: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +c: Ctx,
  below: Si.Below(~Ctx, ~F, n), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b), +few: {Ne.full(Ne.Y{ya, yb, l, z, la, ra, lb, rb}) == False{} : Bool}, h: Rest(F(c), Si.Run.rs(r), Ne.both(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{}))) ->
  Go.Goal(gg, 8n+uu, n, f, r, t, m, +v => Si.Says(f, v, gg, 1n, Si.Needs(r, Si.rests(Ne.Y{ya, yb, l, z, la, ra, lb, rb})), Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Si.Run.rs(r), Si.qs(r)), a, b, To.Top.starts(False{}, l, x)):
  (there2, h1) = h
  (there1, h2) = h1
  (+fine1, h3) = h2
  (+fine2, h4) = h3
  (+once, goes) = h4
  step(~Ctx, ~F, ~facts, n, uu, gg, f, r, t, m, x, a, b, ya, yb, l, z, la, ra, lb, rb, c, below, rel, there2, there1, fine1, fine2, once, few, Fl.flat(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, F(c), Si.Run.rs(r), goes(True{})))

def say.if(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, ~facts: Ma.FF(~Ctx, ~F), b: Bool, +n: Nat, +uu: Nat, +gg: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b1: Ho.Act,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +c: Ctx,
  below: Si.Below(~Ctx, ~F, n), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b1), +e: {Fl.Full(Ne.Y{ya, yb, l, z, la, ra, lb, rb}) == b : Bool}, keeps: F(c)(Si.Run.rs(r))(Ne.both(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{}))) ->
  Go.Goal(gg, 8n+uu, n, f, r, t, m, +v => Si.Says(f, v, gg, 1n, Si.Needs(r, Si.rests(Ne.Y{ya, yb, l, z, la, ra, lb, rb})), Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Si.Run.rs(r), Si.qs(r)), a, b1, To.Top.starts(b, l, x)):
  match b:
    case True{}:
      +y: Ne.Y = Ne.Y{ya, yb, l, z, la, ra, lb, rb}
      +k: Nat = Si.Needs(r, Si.rests(y))
      +w: {Ne.full(y) == True{} : Bool} = Equal.trans(Bool, Ne.full(y), Fl.Full(y), True{}, Fl.full.is(y), e)
      Ou.replay(n, gg, 5n+uu, f, r, t, m, x, a, b1, l, z, Ou.quits(l, L.Who.one{}, a, ya, Re.ran(L.Who.one{}, ya, ra), Go.rel.one(ya, yb, l, z, la, ra, lb, rb, t, m, x, a, b1, rel)),
        Ou.quits(l, L.Who.two{}, b1, yb, Re.ran(L.Who.two{}, yb, rb), Go.rel.two(ya, yb, l, z, la, ra, lb, rb, t, m, x, a, b1, rel)), Go.rel.same(ya, yb, l, z, la, ra, lb, rb, t, m, x, a, b1, rel),
        +v => Si.Says(f, v, gg, 1n, k, y, Si.Run.rs(r), Si.qs(r)), Al.says.zero(gg, f, k, y, r), Sa.full.says(f, r, gg, k, y, Fl.flat.full(y, w), w))
    case False{}:
      +y: Ne.Y = Ne.Y{ya, yb, l, z, la, ra, lb, rb}
      step.of(~Ctx, ~F, ~facts, n, uu, gg, f, r, t, m, x, a, b1, ya, yb, l, z, la, ra, lb, rb, c, below, rel, Equal.trans(Bool, Ne.full(y), Fl.Full(y), False{}, Fl.full.is(y), e),
        fact.two(F(c), facts(c))(Si.Run.rs(r))(Ne.both(y, Nil{}))(e)(keeps))

def says.at(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, ~facts: Ma.FF(~Ctx, ~F), +n: Nat, +uu: Nat, +gg: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act, y: Ne.Y, +c: Ctx,
  below: Si.Below(~Ctx, ~F, n), +rel: Re.Rel(y, t, m, x, a, b), keeps: F(c)(Si.Run.rs(r))(Ne.both(y, Nil{}))) ->
  Go.Goal(gg, 8n+uu, n, f, r, t, m, +v => Si.Says(f, v, gg, 1n, Si.Needs(r, Si.rests(y)), y, Si.Run.rs(r), Si.qs(r)), a, b, To.Top.say(Ne.link(y), x)):
  match y:
    case Ne.Y{+ya, +yb, +l, +z, +la, +ra, +lb, +rb}:
      +y: Ne.Y = Ne.Y{ya, yb, l, z, la, ra, lb, rb}
      %Equal.sym(Bool, N.Heap.is_full(H.Range, x), N.Heap.is_full(T.Bytes(), z), Ou.same.full(x, z, t, m, Go.rel.same(ya, yb, l, z, la, ra, lb, rb, t, m, x, a, b, rel))) :
        Go.Goal(gg, 8n+uu, n, f, r, t, m, +v => Si.Says(f, v, gg, 1n, Si.Needs(r, Si.rests(y)), y, Si.Run.rs(r), Si.qs(r)), a, b, To.Top.starts(L.Link.is_full(l) || _, l, x))
      say.if(~Ctx, ~F, ~facts, Fl.Full(y), n, uu, gg, f, r, t, m, x, a, b, ya, yb, l, z, la, ra, lb, rb, c, below, rel, {==}, keeps)

def says(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, ~facts: Ma.FF(~Ctx, ~F), +n: Nat, below: Si.Below(~Ctx, ~F, n)) -> Si.Sim(~Ctx, ~F, n):
  +f => +r => +t => +m => +x => +a => +b => +y => +c => rel => keeps => says.at(~Ctx, ~F, ~facts, n, 0n, n, f, r, t, m, x, a, b, y, c, below, rel, keeps)(K.le.right(5n, 8n+n))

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
