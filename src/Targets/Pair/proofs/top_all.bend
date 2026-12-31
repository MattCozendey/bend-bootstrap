# The coordinator and the pair, for all the fuel
# ==============================================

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

# What comes after the message
# ----------------------------

def ask.at(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, +n: Nat, +f: Ho.Fix, +fate: List<&2, Bool>, +rs: Si.Bytes(), +seen: Si.Bytes(), +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +c: Ctx, +j: U32, +bs: T.Bytes(), +es: List<&2, Ro.Entry>, +ns: List<&2, Ro.Note>, +sp: Ro.Spot,
  below: Si.Below(~Ctx, ~F, n), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b), next: Fa.Told.next(F(c), Ne.both(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{}), Some{Ro.Tell{es, ns, Ro.Last.ask{sp}}}, rs),
  g: Si.Rng(x, j, t, m, bs)) ->
  Go.Goal(n, f, Ho.Run{fate, rs, seen}, t, m, +o => Si.Asked(f, o, Ne.Y{ya, yb, l, z, la, ra, lb, rb}, bs, rs, seen), a, b, To.Top.ask(N.Heap.get(~H.Range, x, j), l, x)):
  match g:
    case Tuple{+g, Tuple{+eg, +has}}:
      %Equal.sym(Maybe<&2, H.Range>, N.Heap.get(~H.Range, x, j), Some{g}, eg) : Go.Goal(n, f, Ho.Run{fate, rs, seen}, t, m, +o => Si.Asked(f, o, Ne.Y{ya, yb, l, z, la, ra, lb, rb}, bs, rs, seen), a, b, To.Top.ask(_, l, x))
      +d => Si.ask.if(~Ctx, ~F, rs, n, f, fate, seen, t, m, x, a, b, ya, yb, l, z, la, ra, lb, rb, c, es, ns, sp, g, bs, below, rel, next, has, d)

def last.ask(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, +n: Nat, +f: Ho.Fix, r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +c: Ctx, +i: Nat, +size: Nat, +es: List<&2, Ro.Entry>, +ns: List<&2, Ro.Note>,
  below: Si.Below(~Ctx, ~F, n), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b),
  h: Fa.Told.goes_on(Ne.both(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{}), Some{Ro.Tell{es, ns, Ro.Last.ask{Ro.Spot{i, size}}}}) &
    Fa.Told.next(F(c), Ne.both(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{}), Some{Ro.Tell{es, ns, Ro.Last.ask{Ro.Spot{i, size}}}}, Si.Run.rs(r))) ->
  Go.Goal(n, f, r, t, m, +o => Sa.Next(f, o, Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Ro.Tell{es, ns, Ro.Last.ask{Ro.Spot{i, size}}}, Si.Run.rs(r), Si.qs(r)), a, b, To.Top.last(Ro.Last.ask{Ro.Spot{i, size}}, l, x)):
  match r:
    case Ho.Run{+fate, +rs, +seen}:
      (on, next) = h
      (+bs, +e) = on
      +y: Ne.Y = Ne.Y{ya, yb, l, z, la, ra, lb, rb}
      +j: U32 = U32.from_nat(i)
      d => Sa.asked.if(rs, f, Go.run(n, f, Ho.Run{fate, rs, seen}, t, m, a, b, To.Top.last(Ro.Last.ask{Ro.Spot{i, size}}, l, x)), y, i, size, bs, seen, e,
        ask.at(~Ctx, ~F, n, f, fate, rs, seen, t, m, x, a, b, ya, yb, l, z, la, ra, lb, rb, c, j, bs, es, ns, Ro.Spot{i, size}, below, rel, next,
          Si.ranged(x, z, j, t, m, bs, Go.rel.same(ya, yb, l, z, la, ra, lb, rb, t, m, x, a, b, rel), Si.body.read(N.Heap.get(~T.Bytes(), z, j), size, bs, e)), d))

# go or wait
def last.goes(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, ~facts: Ma.FF(~Ctx, ~F), +n: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +c: Ctx,
  below: Si.Below(~Ctx, ~F, n), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b), +calm: {On.asked(l) == Nil{} : L.Us()},
  h: Fa.Act.goes_on(L.Link.act(l, L.Who.one{})) & Pi.Row(F(c)(Si.Run.rs(r)), Ne.Y{ya, yb, l, z, la, ra, lb, rb})) ->
  Go.Goal(n, f, r, t, m, +o => Si.Hears(f, o, Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{}, Si.Run.rs(r), Si.qs(r)), a, b, To.Top.picks(L.Side.runs(L.Link.side(l, L.Who.one{})), L.Side.runs(L.Link.side(l, L.Who.two{})), l, x)):
  (on, next) = h
  d => Sa.turn.hears(f, Go.run(n, f, r, t, m, a, b, To.Top.picks(L.Side.runs(L.Link.side(l, L.Who.one{})), L.Side.runs(L.Link.side(l, L.Who.two{})), l, x)), Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Si.Run.rs(r), Si.qs(r),
    Pi.picks(~Ctx, ~F, ~facts, L.Side.runs(L.Link.side(l, L.Who.one{})), L.Side.runs(L.Link.side(l, L.Who.two{})), n, f, r, t, m, x, a, b, ya, yb, l, z, la, ra, lb, rb, c, below, rel, {==}, {==}, calm, on, next, d))

# LEMMA
def lasts(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, ~facts: Ma.FF(~Ctx, ~F), w: Ro.Tell, y: Ne.Y, +n: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act, +c: Ctx,
  below: Si.Below(~Ctx, ~F, n), +rel: Re.Rel(y, t, m, x, a, b), +calm: Sa.Calm(Hd.Tell.last(w), Ne.link(y)),
  h: Fa.Told.goes_on(Ne.both(y, Nil{}), Some{w}) & Fa.Told.next(F(c), Ne.both(y, Nil{}), Some{w}, Si.Run.rs(r))) ->
  Go.Goal(n, f, r, t, m, +o => Sa.Next(f, o, y, w, Si.Run.rs(r), Si.qs(r)), a, b, To.Top.last(Hd.Tell.last(w), Ne.link(y), x)):
  match w y:
    case Ro.Tell{+es, +ns, Ro.Last.ask{Ro.Spot{+i, +size}}} Ne.Y{+ya, +yb, +l, +z, +la, +ra, +lb, +rb}:
      last.ask(~Ctx, ~F, n, f, r, t, m, x, a, b, ya, yb, l, z, la, ra, lb, rb, c, i, size, es, ns, below, rel, h)
    case Ro.Tell{+es, +ns, Ro.Last.go{}} Ne.Y{+ya, +yb, +l, +z, +la, +ra, +lb, +rb}: last.goes(~Ctx, ~F, ~facts, n, f, r, t, m, x, a, b, ya, yb, l, z, la, ra, lb, rb, c, below, rel, calm, h)
    case Ro.Tell{+es, +ns, Ro.Last.wait{_}} Ne.Y{+ya, +yb, +l, +z, +la, +ra, +lb, +rb}: last.goes(~Ctx, ~F, ~facts, n, f, r, t, m, x, a, b, ya, yb, l, z, la, ra, lb, rb, c, below, rel, calm, h)

# One step of the pair
# --------------------

def goes.of(-F: Si.Bytes() -> X.P() -> Type, +y: Ne.Y, +rs: Si.Bytes(), +e: {Ne.full(y) == False{} : Bool}, h: Fa.Said.goes_on(F, rs, Ne.said(y, Nil{}))) ->
  Fa.Told.goes_on(Ne.both(Ne.spoke(y), Nil{}), Some{Ne.Out.w(Ne.out(y))}) & Fa.Told.next(F, Ne.both(Ne.spoke(y), Nil{}), Some{Ne.Out.w(Ne.out(y))}, rs):
  +p: X.P() = Ne.both(Ne.spoke(y), Nil{})
  +w: Ro.Tell = Ne.Out.w(Ne.out(y))
  %Me.tell.back(w) : Fa.Told.goes_on(p, _) & Fa.Told.next(F, p, _, rs)
  %e : Fa.Said.goes_on(F, rs, Some{Bool.pick(H.Pulse<X.P()>, _, H.Pulse.end{p, Oc.Outcome.out_of_memory{}}, H.Pulse.reply{p, Ro.Tell.bytes(w)})})
  h

def out.gone(o: L.Out) -> {Fa.Out.gone(o) == L.Link.gone(Ne.Out.l(o)) : L.Us()}:
  match o:
    case L.Out{_, _}: {==}

def out.link(o: L.Out) -> {Mo.Out.l(o) == Ne.Out.l(o) : L.Link}:
  match o:
    case L.Out{_, _}: {==}

def out.flags(+y: Ne.Y) -> F.E(Ne.link(Ne.started(y)), Ne.Out.l(Ne.out(y))):
  %out.link(Ne.out(y)) : F.E(Ne.link(Ne.started(y)), _)
  Mo.out_of(Ne.link(Ne.started(y)), False{})

# the message, and what comes after it
def speaks(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, ~facts: Ma.FF(~Ctx, ~F), +y: Ne.Y, +n: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act, +c: Ctx,
  below: Si.Below(~Ctx, ~F, n), +rel: Re.Rel(Ne.started(y), t, m, x, a, b), once: He.Once(Fa.Out.gone(Ne.out(y))), goes: Fa.Said.goes_on(F(c), Si.Run.rs(r), Ne.said(y, Nil{}))) ->
  Go.Goal(n, f, r, t, m, +o => Si.Says(f, o, y, Si.Run.rs(r), Si.qs(r)), a, b, To.Top.out(Ne.link(Ne.started(y)), x)):
  Ou.outs(Ne.out(y), Ne.started(y), n, f, r, t, m, x, a, b, +o => Si.Says(f, o, y, Si.Run.rs(r), Si.qs(r)), rel, out.flags(y), (%out.gone(Ne.out(y)) : He.Once(_); once),
    e => o => h => Sa.full.says(f, r, o, y, e, h),
    +e => +j => +lj => +t2 => +m2 => +x2 => +rel2 => d => Sa.next.says(f, Go.run(j, f, r, t2, m2, a, b, To.Top.last(Hd.Tell.last(Ne.Out.w(Ne.out(y))), Ne.link(Ne.spoke(y)), x2)), y, Si.Run.rs(r), Si.qs(r), e,
      lasts(~Ctx, ~F, ~facts, Ne.Out.w(Ne.out(y)), Ne.spoke(y), j, f, r, t2, m2, x2, a, b, c, +g => lg => below(g)(K.lt.le.lt(g, j, n, lg, lj)), rel2, Sa.left.calm(Ne.out(y), Ne.started(y), Sa.out.calm(Ne.link(Ne.started(y)))), goes.of(F(c), y, Si.Run.rs(r), e, goes), d)))

def use.speaks(+y: Ne.Y, +n: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act, below: Si.Below(~Unit, ~Si.use.F, n), +rel: Re.Rel(Ne.started(y), t, m, x, a, b), once: He.Once(Fa.Out.gone(Ne.out(y))), goes: Fa.Said.goes_on(Si.use.F(Unit{}), Si.Run.rs(r), Ne.said(y, Nil{}))) ->
  Go.Goal(n, f, r, t, m, +o => Si.Says(f, o, y, Si.Run.rs(r), Si.qs(r)), a, b, To.Top.out(Ne.link(Ne.started(y)), x)):
  speaks(~Unit, ~Si.use.F, ~Ma.use.facts, y, n, f, r, t, m, x, a, b, Unit{}, below, rel, once, goes)
