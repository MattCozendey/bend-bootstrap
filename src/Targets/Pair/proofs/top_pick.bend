# Whose step the coordinator takes in, after a message that asks for nothing
# =========================================================================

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

# Main runs
# ---------

def Fine(+l: L.Link, +ya: I.X, +ra: T.Bytes()) -> Type:
  {L.Side.runs(L.Link.side(l, L.Who.one{})) == True{} : Bool} -> Fa.Pulse.is_fair(L.Who.one{}, Re.ran(L.Who.one{}, ya, ra))

def K0(r: Ho.Run, p: H.Pulse<I.X>, l: L.Link) -> Nat:
  +r = r
  On.Count(Ho.Run.yes(r), p, On.Dead(l), Ho.Run.yes(Ho.Run.next(r)))

def one.pair(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, ~facts: Ma.FF(~Ctx, ~F), +p: H.Pulse<I.X>, +n: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +b: Ho.Act, +y0: I.X,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +c: Ctx,
  below: Si.Below(~Ctx, ~F, n), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, Ho.Act.runs{y0, p}, b), +ep: {Re.ran(L.Who.one{}, ya, ra) == Some{p} : Re.MX()},
  +runs: {L.Side.runs(L.Link.side(l, L.Who.one{})) == True{} : Bool}, +calm: {On.asked(l) == Nil{} : L.Us()},
  h: Fine(L.Link.next(l, Fa.twos(K0(r, p, l))), ya, ra) & Fa.Took.keeps(F(c)(Si.Run.rs(Ho.Run.next(r))), Fa.take(Ne.both(Ne.quiet(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, K0(r, p, l)), Nil{}), L.Who.one{}, Ho.Run.yes(r)))) ->
  Go.Goal(n, f, r, t, m, +o => Si.Takes(f, o, Ne.quiet(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, K0(r, p, l)), Si.Run.rs(Ho.Run.next(r)), Si.qs(Ho.Run.next(r))), Ho.Act.runs{y0, p}, b, To.Top.take(L.Who.one{}, l, x)):
  (fair, keeps) = h
  On.one.at(~Ctx, ~F, ~facts, Ho.Run.yes(r), p, n, f, r, t, m, x, b, y0, ya, yb, l, z, la, ra, lb, rb, c, below, rel, {==}, ep, runs, Ma.rel.places(ya, yb, l, z, la, ra, lb, rb, t, m, x, Ho.Act.runs{y0, p}, b, rel),
    Hp.runs.flag(Ho.Act.runs{y0, p}, Re.flag(l, L.Who.one{}), ya, Re.ran(L.Who.one{}, ya, ra), Hp.side.runs(l, L.Who.one{}, runs), Go.rel.one(ya, yb, l, z, la, ra, lb, rb, t, m, x, Ho.Act.runs{y0, p}, b, rel)), calm,
    (%ep : Fa.Pulse.is_fair(L.Who.one{}, _); fair(On.next.runs(l, Fa.twos(K0(r, p, l)), runs))), keeps)

# F after the next row, for all places
def Row(-F: X.P() -> Type, +y: Ne.Y) -> Type:
  @+k: Nat -> @+cs: Si.Cs() -> F(Fa.heard(Ne.both(y, Nil{}), Nil{}, k, cs))

def one.going(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, ~facts: Ma.FF(~Ctx, ~F), +n: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +c: Ctx,
  below: Si.Below(~Ctx, ~F, n), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b), +runs: {L.Side.runs(L.Link.side(l, L.Who.one{})) == True{} : Bool}, +calm: {On.asked(l) == Nil{} : L.Us()},
  next: Row(F(c)(Si.Run.rs(r)), Ne.Y{ya, yb, l, z, la, ra, lb, rb}), g: Re.Going(a, Re.ran(L.Who.one{}, ya, ra))) ->
  Go.Goal(n, f, r, t, m, +o => On.Turn(f, o, Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Si.Run.rs(r), Si.qs(r)), a, b, To.Top.take(L.Who.one{}, l, x)):
  match g:
    case Tuple{+y0, Tuple{+p, Tuple{+ea, +ep}}}:
      +y: Ne.Y = Ne.Y{ya, yb, l, z, la, ra, lb, rb}
      +k: Nat = K0(r, p, l)
      +yq: Ne.Y = Ne.quiet(y, k)
      +r1: Ho.Run = Ho.Run.next(r)
      +rel2: Re.Rel(y, t, m, x, Ho.Act.runs{y0, p}, b) = (%ea : Re.Rel(y, t, m, x, _, b); rel)
      %Equal.sym(Ho.Act, a, Ho.Act.runs{y0, p}, ea) : Go.Goal(n, f, r, t, m, +o => On.Turn(f, o, y, Si.Run.rs(r), Si.qs(r)), _, b, To.Top.take(L.Who.one{}, l, x))
      d => Tuple{k, Tu.takes.next(f, r, Go.run(n, f, r, t, m, Ho.Act.runs{y0, p}, b, To.Top.take(L.Who.one{}, l, x)), yq,
        one.pair(~Ctx, ~F, ~facts, p, n, f, r, t, m, x, b, y0, ya, yb, l, z, la, ra, lb, rb, c, below, rel2, ep, runs, calm,
          Ma.fact.one(F(c), facts(c))(Si.Run.rs(r1))(Ne.both(yq, Nil{}))(L.Who.one{})(Ho.Run.yes(r))(
            (%Equal.sym(Si.Bytes(), Si.Run.rs(r1), Si.Run.rs(r), Tu.next.rs(r)) : F(c)(_)(Ne.both(yq, Nil{})); %Ne.quiet.is(y, k, Nil{}, Nil{}) : F(c)(Si.Run.rs(r))(_); next(k)(Nil{}))), d))}

# Nobody takes a place
# --------------------

def next.nil(l: L.Link, calm: {On.asked(l) == Nil{} : L.Us()}, places: Te.Ps(l, Nil{})) -> {L.Link.next(l, Nil{}) == l : L.Link}:
  match l:
    case L.Link{+main, +cap, +slots, +names, +shapes, +calls, +one, +two, +out, +ps, +ask, +xs, +loose, +gone}:
      %Equal.sym(L.Us(), xs, Nil{}, calm) : {L.Link{main, cap, slots, names, shapes, calls, one, two, out, Nil{}, ask, Nil{}, loose, List.append(&2, U32, _, gone)} == L.Link{main, cap, slots, names, shapes, calls, one, two, out, ps, ask, _, loose, gone} : L.Link}
      %Equal.sym(List<&2, L.Who>, ps, Nil{}, places) : {L.Link{main, cap, slots, names, shapes, calls, one, two, out, Nil{}, ask, Nil{}, loose, gone} == L.Link{main, cap, slots, names, shapes, calls, one, two, out, _, ask, Nil{}, loose, gone} : L.Link}
      {==}

def quiet.nil(+ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), calm: {On.asked(l) == Nil{} : L.Us()}, places: Te.Ps(l, Nil{})) ->
  {Ne.quiet(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, 0n) == Ne.Y{ya, yb, l, z, la, ra, lb, rb} : Ne.Y}:
  Equal.cong(L.Link, Ne.Y, k => Ne.Y{ya, yb, k, z, la, ra, lb, rb}, L.Link.next(l, Nil{}), l, next.nil(l, calm, places))

def turn.none(+f: Ho.Fix, +o: Oc.Outcome, +y: Ne.Y, +rs: Si.Bytes(), +qs: Si.Bytes(), e: {Ne.quiet(y, 0n) == y : Ne.Y}, h: Si.Takes(f, o, y, rs, qs)) -> On.Turn(f, o, y, rs, qs):
  Tuple{0n, (%Equal.sym(Ne.Y, Ne.quiet(y, 0n), y, e) : Si.Takes(f, o, _, rs, qs); h)}

def row.none(-F: X.P() -> Type, +y: Ne.Y, +e: {Ne.quiet(y, 0n) == y : Ne.Y}, next: Row(F, y)) -> F(Ne.both(y, Nil{})):
  %e : F(Ne.both(_, Nil{}))
  %Ne.quiet.is(y, 0n, Nil{}, Nil{}) : F(_)
  next(0n)(Nil{})

# A call wakes main
# -----------------

def snd(-A: Type, -B: Type, h: A & B) -> B:
  (_, b) = h
  b

def acts(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, ~facts: Ma.FF(~Ctx, ~F), g: L.Acting, +n: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +c: Ctx,
  below: Si.Below(~Ctx, ~F, n), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b), +rest: {Mo.Flag.runs(Re.flag(l, L.Who.one{})) == False{} : Bool}, +eg: {L.Link.act(l, L.Who.one{}) == g : L.Acting}, how: Mo.Acts(l, g), on: Fa.Act.goes_on(g),
  keeps: F(c)(Si.Run.rs(r))(Ne.both(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{}))) ->
  Go.Goal(n, f, r, t, m, +o => Si.Takes(f, o, Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Si.Run.rs(r), Si.qs(r)), a, b, To.Top.acts(g, x)):
  match g how:
    case L.Acting{+k, L.Act.take{L.Who.one{}}} Tuple{_, e}:
      K.ff(Go.Goal(n, f, r, t, m, +o => Si.Takes(f, o, Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Si.Run.rs(r), Si.qs(r)), a, b, To.Top.acts(L.Acting{k, L.Act.take{L.Who.one{}}}, x)),
        Equal.trans(Bool, False{}, Mo.Flag.runs(Re.flag(l, L.Who.one{})), True{}, Equal.sym(Bool, Mo.Flag.runs(Re.flag(l, L.Who.one{})), False{}, rest), e))
    case L.Acting{+k, L.Act.take{L.Who.two{}}} _: Empty.absurd(Go.Goal(n, f, r, t, m, +o => Si.Takes(f, o, Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Si.Run.rs(r), Si.qs(r)), a, b, To.Top.acts(L.Acting{k, L.Act.take{L.Who.two{}}}, x)), on)
    case L.Acting{+k, L.Act.take{L.Who.out{}}} _: Empty.absurd(Go.Goal(n, f, r, t, m, +o => Si.Takes(f, o, Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Si.Run.rs(r), Si.qs(r)), a, b, To.Top.acts(L.Acting{k, L.Act.take{L.Who.out{}}}, x)), on)
    case L.Acting{+k, L.Act.idle{}} _: Empty.absurd(Go.Goal(n, f, r, t, m, +o => Si.Takes(f, o, Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Si.Run.rs(r), Si.qs(r)), a, b, To.Top.acts(L.Acting{k, L.Act.idle{}}, x)), on)
    case L.Acting{+k, L.Act.wake{+u}} +e:
      +y: Ne.Y = Ne.Y{ya, yb, l, z, la, ra, lb, rb}
      +l2: L.Link = L.Link.wake(k, u)
      +y2: Ne.Y = Ne.Y{ya, yb, l2, z, la, ra, lb, rb}
      +o: Oc.Outcome = Go.run(n, f, r, t, m, a, b, To.Top.acts(L.Acting{k, L.Act.wake{u}}, x))
      +rs: Si.Bytes() = Si.Run.rs(r)
      +qs: Si.Bytes() = Si.qs(r)
      +d => Tu.takes.step(f, o, L.Who.one{}, False{}, y, y2, rs, qs, +ts => +cs => Ne.wakes(y, cs, q => Ne.takes(ts, q, Ne.says()), k, u, eg),
        Si.takes.none(f, o, y2, rs, qs, Go.one(n, f, r, t, m, a, b, To.Top{To.At.woken{}, l2, x}, H.Request.change{Ho.none()}, r, t, m, a, b, H.Answer.ok{}, +o => Si.Says(f, o, y2, rs, qs),
          Ho.change.none(f, r, t, m, a, b), Unit{}, d,
          +j => lt => below(j)(lt)(f)(r)(t)(m)(x)(a)(b)(y2)(c)(Re.move(y, t, m, x, a, b, l2, F.tr(l, k, l2, e, Mo.wake(k, u)), rel))(
            Tu.kept(F(c)(rs), L.Who.one{}, False{}, y, y2, Ne.wakes(y, Nil{}, Tu.stop(), k, u, eg),
              snd({L.Side.runs(L.Link.side(l, L.Who.one{})) == True{} : Bool} -> Fa.Pulse.is_fair(L.Who.one{}, Re.ran(L.Who.one{}, ya, ra)), Fa.Took.keeps(F(c)(rs), Fa.take(Ne.both(y, Nil{}), L.Who.one{}, False{})),
                Ma.fact.one(F(c), facts(c))(rs)(Ne.both(y, Nil{}))(L.Who.one{})(False{})(keeps)))))))

# The choice
# ----------

def waits(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, ~facts: Ma.FF(~Ctx, ~F), yes: Bool, +n: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +c: Ctx,
  below: Si.Below(~Ctx, ~F, n), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b), +rest: {Mo.Flag.runs(Re.flag(l, L.Who.one{})) == False{} : Bool}, +runs: {L.Side.runs(L.Link.side(l, L.Who.two{})) == True{} : Bool}, on: Fa.Act.goes_on(L.Link.act(l, L.Who.one{})),
  keeps: F(c)(Si.Run.rs(r))(Ne.both(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{}))) ->
  Go.Goal(n, f, r, t, m, +o => Si.Takes(f, o, Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Si.Run.rs(r), Si.qs(r)), a, b, To.Top.next(To.Top{To.At.waits{}, l, x}, H.Answer.bit{yes})):
  match yes:
    case True{}: Ma.two.take(~Ctx, ~F, ~facts, n, f, r, t, m, x, a, b, ya, yb, l, z, la, ra, lb, rb, c, below, rel, runs, keeps)
    case False{}: acts(~Ctx, ~F, ~facts, L.Link.act(l, L.Who.one{}), n, f, r, t, m, x, a, b, ya, yb, l, z, la, ra, lb, rb, c, below, rel, rest, {==}, Mo.act(l, L.Who.one{}), on, keeps)

def idle.one(+l: L.Link, e: {L.Side.runs(L.Link.side(l, L.Who.one{})) == False{} : Bool}) -> {Mo.Flag.runs(Re.flag(l, L.Who.one{})) == False{} : Bool}:
  Equal.trans(Bool, Mo.Flag.runs(Re.flag(l, L.Who.one{})), L.Side.runs(L.Link.side(l, L.Who.one{})), False{}, Equal.sym(Bool, L.Side.runs(L.Link.side(l, L.Who.one{})), Mo.Flag.runs(Re.flag(l, L.Who.one{})), Mo.runs.is(l, L.Who.one{})), e)

# LEMMA
def picks(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, ~facts: Ma.FF(~Ctx, ~F), one: Bool, two: Bool, +n: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +c: Ctx,
  below: Si.Below(~Ctx, ~F, n), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b), +e1: {L.Side.runs(L.Link.side(l, L.Who.one{})) == one : Bool}, +e2: {L.Side.runs(L.Link.side(l, L.Who.two{})) == two : Bool}, +calm: {On.asked(l) == Nil{} : L.Us()},
  on: Fa.Act.goes_on(L.Link.act(l, L.Who.one{})), next: Row(F(c)(Si.Run.rs(r)), Ne.Y{ya, yb, l, z, la, ra, lb, rb})) ->
  Go.Goal(n, f, r, t, m, +o => On.Turn(f, o, Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Si.Run.rs(r), Si.qs(r)), a, b, To.Top.picks(one, two, l, x)):
  match one two:
    case True{} +two:
      one.going(~Ctx, ~F, ~facts, n, f, r, t, m, x, a, b, ya, yb, l, z, la, ra, lb, rb, c, below, rel, e1, calm, next,
        Re.going(a, Re.flag(l, L.Who.one{}), ya, Re.ran(L.Who.one{}, ya, ra), Hp.side.runs(l, L.Who.one{}, e1), Go.rel.one(ya, yb, l, z, la, ra, lb, rb, t, m, x, a, b, rel)))
    case False{} False{}:
      +y: Ne.Y = Ne.Y{ya, yb, l, z, la, ra, lb, rb}
      +q: {Ne.quiet(y, 0n) == y : Ne.Y} = quiet.nil(ya, yb, l, z, la, ra, lb, rb, calm, Ma.rel.places(ya, yb, l, z, la, ra, lb, rb, t, m, x, a, b, rel))
      d => turn.none(f, Go.run(n, f, r, t, m, a, b, To.Top.acts(L.Link.act(l, L.Who.one{}), x)), y, Si.Run.rs(r), Si.qs(r), q,
        acts(~Ctx, ~F, ~facts, L.Link.act(l, L.Who.one{}), n, f, r, t, m, x, a, b, ya, yb, l, z, la, ra, lb, rb, c, below, rel, idle.one(l, e1), {==}, Mo.act(l, L.Who.one{}), on, row.none(F(c)(Si.Run.rs(r)), y, q, next), d))
    case False{} True{}:
      +y: Ne.Y = Ne.Y{ya, yb, l, z, la, ra, lb, rb}
      +q: {Ne.quiet(y, 0n) == y : Ne.Y} = quiet.nil(ya, yb, l, z, la, ra, lb, rb, calm, Ma.rel.places(ya, yb, l, z, la, ra, lb, rb, t, m, x, a, b, rel))
      +r1: Ho.Run = Ho.Run.next(r)
      +o: Oc.Outcome = Go.run(n, f, r, t, m, a, b, To.Top.send(To.At.waits{}, l, x, H.Request.decision{0n, H.Decision.wait{}}))
      +d => turn.none(f, o, y, Si.Run.rs(r), Si.qs(r), q, Tu.takes.next(f, r, o, y,
        Go.one(n, f, r, t, m, a, b, To.Top{To.At.waits{}, l, x}, H.Request.decision{0n, H.Decision.wait{}}, r1, t, m, a, b, H.Answer.bit{Ho.Run.yes(r)}, +o => Si.Takes(f, o, y, Si.Run.rs(r1), Si.qs(r1)),
          Ho.decision(f, r, t, m, a, b, H.Decision.wait{}), Unit{}, d,
          +j => +lt => waits(~Ctx, ~F, ~facts, Ho.Run.yes(r), j, f, r1, t, m, x, a, b, ya, yb, l, z, la, ra, lb, rb, c, Si.lower(~Ctx, ~F, j, n, lt, below), rel, idle.one(l, e1), e2, on,
            (%Equal.sym(Si.Bytes(), Si.Run.rs(r1), Si.Run.rs(r), Tu.next.rs(r)) : F(c)(_)(Ne.both(y, Nil{})); row.none(F(c)(Si.Run.rs(r)), y, q, next))))))

def use.picks(one: Bool, two: Bool, +n: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act, +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), below: Si.Below(~Unit, ~Si.use.F, n), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b), +e1: {L.Side.runs(L.Link.side(l, L.Who.one{})) == one : Bool}, +e2: {L.Side.runs(L.Link.side(l, L.Who.two{})) == two : Bool}, +calm: {On.asked(l) == Nil{} : L.Us()}, on: Fa.Act.goes_on(L.Link.act(l, L.Who.one{})), next: Row(Si.use.F(Unit{})(Si.Run.rs(r)), Ne.Y{ya, yb, l, z, la, ra, lb, rb})) ->
  Go.Goal(n, f, r, t, m, +o => On.Turn(f, o, Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Si.Run.rs(r), Si.qs(r)), a, b, To.Top.picks(one, two, l, x)):
  picks(~Unit, ~Si.use.F, ~Ma.use.facts, one, two, n, f, r, t, m, x, a, b, ya, yb, l, z, la, ra, lb, rb, Unit{}, below, rel, e1, e2, calm, on, next)
