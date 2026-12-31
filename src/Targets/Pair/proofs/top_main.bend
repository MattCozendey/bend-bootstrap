# The coordinator takes in main
# =============================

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

def FF(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type) -> Type:
  @+c: Ctx -> Fa.Facts(F(c))

# The first fact
# --------------

def One(-F: Si.Bytes() -> X.P() -> Type) -> Type:
  @+rs: Si.Bytes() -> @+x: X.P() -> @+w: L.Who -> @+is_lost: Bool -> F(rs)(x) ->
    ({L.Side.runs(L.Link.side(Fa.link(x), w)) == True{} : Bool} -> Fa.Pulse.is_fair(w, Fa.step(x, w))) & Fa.Took.keeps(F(rs), Fa.take(x, w, is_lost))

def fact.one(-F: Si.Bytes() -> X.P() -> Type, h: Fa.Facts(F)) -> One(F):
  (one, _) = h
  one

# The helper is taken in, wherever this comes
# -------------------------------------------

def two.with(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, +n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +c: Ctx, +k: Nat, +le: Si.NLe(Si.Needs(Ho.Run.next(r), 1n), k),
  below: Si.Below(~Ctx, ~F, n), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b), +runs: {L.Side.runs(L.Link.side(l, L.Who.two{})) == True{} : Bool}, +places: Te.Ps(l, Nil{}), g: Re.Going(b, Re.ran(L.Who.two{}, yb, rb)),
  fair: ({L.Side.runs(L.Link.side(l, L.Who.two{})) == True{} : Bool} -> Fa.Pulse.is_fair(L.Who.two{}, Re.ran(L.Who.two{}, yb, rb))),
  keeps: Fa.Took.keeps(F(c)(Si.Run.rs(Ho.Run.next(r))), Fa.take(Ne.both(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{}), L.Who.two{}, Ho.Run.yes(r)))) ->
  Go.Goal(gg, 2n+uu, n, f, r, t, m, +v => Tu.Takens(f, v, gg, k, Ho.Run.next(r), Ne.Y{ya, yb, l, z, la, ra, lb, rb}), a, b, To.Top.take(L.Who.two{}, l, x)):
  match g:
    case Tuple{+y0, Tuple{+p, Tuple{+eb, +ep}}}:
      +y: Ne.Y = Ne.Y{ya, yb, l, z, la, ra, lb, rb}
      +rel2: Re.Rel(y, t, m, x, a, Ho.Act.runs{y0, p}) = (%eb : Re.Rel(y, t, m, x, a, _); rel)
      %Equal.sym(Ho.Act, b, Ho.Act.runs{y0, p}, eb) : Go.Goal(gg, 2n+uu, n, f, r, t, m, +v => Tu.Takens(f, v, gg, k, Ho.Run.next(r), y), a, _, To.Top.take(L.Who.two{}, l, x))
      Hp.two.at(~Ctx, ~F, Ho.Run.yes(r), p, n, gg, uu, f, r, t, m, x, a, y0, ya, yb, l, z, la, ra, lb, rb, c, k, le, below, rel2, {==}, ep, runs, places,
        Hp.runs.flag(b, Re.flag(l, L.Who.two{}), yb, Re.ran(L.Who.two{}, yb, rb), Hp.side.runs(l, L.Who.two{}, runs), Go.rel.two(ya, yb, l, z, la, ra, lb, rb, t, m, x, a, b, rel)),
        (%ep : Fa.Pulse.is_fair(L.Who.two{}, _); fair(runs)), keeps)

def two.go(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, +n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +c: Ctx, +k: Nat, +le: Si.NLe(Si.Needs(Ho.Run.next(r), 1n), k),
  below: Si.Below(~Ctx, ~F, n), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b), +runs: {L.Side.runs(L.Link.side(l, L.Who.two{})) == True{} : Bool}, +places: Te.Ps(l, Nil{}), g: Re.Going(b, Re.ran(L.Who.two{}, yb, rb)),
  h: ({L.Side.runs(L.Link.side(l, L.Who.two{})) == True{} : Bool} -> Fa.Pulse.is_fair(L.Who.two{}, Re.ran(L.Who.two{}, yb, rb))) &
    Fa.Took.keeps(F(c)(Si.Run.rs(Ho.Run.next(r))), Fa.take(Ne.both(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{}), L.Who.two{}, Ho.Run.yes(r)))) ->
  Go.Goal(gg, 2n+uu, n, f, r, t, m, +v => Tu.Takens(f, v, gg, k, Ho.Run.next(r), Ne.Y{ya, yb, l, z, la, ra, lb, rb}), a, b, To.Top.take(L.Who.two{}, l, x)):
  (fair, keeps) = h
  two.with(~Ctx, ~F, n, gg, uu, f, r, t, m, x, a, b, ya, yb, l, z, la, ra, lb, rb, c, k, le, below, rel, runs, places, g, fair, keeps)

def rel.places(+ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act,
  h: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b)) -> Te.Ps(l, Nil{}):
  match h:
    case Re.Rels{_, _, _, places, _, _}: places

# LEMMA
def two.take(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, ~facts: FF(~Ctx, ~F), +n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +c: Ctx, +k: Nat, +le: Si.NLe(Si.Needs(Ho.Run.next(r), 1n), k),
  below: Si.Below(~Ctx, ~F, n), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b), +runs: {L.Side.runs(L.Link.side(l, L.Who.two{})) == True{} : Bool}, keeps: F(c)(Si.Run.rs(r))(Ne.both(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{}))) ->
  Go.Goal(gg, 2n+uu, n, f, r, t, m, +v => Tu.Takens(f, v, gg, k, r, Ne.Y{ya, yb, l, z, la, ra, lb, rb}), a, b, To.Top.take(L.Who.two{}, l, x)):
  +y: Ne.Y = Ne.Y{ya, yb, l, z, la, ra, lb, rb}
  +v: Lo.Fin = Go.run(n, f, r, t, m, a, b, To.Top.take(L.Who.two{}, l, x))
  d => Tu.takens.next(f, v, gg, k, r, y, two.go(~Ctx, ~F, n, gg, uu, f, r, t, m, x, a, b, ya, yb, l, z, la, ra, lb, rb, c, k, le, below, rel, runs, rel.places(ya, yb, l, z, la, ra, lb, rb, t, m, x, a, b, rel),
    Re.going(b, Re.flag(l, L.Who.two{}), yb, Re.ran(L.Who.two{}, yb, rb), Hp.side.runs(l, L.Who.two{}, runs), Go.rel.two(ya, yb, l, z, la, ra, lb, rb, t, m, x, a, b, rel)),
    fact.one(F(c), facts(c))(Si.Run.rs(Ho.Run.next(r)))(Ne.both(y, Nil{}))(L.Who.two{})(Ho.Run.yes(r))((%Equal.sym(Si.Bytes(), Si.Run.rs(Ho.Run.next(r)), Si.Run.rs(r), Tu.next.rs(r)) : F(c)(_)(Ne.both(y, Nil{})); keeps)), d))

# After the message of main
# -------------------------

# a decision takes an entry, so less is needed after it
def needs.next(r: Ho.Run) -> Si.NLe(Si.Needs(Ho.Run.next(r), 1n), Si.Needs(r, 1n)):
  match r:
    case Ho.Run{Nil{}, _, _}: {==}
    case Ho.Run{Con{_, +more}, +rs, _}:
      +j: Nat = Nat.double(Nat.add(List.length(&2, Bool, more), Si.rslen(rs)))
      K.le.trans(Si.Need(more, rs, 1n), 1n+j, 3n+j, Tu.need.next(more, rs), K.le.right(2n, 1n+j))

def needs.past(+r: Ho.Run, +k: Nat, le: Si.NLe(Si.Needs(r, 1n), k)) -> Si.NLe(Si.Needs(Ho.Run.next(r), 1n), k):
  K.le.trans(Si.Needs(Ho.Run.next(r), 1n), Si.Needs(r, 1n), k, needs.next(r), le)

def takes.zero(+gg: Nat, +f: Ho.Fix, +k: Nat, +y: Ne.Y, r: Ho.Run) -> Go.Zero(gg, v => Si.Takes(f, v, gg, k, r, y), r):
  match r:
    case Ho.Run{+fate, +rs, +seen}:
      +r: Ho.Run = Ho.Run{fate, rs, seen}
      Si.zero.if(Nat.is_le(gg, Go.Most()), v => Si.Takes(f, v, gg, k, r, y), Lo.Fin{Oc.Outcome.not_done{}, Lo.reqs(r)}, e => Tuple{Nil{}, Tuple{Si.fate.none(fate), Si.Alt.cut{Tuple{{==}, Si.room.two(gg, e)}}}})

# the pair takes in the helper, if it ended by now
def look.yes(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, ~facts: FF(~Ctx, ~F), yes: Bool, +n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +c: Ctx, +k: Nat, +le: Si.NLe(Si.Needs(Ho.Run.next(r), 1n), k), +n0: Nat, +lt: {Nat.is_lt(n, n0) == True{} : Bool},
  below: Si.Below(~Ctx, ~F, n0), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b), +ey: {Ho.Run.yes(r) == yes : Bool}, +runs: {L.Side.runs(L.Link.side(l, L.Who.two{})) == True{} : Bool}, keeps: F(c)(Si.Run.rs(Ho.Run.next(r)))(Ne.both(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{}))) ->
  Go.Goal(gg, 2n+uu, n, f, Ho.Run.next(r), t, m, +v => Si.Takes(f, v, gg, k, r, Ne.Y{ya, yb, l, z, la, ra, lb, rb}), a, b, To.Top.next(To.Top{To.At.looks{}, l, x}, H.Answer.bit{yes})):
  match yes:
    case True{}:
      +y: Ne.Y = Ne.Y{ya, yb, l, z, la, ra, lb, rb}
      +r2: Ho.Run = Ho.Run.next(r)
      +v: Lo.Fin = Go.run(n, f, r2, t, m, a, b, To.Top.take(L.Who.two{}, l, x))
      d => Tu.takens.free(f, v, gg, k, r, y, Tu.yes.entry(r, ey), Tu.takens.next(f, v, gg, k, r, y,
        two.take(~Ctx, ~F, ~facts, n, gg, uu, f, r2, t, m, x, a, b, ya, yb, l, z, la, ra, lb, rb, c, k, needs.past(r2, k, le), Si.lower(~Ctx, ~F, n, n0, lt, below), rel, runs, keeps)(d)))
    case False{}:
      +y: Ne.Y = Ne.Y{ya, yb, l, z, la, ra, lb, rb}
      +r2: Ho.Run = Ho.Run.next(r)
      +v: Lo.Fin = Go.run(n, f, r2, t, m, a, b, To.Top.say(l, x))
      d => Tu.takes.next(f, v, gg, k, r, y, Si.takes.none(f, v, gg, k, r2, y, Si.after.sim(~Ctx, ~F, n, gg, 2n+uu, f, r2, t, m, x, a, b, y, c, 1n, k, Si.rests.one(y, L.Side.runs(L.Link.side(Ne.link(Ne.started(y)), L.Who.one{})), {==}), le, below(n)(lt), rel, keeps)(d)))

def look.if(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, ~facts: FF(~Ctx, ~F), runs: Bool, +n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +c: Ctx, +k: Nat, +le: Si.NLe(Si.Needs(r, 1n), k), +n0: Nat, +lt: {Nat.is_lt(n, n0) == True{} : Bool},
  below: Si.Below(~Ctx, ~F, n0), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b), +e: {L.Side.runs(L.Link.side(l, L.Who.two{})) == runs : Bool}, keeps: F(c)(Si.Run.rs(r))(Ne.both(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{}))) ->
  Go.Goal(gg, 3n+uu, n, f, r, t, m, +v => Si.Takes(f, v, gg, k, r, Ne.Y{ya, yb, l, z, la, ra, lb, rb}), a, b,
    Bool.pick(L.Link -> To.Heap() -> To.Act(), runs, m => k => To.Top.send(To.At.looks{}, m, k, H.Request.decision{0n, H.Decision.order{}}), m => k => To.Top.say(m, k))(l)(x)):
  match runs:
    case False{}:
      +y: Ne.Y = Ne.Y{ya, yb, l, z, la, ra, lb, rb}
      +v: Lo.Fin = Go.run(n, f, r, t, m, a, b, To.Top.say(l, x))
      d => Si.takes.none(f, v, gg, k, r, y, Si.after.sim(~Ctx, ~F, n, gg, 3n+uu, f, r, t, m, x, a, b, y, c, 1n, k, Si.rests.one(y, L.Side.runs(L.Link.side(Ne.link(Ne.started(y)), L.Who.one{})), {==}), le, below(n)(lt), rel, keeps)(d))
    case True{}:
      +y: Ne.Y = Ne.Y{ya, yb, l, z, la, ra, lb, rb}
      +r2: Ho.Run = Ho.Run.next(r)
      +d => Go.one(n, gg, 2n+uu, f, r, t, m, a, b, To.Top{To.At.looks{}, l, x}, H.Request.decision{0n, H.Decision.order{}}, r2, t, m, a, b, H.Answer.bit{Ho.Run.yes(r)}, +v => Si.Takes(f, v, gg, k, r, y), takes.zero(gg, f, k, y, r),
        Ho.decision(f, r, t, m, a, b, H.Decision.order{}), Unit{}, d,
        +j => +lj => look.yes(~Ctx, ~F, ~facts, Ho.Run.yes(r), j, gg, uu, f, r, t, m, x, a, b, ya, yb, l, z, la, ra, lb, rb, c, k, needs.past(r, k, le), n0, K.lt.le.lt(j, n, n0, lj, K.lt.weak(n, n0, lt)), below, rel, {==}, e,
          (%Equal.sym(Si.Bytes(), Si.Run.rs(r2), Si.Run.rs(r), Tu.next.rs(r)) : F(c)(_)(Ne.both(y, Nil{})); keeps)))

# LEMMA
def look(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, ~facts: FF(~Ctx, ~F), +n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act, y: Ne.Y, +c: Ctx, +k: Nat, +le: Si.NLe(Si.Needs(r, 1n), k), +n0: Nat, +lt: {Nat.is_lt(n, n0) == True{} : Bool},
  below: Si.Below(~Ctx, ~F, n0), +rel: Re.Rel(y, t, m, x, a, b), keeps: F(c)(Si.Run.rs(r))(Ne.both(y, Nil{}))) -> Go.Goal(gg, 3n+uu, n, f, r, t, m, +v => Si.Takes(f, v, gg, k, r, y), a, b, To.Top.look(Ne.link(y), x)):
  match y:
    case Ne.Y{+ya, +yb, +l, +z, +la, +ra, +lb, +rb}:
      look.if(~Ctx, ~F, ~facts, L.Side.runs(L.Link.side(l, L.Who.two{})), n, gg, uu, f, r, t, m, x, a, b, ya, yb, l, z, la, ra, lb, rb, c, k, le, n0, lt, below, rel, {==}, keeps)

def use.facts(c: Unit) -> Fa.Facts(Si.use.F(c)):
  (+rs => +x => +w => +is_lost => no => Empty.absurd(({L.Side.runs(L.Link.side(Fa.link(x), w)) == True{} : Bool} -> Fa.Pulse.is_fair(w, Fa.step(x, w))) & Fa.Took.keeps(p => Empty, Fa.take(x, w, is_lost)), no),
   +rs => +x => few => no => Empty.absurd(Fa.Launch.is_there(L.Link.launch(Fa.link(Fa.cleaned(x)), L.Who.two{}), N.Both.heap(~I.X, ~I.X, x)) &
    Fa.Launch.is_there(L.Link.launch(Fa.link(N.Both.two(~I.X, ~I.X, Fa.cleaned(x))), L.Who.one{}), N.Both.heap(~I.X, ~I.X, x)) &
    Fa.Runs.fine(Fa.started(x), L.Who.one{}) & Fa.Runs.fine(Fa.started(x), L.Who.two{}) & He.Once(Fa.gone(x)) &
    (@+is_last: Bool -> Fa.Said.goes_on(q => p => Empty, rs, N.Both.say(~I.X, ~I.X, x, Nil{}, is_last))), no))

def use.look(+n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act, y: Ne.Y, +k: Nat, +le: Si.NLe(Si.Needs(r, 1n), k), +n0: Nat, +lt: {Nat.is_lt(n, n0) == True{} : Bool},
  below: Si.Below(~Unit, ~Si.use.F, n0), +rel: Re.Rel(y, t, m, x, a, b), keeps: Empty) -> Go.Goal(gg, 3n+uu, n, f, r, t, m, +v => Si.Takes(f, v, gg, k, r, y), a, b, To.Top.look(Ne.link(y), x)):
  look(~Unit, ~Si.use.F, ~use.facts, n, gg, uu, f, r, t, m, x, a, b, y, Unit{}, k, le, n0, lt, below, rel, keeps)
