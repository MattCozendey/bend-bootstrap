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
import ./top_turn.bend as Tu
import ./top_help.bend as Hp
import ./top_main.bend as Ma
import ./top_one.bend as On

# What the pair does then
# -----------------------

# without an entry of the machines the pair takes main, and no place is taken
def Default(fate: Si.Vs(), +j: Nat, +ts: List<&2, N.Take>) -> Data:
  match fate:
    case Nil{}: K.P2({j == 0n : Nat}, {ts == [Ne.taker(L.Who.one{}, False{})] : List<&2, N.Take>})
    case Con{_, _}: Unit

# the pair y hears an empty row, takes in some roles, and speaks. i: how many choices are left after this one
def Turn(+f: Ho.Fix, +v: Lo.Fin, +gg: Nat, +i: Nat, +r: Ho.Run, +y: Ne.Y) -> Data:
  M.Ex(Nat, j => M.Ex(List<&2, N.Take>, ts => K.P2(Default(Si.Run.fate(r), j, ts), Si.Taking(f, v, gg, i, Ne.quiet(y, j), Si.Run.rs(r), Si.qs(r), ts))))

def default.nil(fate: Si.Vs()) -> Default(fate, 0n, [Ne.taker(L.Who.one{}, False{})]):
  match fate:
    case Nil{}: Tuple{{==}, {==}}
    case Con{_, _}: Unit{}

def default.free(r: Ho.Run, -j: Nat, -ts: List<&2, N.Take>, h: Tu.Entry(r)) -> Default(Si.Run.fate(r), j, ts):
  match r:
    case Ho.Run{Nil{}, _, _}: Empty.absurd(K.P2({j == 0n : Nat}, {ts == [Ne.taker(L.Who.one{}, False{})] : List<&2, N.Take>}), h)
    case Ho.Run{Con{_, _}, _, _}: Unit{}

def turn.zero(+gg: Nat, +f: Ho.Fix, +i: Nat, +y: Ne.Y, r: Ho.Run) -> Go.Zero(gg, v => Turn(f, v, gg, i, r, y), r):
  match r:
    case Ho.Run{+fate, +rs, +seen}:
      +r: Ho.Run = Ho.Run{fate, rs, seen}
      Si.zero.if(Nat.is_le(gg, Go.Most()), v => Turn(f, v, gg, i, r, y), Lo.Fin{Oc.Outcome.not_done{}, Lo.reqs(r)}, e => Tuple{0n, Tuple{[Ne.taker(L.Who.one{}, False{})], Tuple{default.nil(fate), Si.Alt.cut{Tuple{{==}, Si.room.two(gg, e)}}}}})

# the choices after this one: enough for the next pair, and for one where main runs
def left.next(r: Ho.Run, +e: Nat, +i: Nat, h: Tu.Left(r, e, i)) -> Si.NLe(Si.Needs(Ho.Run.next(r), 1n), i):
  match r:
    case Ho.Run{Nil{}, _, _}: K.le.of_zero(i)
    case Ho.Run{Con{_, +more}, +rs, _}:
      +j: Nat = Nat.double(Nat.add(List.length(&2, Bool, more), Si.rslen(rs)))
      +w: {i == 1n+Nat.add(j, e) : Nat} = K.succ.inj(i, 1n+Nat.add(j, e), Equal.trans(Nat, 1n+i, Nat.add(e, 2n+j), 2n+Nat.add(j, e), h, K.add.comm(e, 2n+j)))
      %Equal.sym(Nat, i, 1n+Nat.add(j, e), w) : Si.NLe(Si.Need(more, rs, 1n), _)
      K.le.trans(Si.Need(more, rs, 1n), 1n+j, 1n+Nat.add(j, e), Tu.need.next(more, rs), (%K.add.comm(e, j) : Si.NLe(j, _); K.le.right(e, j)))

def left.wakes(r: Ho.Run, +i: Nat, h: Tu.Left(r, 1n, i)) -> Si.NLe(Si.Needs(r, 0n), i):
  match r:
    case Ho.Run{Nil{}, _, _}: K.le.of_zero(i)
    case Ho.Run{Con{_, +more}, +rs, _}:
      +j: Nat = Nat.double(1n+Nat.add(List.length(&2, Bool, more), Si.rslen(rs)))
      %Equal.sym(Nat, i, j, K.succ.inj(i, j, h)) : Si.NLe(j, _)
      K.le.refl(j)

# Main runs
# ---------

def Fine(+l: L.Link, +ya: I.X, +ra: T.Bytes()) -> Type:
  {L.Side.runs(L.Link.side(l, L.Who.one{})) == True{} : Bool} -> Fa.Pulse.is_fair(L.Who.one{}, Re.ran(L.Who.one{}, ya, ra))

def K0(r: Ho.Run, p: H.Pulse<I.X>, l: L.Link) -> Nat:
  +r = r
  On.Count(Ho.Run.yes(r), p, On.Dead(l), Ho.Run.yes(Ho.Run.next(r)))

def one.pair(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, ~facts: Ma.FF(~Ctx, ~F), +p: H.Pulse<I.X>, +n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +b: Ho.Act, +y0: I.X,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +c: Ctx, +i: Nat, +le: Si.NLe(Si.Needs(Ho.Run.next(r), 1n), i),
  below: Si.Below(~Ctx, ~F, n), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, Ho.Act.runs{y0, p}, b), +ep: {Re.ran(L.Who.one{}, ya, ra) == Some{p} : Re.MX()},
  +runs: {L.Side.runs(L.Link.side(l, L.Who.one{})) == True{} : Bool}, +calm: {On.asked(l) == Nil{} : L.Us()},
  h: Fine(L.Link.next(l, Fa.twos(K0(r, p, l))), ya, ra) & Fa.Took.keeps(F(c)(Si.Run.rs(Ho.Run.next(r))), Fa.take(Ne.both(Ne.quiet(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, K0(r, p, l)), Nil{}), L.Who.one{}, Ho.Run.yes(r)))) ->
  Go.Goal(gg, 5n+uu, n, f, r, t, m, +v => On.Firsts(f, v, gg, i, Ho.Run.next(r), Ho.Run.yes(r), Ne.quiet(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, K0(r, p, l))), Ho.Act.runs{y0, p}, b, To.Top.take(L.Who.one{}, l, x)):
  (fair, keeps) = h
  On.one.at(~Ctx, ~F, ~facts, Ho.Run.yes(r), p, n, gg, uu, f, r, t, m, x, b, y0, ya, yb, l, z, la, ra, lb, rb, c, i, le, below, rel, {==}, ep, runs, Ma.rel.places(ya, yb, l, z, la, ra, lb, rb, t, m, x, Ho.Act.runs{y0, p}, b, rel),
    Hp.runs.flag(Ho.Act.runs{y0, p}, Re.flag(l, L.Who.one{}), ya, Re.ran(L.Who.one{}, ya, ra), Hp.side.runs(l, L.Who.one{}, runs), Go.rel.one(ya, yb, l, z, la, ra, lb, rb, t, m, x, Ho.Act.runs{y0, p}, b, rel)), calm,
    (%ep : Fa.Pulse.is_fair(L.Who.one{}, _); fair(On.next.runs(l, Fa.twos(K0(r, p, l)), runs))), keeps)

# F after the next row, for all places
def Row(-F: X.P() -> Type, +y: Ne.Y) -> Type:
  @+k: Nat -> @+cs: Si.Cs() -> F(Fa.heard(Ne.both(y, Nil{}), Nil{}, k, cs))

def tell.none(t: Maybe<&2, Ro.Tell>, is_dead: Bool) -> {On.Tell.places(t, is_dead, False{}) == 0n : Nat}:
  match t is_dead:
    case None{} _: {==}
    case Some{Ro.Tell{_, _, _}} True{}: {==}
    case Some{Ro.Tell{_, _, _}} False{}: {==}

def pulse.none(p: H.Pulse<I.X>, -is_dead: Bool, e: @+t: Maybe<&2, Ro.Tell> -> {On.Tell.places(t, is_dead, False{}) == 0n : Nat}) -> {On.Pulse.places(p, is_dead, False{}) == 0n : Nat}:
  match p:
    case H.Pulse.reply{_, bs}: e(Rd.Tell.read(bs))
    case H.Pulse.end{_, _}: {==}

# without an entry main is not lost, and no call goes to the helper
def one.default(r: Ho.Run, +p: H.Pulse<I.X>, +l: L.Link, ts: List<&2, N.Take>, no: Si.NoTake(Si.Run.fate(Ho.Run.next(r)), ts)) -> Default(Si.Run.fate(r), K0(r, p, l), Con{Ne.taker(L.Who.one{}, Ho.Run.yes(r)), ts}):
  match r:
    case Ho.Run{Nil{}, _, _}: Tuple{pulse.none(p, On.Dead(l), +t => tell.none(t, On.Dead(l))), Equal.cong(List<&2, N.Take>, List<&2, N.Take>, q => Con{Ne.taker(L.Who.one{}, False{}), q}, ts, Nil{}, no)}
    case Ho.Run{Con{_, _}, _, _}: Unit{}

# a decision more changes nothing for the pair
def taking.next(+f: Ho.Fix, +v: Lo.Fin, +gg: Nat, +i: Nat, r: Ho.Run, +y: Ne.Y, -ts: List<&2, N.Take>, h: Si.Taking(f, v, gg, i, y, Si.Run.rs(Ho.Run.next(r)), Si.qs(Ho.Run.next(r)), ts)) -> Si.Taking(f, v, gg, i, y, Si.Run.rs(r), Si.qs(r), ts):
  match r:
    case Ho.Run{Nil{}, _, _}: h
    case Ho.Run{Con{_, _}, _, _}: h

def turn.first(+f: Ho.Fix, +v: Lo.Fin, +gg: Nat, +i: Nat, +r: Ho.Run, +p: H.Pulse<I.X>, +l: L.Link, +y: Ne.Y, h: On.Firsts(f, v, gg, i, Ho.Run.next(r), Ho.Run.yes(r), Ne.quiet(y, K0(r, p, l)))) -> Turn(f, v, gg, i, r, y):
  match h:
    case Tuple{+ts, Tuple{no, more}}:
      Tuple{K0(r, p, l), Tuple{Con{Ne.taker(L.Who.one{}, Ho.Run.yes(r)), ts}, Tuple{one.default(r, p, l, ts, no), taking.next(f, v, gg, i, r, Ne.quiet(y, K0(r, p, l)), Con{Ne.taker(L.Who.one{}, Ho.Run.yes(r)), ts}, more)}}}

def one.going(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, ~facts: Ma.FF(~Ctx, ~F), +n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +c: Ctx, +i: Nat, +le: Si.NLe(Si.Needs(Ho.Run.next(r), 1n), i),
  below: Si.Below(~Ctx, ~F, n), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b), +runs: {L.Side.runs(L.Link.side(l, L.Who.one{})) == True{} : Bool}, +calm: {On.asked(l) == Nil{} : L.Us()},
  next: Row(F(c)(Si.Run.rs(r)), Ne.Y{ya, yb, l, z, la, ra, lb, rb}), g: Re.Going(a, Re.ran(L.Who.one{}, ya, ra))) ->
  Go.Goal(gg, 5n+uu, n, f, r, t, m, +v => Turn(f, v, gg, i, r, Ne.Y{ya, yb, l, z, la, ra, lb, rb}), a, b, To.Top.take(L.Who.one{}, l, x)):
  match g:
    case Tuple{+y0, Tuple{+p, Tuple{+ea, +ep}}}:
      +y: Ne.Y = Ne.Y{ya, yb, l, z, la, ra, lb, rb}
      +k: Nat = K0(r, p, l)
      +yq: Ne.Y = Ne.quiet(y, k)
      +r1: Ho.Run = Ho.Run.next(r)
      +rel2: Re.Rel(y, t, m, x, Ho.Act.runs{y0, p}, b) = (%ea : Re.Rel(y, t, m, x, _, b); rel)
      %Equal.sym(Ho.Act, a, Ho.Act.runs{y0, p}, ea) : Go.Goal(gg, 5n+uu, n, f, r, t, m, +v => Turn(f, v, gg, i, r, y), _, b, To.Top.take(L.Who.one{}, l, x))
      d => turn.first(f, Go.run(n, f, r, t, m, Ho.Act.runs{y0, p}, b, To.Top.take(L.Who.one{}, l, x)), gg, i, r, p, l, y,
        one.pair(~Ctx, ~F, ~facts, p, n, gg, uu, f, r, t, m, x, b, y0, ya, yb, l, z, la, ra, lb, rb, c, i, le, below, rel2, ep, runs, calm,
          Ma.fact.one(F(c), facts(c))(Si.Run.rs(r1))(Ne.both(yq, Nil{}))(L.Who.one{})(Ho.Run.yes(r))(
            (%Equal.sym(Si.Bytes(), Si.Run.rs(r1), Si.Run.rs(r), Tu.next.rs(r)) : F(c)(_)(Ne.both(yq, Nil{})); %Ne.quiet.is(y, k, Nil{}, Nil{}) : F(c)(Si.Run.rs(r))(_); next(k)(Nil{}))))(d))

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

def turn.free(+f: Ho.Fix, +v: Lo.Fin, +gg: Nat, +i: Nat, +r: Ho.Run, +y: Ne.Y, e: {Ne.quiet(y, 0n) == y : Ne.Y}, en: Tu.Entry(r), h: Tu.Takens(f, v, gg, i, r, y)) -> Turn(f, v, gg, i, r, y):
  match h:
    case Tuple{+ts, more}: Tuple{0n, Tuple{ts, Tuple{default.free(r, 0n, ts, en), (%Equal.sym(Ne.Y, Ne.quiet(y, 0n), y, e) : Si.Taking(f, v, gg, i, _, Si.Run.rs(r), Si.qs(r), ts); more)}}}

# the pair takes main, which does not run
def Wakes(+f: Ho.Fix, +v: Lo.Fin, +gg: Nat, +i: Nat, +r: Ho.Run, +y: Ne.Y) -> Data:
  Si.Taking(f, v, gg, i, y, Si.Run.rs(r), Si.qs(r), [Ne.taker(L.Who.one{}, False{})])

def turn.wakes(+f: Ho.Fix, +v: Lo.Fin, +gg: Nat, +i: Nat, +r: Ho.Run, +y: Ne.Y, e: {Ne.quiet(y, 0n) == y : Ne.Y}, h: Wakes(f, v, gg, i, r, y)) -> Turn(f, v, gg, i, r, y):
  Tuple{0n, Tuple{[Ne.taker(L.Who.one{}, False{})], Tuple{default.nil(Si.Run.fate(r)), (%Equal.sym(Ne.Y, Ne.quiet(y, 0n), y, e) : Wakes(f, v, gg, i, r, _); h)}}}

def row.none(-F: X.P() -> Type, +y: Ne.Y, +e: {Ne.quiet(y, 0n) == y : Ne.Y}, next: Row(F, y)) -> F(Ne.both(y, Nil{})):
  %e : F(Ne.both(_, Nil{}))
  %Ne.quiet.is(y, 0n, Nil{}, Nil{}) : F(_)
  next(0n)(Nil{})

# A call wakes main
# -----------------

def snd(-A: Type, -B: Type, h: A & B) -> B:
  (_, b) = h
  b

def starts.is(+ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +l2: L.Link, h: {L.Side.runs(L.Link.side(Fa.link(Fa.started(N.Both.with_link(~I.X, ~I.X, Ne.both(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{}), l2))), L.Who.one{})) == True{} : Bool}) ->
  Si.NLe(Si.rests(Ne.Y{ya, yb, l2, z, la, ra, lb, rb}), 0n):
  +y2: Ne.Y = Ne.Y{ya, yb, l2, z, la, ra, lb, rb}
  +e: {L.Side.runs(L.Link.side(Ne.link(Ne.started(y2)), L.Who.one{})) == True{} : Bool} =
    (%Ne.link.is(Ne.started(y2), Nil{}) : {L.Side.runs(L.Link.side(_, L.Who.one{})) == True{} : Bool};
     %Ne.started.is(y2, Nil{}) : {L.Side.runs(L.Link.side(Fa.link(_), L.Who.one{})) == True{} : Bool};
     h)
  %Equal.sym(Bool, L.Side.runs(L.Link.side(Ne.link(Ne.started(y2)), L.Who.one{})), True{}, e) : Si.NLe(Bool.pick(Nat, _, 0n, 1n), 0n)
  {==}

def acts(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, ~facts: Ma.FF(~Ctx, ~F), g: L.Acting, +n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +c: Ctx, +i: Nat, +le: Si.NLe(Si.Needs(r, 0n), i),
  below: Si.Below(~Ctx, ~F, n), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b), +rest: {Mo.Flag.runs(Re.flag(l, L.Who.one{})) == False{} : Bool}, +eg: {L.Link.act(l, L.Who.one{}) == g : L.Acting}, how: Mo.Acts(l, g), on: Fa.Act.goes_on(Ne.both(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{}), g),
  keeps: F(c)(Si.Run.rs(r))(Ne.both(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{}))) ->
  Go.Goal(gg, 1n+uu, n, f, r, t, m, +v => Wakes(f, v, gg, i, r, Ne.Y{ya, yb, l, z, la, ra, lb, rb}), a, b, To.Top.acts(g, x)):
  match g how:
    case L.Acting{+k, L.Act.take{L.Who.one{}}} Tuple{_, e}:
      K.ff(Go.Goal(gg, 1n+uu, n, f, r, t, m, +v => Wakes(f, v, gg, i, r, Ne.Y{ya, yb, l, z, la, ra, lb, rb}), a, b, To.Top.acts(L.Acting{k, L.Act.take{L.Who.one{}}}, x)),
        Equal.trans(Bool, False{}, Mo.Flag.runs(Re.flag(l, L.Who.one{})), True{}, Equal.sym(Bool, Mo.Flag.runs(Re.flag(l, L.Who.one{})), False{}, rest), e))
    case L.Acting{+k, L.Act.take{L.Who.two{}}} _: Empty.absurd(Go.Goal(gg, 1n+uu, n, f, r, t, m, +v => Wakes(f, v, gg, i, r, Ne.Y{ya, yb, l, z, la, ra, lb, rb}), a, b, To.Top.acts(L.Acting{k, L.Act.take{L.Who.two{}}}, x)), on)
    case L.Acting{+k, L.Act.take{L.Who.out{}}} _: Empty.absurd(Go.Goal(gg, 1n+uu, n, f, r, t, m, +v => Wakes(f, v, gg, i, r, Ne.Y{ya, yb, l, z, la, ra, lb, rb}), a, b, To.Top.acts(L.Acting{k, L.Act.take{L.Who.out{}}}, x)), on)
    case L.Acting{+k, L.Act.idle{}} _: Empty.absurd(Go.Goal(gg, 1n+uu, n, f, r, t, m, +v => Wakes(f, v, gg, i, r, Ne.Y{ya, yb, l, z, la, ra, lb, rb}), a, b, To.Top.acts(L.Acting{k, L.Act.idle{}}, x)), on)
    case L.Acting{+k, L.Act.wake{+u}} +e:
      +y: Ne.Y = Ne.Y{ya, yb, l, z, la, ra, lb, rb}
      +l2: L.Link = L.Link.wake(k, u)
      +y2: Ne.Y = Ne.Y{ya, yb, l2, z, la, ra, lb, rb}
      +v: Lo.Fin = Go.run(n, f, r, t, m, a, b, To.Top.acts(L.Acting{k, L.Act.wake{u}}, x))
      +rs: Si.Bytes() = Si.Run.rs(r)
      +qs: Si.Bytes() = Si.qs(r)
      +d => Tu.taking.step(f, v, gg, i, L.Who.one{}, False{}, y, y2, rs, qs, Nil{}, +ts => +cs => next => Ne.wakes(y, cs, q => Ne.takes(ts, q, next), k, u, eg), +ts => +cs => next => Ne.wakes(y, cs, q => Ne.takes(ts, q, next), k, u, eg), +ts => +cs => next => Ne.wakes(y, cs, q => Ne.takes(ts, q, next), k, u, eg),
        Si.taking.none(f, v, gg, i, y2, rs, qs, Go.one(n, gg, uu, f, r, t, m, a, b, To.Top{To.At.woken{}, l2, x}, H.Request.change{Ho.none()}, r, t, m, a, b, H.Answer.ok{}, +v => Si.Says(f, v, gg, 2n, i, y2, rs, qs), Tu.says.zero(gg, f, i, y2, r),
          Ho.change.none(f, r, t, m, a, b), Unit{}, d,
          +j => lt => Si.after.sim(~Ctx, ~F, j, gg, uu, f, r, t, m, x, a, b, y2, c, 0n, i, starts.is(ya, yb, l, z, la, ra, lb, rb, l2, on), le, below(j)(lt), Re.move(y, t, m, x, a, b, l2, F.tr(l, k, l2, e, Mo.wake(k, u)), rel),
            Tu.kept(F(c)(rs), L.Who.one{}, False{}, y, y2, Ne.wakes(y, Nil{}, Tu.stop(), k, u, eg),
              snd({L.Side.runs(L.Link.side(l, L.Who.one{})) == True{} : Bool} -> Fa.Pulse.is_fair(L.Who.one{}, Re.ran(L.Who.one{}, ya, ra)), Fa.Took.keeps(F(c)(rs), Fa.take(Ne.both(y, Nil{}), L.Who.one{}, False{})),
                Ma.fact.one(F(c), facts(c))(rs)(Ne.both(y, Nil{}))(L.Who.one{})(False{})(keeps)))))))

# The choice
# ----------

def needs.less(+r: Ho.Run, +i: Nat, le: Si.NLe(Si.Needs(r, 1n), i)) -> Si.NLe(Si.Needs(r, 0n), i):
  K.le.trans(Si.Needs(r, 0n), Si.Needs(r, 1n), i, Si.needs.more(r, 0n, 1n, {==}), le)

# r: the run before the decision
def waits(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, ~facts: Ma.FF(~Ctx, ~F), yes: Bool, +n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +c: Ctx, +i: Nat, +le: Si.NLe(Si.Needs(Ho.Run.next(r), 1n), i), +ey: {Ho.Run.yes(r) == yes : Bool}, +q: {Ne.quiet(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, 0n) == Ne.Y{ya, yb, l, z, la, ra, lb, rb} : Ne.Y},
  below: Si.Below(~Ctx, ~F, n), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b), +rest: {Mo.Flag.runs(Re.flag(l, L.Who.one{})) == False{} : Bool}, +runs: {L.Side.runs(L.Link.side(l, L.Who.two{})) == True{} : Bool}, on: Fa.Act.goes_on(Ne.both(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{}), L.Link.act(l, L.Who.one{})),
  keeps: F(c)(Si.Run.rs(Ho.Run.next(r)))(Ne.both(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{}))) ->
  Go.Goal(gg, 2n+uu, n, f, Ho.Run.next(r), t, m, +v => Turn(f, v, gg, i, r, Ne.Y{ya, yb, l, z, la, ra, lb, rb}), a, b, To.Top.next(To.Top{To.At.waits{}, l, x}, H.Answer.bit{yes})):
  match yes:
    case True{}:
      +y: Ne.Y = Ne.Y{ya, yb, l, z, la, ra, lb, rb}
      +r1: Ho.Run = Ho.Run.next(r)
      +v: Lo.Fin = Go.run(n, f, r1, t, m, a, b, To.Top.take(L.Who.two{}, l, x))
      d => turn.free(f, v, gg, i, r, y, q, Tu.yes.entry(r, ey), Tu.takens.next(f, v, gg, i, r, y, Ma.two.take(~Ctx, ~F, ~facts, n, gg, uu, f, r1, t, m, x, a, b, ya, yb, l, z, la, ra, lb, rb, c, i, Ma.needs.past(r1, i, le), below, rel, runs, keeps)(d)))
    case False{}:
      +y: Ne.Y = Ne.Y{ya, yb, l, z, la, ra, lb, rb}
      +r1: Ho.Run = Ho.Run.next(r)
      +v: Lo.Fin = Go.run(n, f, r1, t, m, a, b, To.Top.acts(L.Link.act(l, L.Who.one{}), x))
      d => turn.wakes(f, v, gg, i, r, y, q, taking.next(f, v, gg, i, r, y, [Ne.taker(L.Who.one{}, False{})],
        acts(~Ctx, ~F, ~facts, L.Link.act(l, L.Who.one{}), n, gg, uu, f, r1, t, m, x, a, b, ya, yb, l, z, la, ra, lb, rb, c, i, needs.less(r1, i, le), below, rel, rest, {==}, Mo.act(l, L.Who.one{}), on, keeps)(Go.w.less(gg, 1n+uu, n, d))))

def idle.one(+l: L.Link, e: {L.Side.runs(L.Link.side(l, L.Who.one{})) == False{} : Bool}) -> {Mo.Flag.runs(Re.flag(l, L.Who.one{})) == False{} : Bool}:
  Equal.trans(Bool, Mo.Flag.runs(Re.flag(l, L.Who.one{})), L.Side.runs(L.Link.side(l, L.Who.one{})), False{}, Equal.sym(Bool, L.Side.runs(L.Link.side(l, L.Who.one{})), Mo.Flag.runs(Re.flag(l, L.Who.one{})), Mo.runs.is(l, L.Who.one{})), e)

# LEMMA
def picks(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, ~facts: Ma.FF(~Ctx, ~F), one: Bool, two: Bool, +n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +c: Ctx, +i: Nat, +left: Tu.Left(r, Bool.pick(Nat, one, 0n, 1n), i),
  below: Si.Below(~Ctx, ~F, n), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b), +e1: {L.Side.runs(L.Link.side(l, L.Who.one{})) == one : Bool}, +e2: {L.Side.runs(L.Link.side(l, L.Who.two{})) == two : Bool}, +calm: {On.asked(l) == Nil{} : L.Us()},
  on: Fa.Act.goes_on(Ne.both(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{}), L.Link.act(l, L.Who.one{})), next: Row(F(c)(Si.Run.rs(r)), Ne.Y{ya, yb, l, z, la, ra, lb, rb})) ->
  Go.Goal(gg, 5n+uu, n, f, r, t, m, +v => Turn(f, v, gg, i, r, Ne.Y{ya, yb, l, z, la, ra, lb, rb}), a, b, To.Top.picks(one, two, l, x)):
  match one two:
    case True{} +two:
      one.going(~Ctx, ~F, ~facts, n, gg, uu, f, r, t, m, x, a, b, ya, yb, l, z, la, ra, lb, rb, c, i, left.next(r, 0n, i, left), below, rel, e1, calm, next,
        Re.going(a, Re.flag(l, L.Who.one{}), ya, Re.ran(L.Who.one{}, ya, ra), Hp.side.runs(l, L.Who.one{}, e1), Go.rel.one(ya, yb, l, z, la, ra, lb, rb, t, m, x, a, b, rel)))
    case False{} False{}:
      +y: Ne.Y = Ne.Y{ya, yb, l, z, la, ra, lb, rb}
      +q: {Ne.quiet(y, 0n) == y : Ne.Y} = quiet.nil(ya, yb, l, z, la, ra, lb, rb, calm, Ma.rel.places(ya, yb, l, z, la, ra, lb, rb, t, m, x, a, b, rel))
      d => turn.wakes(f, Go.run(n, f, r, t, m, a, b, To.Top.acts(L.Link.act(l, L.Who.one{}), x)), gg, i, r, y, q,
        acts(~Ctx, ~F, ~facts, L.Link.act(l, L.Who.one{}), n, gg, 4n+uu, f, r, t, m, x, a, b, ya, yb, l, z, la, ra, lb, rb, c, i, left.wakes(r, i, left), below, rel, idle.one(l, e1), {==}, Mo.act(l, L.Who.one{}), on, row.none(F(c)(Si.Run.rs(r)), y, q, next))(d))
    case False{} True{}:
      +y: Ne.Y = Ne.Y{ya, yb, l, z, la, ra, lb, rb}
      +q: {Ne.quiet(y, 0n) == y : Ne.Y} = quiet.nil(ya, yb, l, z, la, ra, lb, rb, calm, Ma.rel.places(ya, yb, l, z, la, ra, lb, rb, t, m, x, a, b, rel))
      +r1: Ho.Run = Ho.Run.next(r)
      +d => Go.one(n, gg, 4n+uu, f, r, t, m, a, b, To.Top{To.At.waits{}, l, x}, H.Request.decision{0n, H.Decision.wait{}}, r1, t, m, a, b, H.Answer.bit{Ho.Run.yes(r)}, +v => Turn(f, v, gg, i, r, y), turn.zero(gg, f, i, y, r),
        Ho.decision(f, r, t, m, a, b, H.Decision.wait{}), Unit{}, d,
        +j => +lt => waits(~Ctx, ~F, ~facts, Ho.Run.yes(r), j, gg, 2n+uu, f, r, t, m, x, a, b, ya, yb, l, z, la, ra, lb, rb, c, i, left.next(r, 1n, i, left), {==}, q, Si.lower(~Ctx, ~F, j, n, lt, below), rel, idle.one(l, e1), e2, on,
          (%Equal.sym(Si.Bytes(), Si.Run.rs(r1), Si.Run.rs(r), Tu.next.rs(r)) : F(c)(_)(Ne.both(y, Nil{})); row.none(F(c)(Si.Run.rs(r)), y, q, next))))

def use.picks(one: Bool, two: Bool, +n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act, +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +i: Nat, +left: Tu.Left(r, Bool.pick(Nat, one, 0n, 1n), i), below: Si.Below(~Unit, ~Si.use.F, n), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b), +e1: {L.Side.runs(L.Link.side(l, L.Who.one{})) == one : Bool}, +e2: {L.Side.runs(L.Link.side(l, L.Who.two{})) == two : Bool}, +calm: {On.asked(l) == Nil{} : L.Us()}, on: Fa.Act.goes_on(Ne.both(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{}), L.Link.act(l, L.Who.one{})), next: Row(Si.use.F(Unit{})(Si.Run.rs(r)), Ne.Y{ya, yb, l, z, la, ra, lb, rb})) ->
  Go.Goal(gg, 5n+uu, n, f, r, t, m, +v => Turn(f, v, gg, i, r, Ne.Y{ya, yb, l, z, la, ra, lb, rb}), a, b, To.Top.picks(one, two, l, x)):
  picks(~Unit, ~Si.use.F, ~Ma.use.facts, one, two, n, gg, uu, f, r, t, m, x, a, b, ya, yb, l, z, la, ra, lb, rb, Unit{}, i, left, below, rel, e1, e2, calm, on, next)
