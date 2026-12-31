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

# The choices
# -----------

# one more when main rests
def rest(+l: L.Link) -> Nat:
  Bool.pick(Nat, L.Side.runs(L.Link.side(l, L.Who.one{})), 0n, 1n)

# the choices that are left after the next one
def Less(fate: Si.Vs(), rs: Si.Bytes(), e: Nat) -> Nat:
  match fate:
    case Nil{}: 0n
    case Con{_, more}: Nat.add(e, 1n+Nat.double(Nat.add(List.length(&2, Bool, more), Si.rslen(rs))))

def less(r: Ho.Run, e: Nat) -> Nat:
  match r:
    case Ho.Run{fate, rs, _}: Less(fate, rs, e)

def less.left(r: Ho.Run, +e: Nat) -> Tu.Left(r, e, less(r, e)):
  match r:
    case Ho.Run{Nil{}, _, _}: {==}
    case Ho.Run{Con{_, +more}, +rs, _}:
      +d: Nat = 1n+Nat.double(Nat.add(List.length(&2, Bool, more), Si.rslen(rs)))
      Equal.sym(Nat, Nat.add(e, 1n+d), 1n+Nat.add(e, d), K.add.succ(e, d))

def less.fit(r: Ho.Run, +e: Nat) -> Sa.Fit(Si.Run.fate(r), less(r, e), Si.Needs(r, e)):
  match r:
    case Ho.Run{Nil{}, _, _}: {==}
    case Ho.Run{Con{_, +more}, +rs, _}:
      +d: Nat = 1n+Nat.double(Nat.add(List.length(&2, Bool, more), Si.rslen(rs)))
      %K.add.succ(e, d) : Si.NLe(_, Nat.add(e, 1n+d))
      K.le.refl(Nat.add(e, 1n+d))

# What comes after the message
# ----------------------------

def ask.at(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, +n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +fate: List<&2, Bool>, +rs: Si.Bytes(), +seen: Si.Bytes(), +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +c: Ctx, +j: U32, +bs: T.Bytes(), +es: List<&2, Ro.Entry>, +ns: List<&2, Ro.Note>, +sp: Ro.Spot,
  below: Si.Below(~Ctx, ~F, n), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b), next: Fa.Told.next(F(c), Ne.both(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{}), Some{Ro.Tell{es, ns, Ro.Last.ask{sp}}}, rs),
  g: Si.Rng(x, j, t, m, bs)) ->
  Go.Goal(gg, 1n+uu, n, f, Ho.Run{fate, rs, seen}, t, m, +v => Si.Asked(f, v, gg, Ne.Y{ya, yb, l, z, la, ra, lb, rb}, bs, fate, rs, seen), a, b, To.Top.ask(N.Heap.get(~H.Range, x, j), l, x)):
  match g:
    case Tuple{+g, Tuple{+eg, +has}}:
      %Equal.sym(Maybe<&2, H.Range>, N.Heap.get(~H.Range, x, j), Some{g}, eg) : Go.Goal(gg, 1n+uu, n, f, Ho.Run{fate, rs, seen}, t, m, +v => Si.Asked(f, v, gg, Ne.Y{ya, yb, l, z, la, ra, lb, rb}, bs, fate, rs, seen), a, b, To.Top.ask(_, l, x))
      Si.ask.if(~Ctx, ~F, rs, n, gg, uu, f, fate, seen, t, m, x, a, b, ya, yb, l, z, la, ra, lb, rb, c, es, ns, sp, g, bs, below, rel, next, has)

def last.ask(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, +n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +c: Ctx, +i: Nat, +size: Nat, +es: List<&2, Ro.Entry>,
  below: Si.Below(~Ctx, ~F, n), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b),
  h: Fa.Told.goes_on(Ne.both(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{}), Some{Ro.Tell{es, Nil{}, Ro.Last.ask{Ro.Spot{i, size}}}}) &
    Fa.Told.next(F(c), Ne.both(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{}), Some{Ro.Tell{es, Nil{}, Ro.Last.ask{Ro.Spot{i, size}}}}, Si.Run.rs(r))) ->
  Go.Goal(gg, 1n+uu, n, f, r, t, m, +v => Sa.Next(f, v, gg, Si.Needs(r, rest(l)), Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Ro.Tell{es, Nil{}, Ro.Last.ask{Ro.Spot{i, size}}}, Si.Run.rs(r), Si.qs(r)), a, b, To.Top.last(Ro.Last.ask{Ro.Spot{i, size}}, l, x)):
  match r:
    case Ho.Run{+fate, +rs, +seen}:
      (on, next) = h
      (+bs, +e) = on
      +y: Ne.Y = Ne.Y{ya, yb, l, z, la, ra, lb, rb}
      +j: U32 = U32.from_nat(i)
      d => Sa.asked.if(rs, f, Go.run(n, f, Ho.Run{fate, rs, seen}, t, m, a, b, To.Top.last(Ro.Last.ask{Ro.Spot{i, size}}, l, x)), gg, y, i, size, bs, fate, rest(l), seen, e,
        ask.at(~Ctx, ~F, n, gg, uu, f, fate, rs, seen, t, m, x, a, b, ya, yb, l, z, la, ra, lb, rb, c, j, bs, es, Nil{}, Ro.Spot{i, size}, below, rel, next,
          Si.ranged(x, z, j, t, m, bs, Go.rel.same(ya, yb, l, z, la, ra, lb, rb, t, m, x, a, b, rel), Si.body.read(N.Heap.get(~T.Bytes(), z, j), size, bs, e)))(d))

def last.goes(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, ~facts: Ma.FF(~Ctx, ~F), +n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +c: Ctx,
  below: Si.Below(~Ctx, ~F, n), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b), +calm: {On.asked(l) == Nil{} : L.Us()},
  h: Fa.Act.goes_on(Ne.both(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{}), L.Link.act(l, L.Who.one{})) & Pi.Row(F(c)(Si.Run.rs(r)), Ne.Y{ya, yb, l, z, la, ra, lb, rb})) ->
  Go.Goal(gg, 5n+uu, n, f, r, t, m, +v => Sa.Hears(f, v, gg, Si.Needs(r, rest(l)), Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{}, Si.Run.rs(r), Si.qs(r)), a, b, To.Top.picks(L.Side.runs(L.Link.side(l, L.Who.one{})), L.Side.runs(L.Link.side(l, L.Who.two{})), l, x)):
  (on, next) = h
  +one: Bool = L.Side.runs(L.Link.side(l, L.Who.one{}))
  +two: Bool = L.Side.runs(L.Link.side(l, L.Who.two{}))
  +i: Nat = less(r, rest(l))
  d => Sa.turn.hears(f, Go.run(n, f, r, t, m, a, b, To.Top.picks(one, two, l, x)), gg, i, Si.Needs(r, rest(l)), r, Ne.Y{ya, yb, l, z, la, ra, lb, rb}, less.fit(r, rest(l)),
    Pi.picks(~Ctx, ~F, ~facts, one, two, n, gg, uu, f, r, t, m, x, a, b, ya, yb, l, z, la, ra, lb, rb, c, i, less.left(r, rest(l)), below, rel, {==}, {==}, calm, on, next)(d))

def none.on(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, +c: Ctx, +y: Ne.Y, +w: Ro.Tell, +rs: Si.Bytes(), -G: Type, no: Fa.Told.goes_on(Ne.both(y, Nil{}), Some{w}) -> Empty, h: Fa.Told.goes_on(Ne.both(y, Nil{}), Some{w}) & Fa.Told.next(F(c), Ne.both(y, Nil{}), Some{w}, rs)) -> G:
  (on, _) = h
  Empty.absurd(G, no(on))

# LEMMA
def lasts(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, ~facts: Ma.FF(~Ctx, ~F), w: Ro.Tell, y: Ne.Y, +n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act, +c: Ctx,
  below: Si.Below(~Ctx, ~F, n), +rel: Re.Rel(y, t, m, x, a, b), +calm: Sa.Calm(Hd.Tell.last(w), Ne.link(y)),
  h: Fa.Told.goes_on(Ne.both(y, Nil{}), Some{w}) & Fa.Told.next(F(c), Ne.both(y, Nil{}), Some{w}, Si.Run.rs(r))) ->
  Go.Goal(gg, 5n+uu, n, f, r, t, m, +v => Sa.Next(f, v, gg, Si.Needs(r, rest(Ne.link(y))), y, w, Si.Run.rs(r), Si.qs(r)), a, b, To.Top.last(Hd.Tell.last(w), Ne.link(y), x)):
  match w y:
    case Ro.Tell{+es, Nil{}, Ro.Last.ask{Ro.Spot{+i, +size}}} Ne.Y{+ya, +yb, +l, +z, +la, +ra, +lb, +rb}:
      last.ask(~Ctx, ~F, n, gg, 4n+uu, f, r, t, m, x, a, b, ya, yb, l, z, la, ra, lb, rb, c, i, size, es, below, rel, h)
    case Ro.Tell{+es, Nil{}, Ro.Last.go{}} Ne.Y{+ya, +yb, +l, +z, +la, +ra, +lb, +rb}: last.goes(~Ctx, ~F, ~facts, n, gg, uu, f, r, t, m, x, a, b, ya, yb, l, z, la, ra, lb, rb, c, below, rel, calm, h)
    case Ro.Tell{+es, Nil{}, Ro.Last.wait{+cs}} +y:
      none.on(~Ctx, ~F, c, y, Ro.Tell{es, Nil{}, Ro.Last.wait{cs}}, Si.Run.rs(r), Go.Goal(gg, 5n+uu, n, f, r, t, m, +v => Sa.Next(f, v, gg, Si.Needs(r, rest(Ne.link(y))), y, Ro.Tell{es, Nil{}, Ro.Last.wait{cs}}, Si.Run.rs(r), Si.qs(r)), a, b, To.Top.last(Ro.Last.wait{cs}, Ne.link(y), x)), no => no, h)
    case Ro.Tell{+es, Con{+n0, +ns}, Ro.Last.wait{+cs}} +y:
      none.on(~Ctx, ~F, c, y, Ro.Tell{es, Con{n0, ns}, Ro.Last.wait{cs}}, Si.Run.rs(r), Go.Goal(gg, 5n+uu, n, f, r, t, m, +v => Sa.Next(f, v, gg, Si.Needs(r, rest(Ne.link(y))), y, Ro.Tell{es, Con{n0, ns}, Ro.Last.wait{cs}}, Si.Run.rs(r), Si.qs(r)), a, b, To.Top.last(Ro.Last.wait{cs}, Ne.link(y), x)), no => no, h)
    case Ro.Tell{+es, Con{+n0, +ns}, Ro.Last.go{}} +y:
      none.on(~Ctx, ~F, c, y, Ro.Tell{es, Con{n0, ns}, Ro.Last.go{}}, Si.Run.rs(r), Go.Goal(gg, 5n+uu, n, f, r, t, m, +v => Sa.Next(f, v, gg, Si.Needs(r, rest(Ne.link(y))), y, Ro.Tell{es, Con{n0, ns}, Ro.Last.go{}}, Si.Run.rs(r), Si.qs(r)), a, b, To.Top.last(Ro.Last.go{}, Ne.link(y), x)), no => no, h)
    case Ro.Tell{+es, Con{+n0, +ns}, Ro.Last.ask{+sp}} +y:
      none.on(~Ctx, ~F, c, y, Ro.Tell{es, Con{n0, ns}, Ro.Last.ask{sp}}, Si.Run.rs(r), Go.Goal(gg, 5n+uu, n, f, r, t, m, +v => Sa.Next(f, v, gg, Si.Needs(r, rest(Ne.link(y))), y, Ro.Tell{es, Con{n0, ns}, Ro.Last.ask{sp}}, Si.Run.rs(r), Si.qs(r)), a, b, To.Top.last(Ro.Last.ask{sp}, Ne.link(y), x)), no => no, h)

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

# main runs after the message when it ran before it
def left.flags(o: L.Out, y: Ne.Y) -> F.E(Ne.Out.l(o), Ne.link(Ne.left(o, y))):
  match o y:
    case L.Out{+l, _} Ne.Y{_, _, _, _, _, _, _, _}: Ou.gone.flags(l, Nil{})

def rest.same(+k: L.Link, +l: L.Link, e: F.E(k, l)) -> {rest(l) == rest(k) : Nat}:
  Equal.cong(Bool, Nat, b => Bool.pick(Nat, b, 0n, 1n), L.Side.runs(L.Link.side(l, L.Who.one{})), L.Side.runs(L.Link.side(k, L.Who.one{})),
    K.trans3(Bool, L.Side.runs(L.Link.side(l, L.Who.one{})), Mo.Flag.runs(Re.flag(l, L.Who.one{})), Mo.Flag.runs(Re.flag(k, L.Who.one{})), L.Side.runs(L.Link.side(k, L.Who.one{})), Mo.runs.is(l, L.Who.one{}),
      Equal.cong(F.Flags, Bool, p => Mo.Flag.runs(Mo.at(p, L.Who.one{})), F.flags(l), F.flags(k), e), Equal.sym(Bool, L.Side.runs(L.Link.side(k, L.Who.one{})), Mo.Flag.runs(Re.flag(k, L.Who.one{})), Mo.runs.is(k, L.Who.one{}))))

def spoke.rest(+y: Ne.Y) -> {rest(Ne.link(Ne.spoke(y))) == Si.rests(y) : Nat}:
  rest.same(Ne.link(Ne.started(y)), Ne.link(Ne.spoke(y)), F.tr(Ne.link(Ne.started(y)), Ne.Out.l(Ne.out(y)), Ne.link(Ne.spoke(y)), out.flags(y), left.flags(Ne.out(y), Ne.started(y))))

def says.zero(+gg: Nat, +f: Ho.Fix, +m: Nat, +y: Ne.Y, r: Ho.Run) -> Go.Zero(gg, v => Si.Says(f, v, gg, 1n, m, y, Si.Run.rs(r), Si.qs(r)), r):
  match r:
    case Ho.Run{+fate, +rs, +seen}:
      +r: Ho.Run = Ho.Run{fate, rs, seen}
      Si.zero.if(Nat.is_le(gg, Go.Most()), v => Si.Says(f, v, gg, 1n, m, y, Si.Run.rs(r), Si.qs(r)), Lo.Fin{Oc.Outcome.not_done{}, Lo.reqs(r)}, e => Si.Alt.cut{Tuple{{==}, Si.room.one(gg, e)}})

# the message, and what comes after it
def speaks(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, ~facts: Ma.FF(~Ctx, ~F), +y: Ne.Y, +n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act, +c: Ctx,
  below: Si.Below(~Ctx, ~F, n), +rel: Re.Rel(Ne.started(y), t, m, x, a, b), once: He.Once(Fa.Out.gone(Ne.out(y))), +flat: Si.Flat(y), +e: {Ne.full(y) == False{} : Bool}, goes: Fa.Said.goes_on(F(c), Si.Run.rs(r), Ne.said(y, Nil{}))) ->
  Go.Goal(gg, 6n+uu, n, f, r, t, m, +v => Si.Says(f, v, gg, 1n, Si.Needs(r, Si.rests(y)), y, Si.Run.rs(r), Si.qs(r)), a, b, To.Top.out(Ne.link(Ne.started(y)), x)):
  +k: Nat = Si.Needs(r, Si.rests(y))
  Ou.outs(Ne.out(y), Ne.started(y), n, gg, 5n+uu, f, r, t, m, x, a, b, +v => Si.Says(f, v, gg, 1n, k, y, Si.Run.rs(r), Si.qs(r)), says.zero(gg, f, k, y, r), rel, out.flags(y), (%out.gone(Ne.out(y)) : He.Once(_); once),
    +j => +lj => +t2 => +m2 => +x2 => +rel2 => d =>
      (+v: Lo.Fin = Go.run(j, f, r, t2, m2, a, b, To.Top.last(Hd.Tell.last(Ne.Out.w(Ne.out(y))), Ne.link(Ne.spoke(y)), x2));
       Sa.next.says(f, v, gg, k, y, Si.Run.rs(r), Si.qs(r), flat, e,
        (%spoke.rest(y) : Sa.Next(f, v, gg, Si.Needs(r, _), Ne.spoke(y), Ne.Out.w(Ne.out(y)), Si.Run.rs(r), Si.qs(r));
         lasts(~Ctx, ~F, ~facts, Ne.Out.w(Ne.out(y)), Ne.spoke(y), j, gg, uu, f, r, t2, m2, x2, a, b, c, +g => lg => below(g)(K.lt.le.lt(g, j, n, lg, lj)), rel2, Sa.left.calm(Ne.out(y), Ne.started(y), Sa.out.calm(Ne.link(Ne.started(y)))), goes.of(F(c), y, Si.Run.rs(r), e, goes))(d)))))

def use.speaks(+y: Ne.Y, +n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act, below: Si.Below(~Unit, ~Si.use.F, n), +rel: Re.Rel(Ne.started(y), t, m, x, a, b), once: He.Once(Fa.Out.gone(Ne.out(y))), +flat: Si.Flat(y), +e: {Ne.full(y) == False{} : Bool}, goes: Fa.Said.goes_on(Si.use.F(Unit{}), Si.Run.rs(r), Ne.said(y, Nil{}))) ->
  Go.Goal(gg, 6n+uu, n, f, r, t, m, +v => Si.Says(f, v, gg, 1n, Si.Needs(r, Si.rests(y)), y, Si.Run.rs(r), Si.qs(r)), a, b, To.Top.out(Ne.link(Ne.started(y)), x)):
  speaks(~Unit, ~Si.use.F, ~Ma.use.facts, y, n, gg, uu, f, r, t, m, x, a, b, Unit{}, below, rel, once, flat, e, goes)
