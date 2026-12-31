# The coordinator takes in the helper
# ===================================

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

# A message reaches the link
# --------------------------

def places.nil(l: L.Link, h: Te.Ps(l, Nil{})) -> {L.Link.with_places(l, Nil{}) == l : L.Link}:
  match l:
    case L.Link{+main, +cap, +slots, +names, +shapes, +calls, +one, +two, +out, +ps, +ask, +asked, +loose, +gone}:
      Equal.cong(List<&2, L.Who>, L.Link, z => L.Link{main, cap, slots, names, shapes, calls, one, two, out, z, ask, asked, loose, gone}, Nil{}, ps, Equal.sym(List<&2, L.Who>, ps, Nil{}, h))

def last.same(e: Ro.Last, -w: L.Who, -l: L.Link, -q: Maybe<&2, L.Body>) -> {L.Link.last(Hd.last.of(e), w, l, q) == L.Link.last(e, w, l, q) : L.Link}:
  match e:
    case Ro.Last.go{}: {==}
    case Ro.Last.ask{Ro.Spot{_, _}}: {==}
    case Ro.Last.wait{_}: {==}

def taken.flags(+l: L.Link, +w: L.Who, e: {Re.flag(l, w) == Go.run.flag() : F.Flag}) -> Re.P(l, L.Link.taken(l, w), w, F.Flag{False{}, False{}}):
  Equal.trans(F.Flags, F.flags(L.Link.taken(l, w)), Mo.put(F.flags(l), w, F.Flag{False{}, Mo.Flag.dead(Re.flag(l, w))}), Mo.put(F.flags(l), w, F.Flag{False{}, False{}}), Mo.taken(l, w),
    Equal.cong(F.Flag, F.Flags, z => Mo.put(F.flags(l), w, F.Flag{False{}, Mo.Flag.dead(z)}), Re.flag(l, w), Go.run.flag(), e))

# a role that runs lives
def runs.flag(a: Ho.Act, +f: F.Flag, +x: I.X, +run: Re.MX(), e: {Mo.Flag.runs(f) == True{} : Bool}, h: Re.Agree(f, a, x, run)) -> {f == Go.run.flag() : F.Flag}:
  match a h:
    case Ho.Act.runs{_, _} Tuple{g, _}: g
    case Ho.Act.idle{_} Tuple{g, _}: Re.runs.no({f == Go.run.flag() : F.Flag}, f, False{}, e, g)
    case Ho.Act.ended{_} no: Empty.absurd({f == Go.run.flag() : F.Flag}, no)
    case Ho.Act.gone{} g: Re.runs.no({f == Go.run.flag() : F.Flag}, f, True{}, e, g)

def side.runs(+l: L.Link, +w: L.Who, e: {L.Side.runs(L.Link.side(l, w)) == True{} : Bool}) -> {Mo.Flag.runs(Re.flag(l, w)) == True{} : Bool}:
  Equal.trans(Bool, Mo.Flag.runs(Re.flag(l, w)), L.Side.runs(L.Link.side(l, w)), True{}, Equal.sym(Bool, L.Side.runs(L.Link.side(l, w)), Mo.Flag.runs(Re.flag(l, w)), Mo.runs.is(l, w)), e)

# The helper speaks
# -----------------

def MH() -> Data:
  Maybe<&2, To.Heard>

def two.act(+l: L.Link, +x: N.Heap<H.Range>, +head: T.Bytes(), +ps: List<&2, H.Part>, +x2: N.Heap<H.Range>, +rev: Hd.Ps(), +ns: List<&2, Ro.Note>, +e: Ro.Last, +q: Maybe<&2, L.Body>, h: Te.Ps(l, Nil{}),
  read: {To.Heard.read(head, ps, x) == Some{To.Heard{x2, rev, ns, Hd.last.of(e), q}} : MH()}) ->
  {To.Top.taken(L.Who.two{}, H.Answer.output{head, ps}, l, x) == To.Top.say(L.Link.told(l, L.Who.two{}, rev, ns, e, q), x2) : To.Act()}:
  %Equal.sym(MH(), To.Heard.read(head, ps, x), Some{To.Heard{x2, rev, ns, Hd.last.of(e), q}}, read) : {To.Top.heard(_, L.Who.two{}, l, x) == To.Top.say(L.Link.told(l, L.Who.two{}, rev, ns, e, q), x2) : To.Act()}
  %Equal.sym(L.Link, L.Link.with_places(l, Nil{}), l, places.nil(l, h)) : {To.Top.say(L.Link.told(_, L.Who.two{}, rev, ns, Hd.last.of(e), q), x2) == To.Top.say(L.Link.told(l, L.Who.two{}, rev, ns, e, q), x2) : To.Act()}
  Equal.cong(L.Link, To.Act(), z => To.Top.say(z, x2), L.Link.told(l, L.Who.two{}, rev, ns, Hd.last.of(e), q), L.Link.told(l, L.Who.two{}, rev, ns, e, q), last.same(e, L.Who.two{}, L.Link.notes(ns, L.Who.two{}, L.Link.parts(rev, L.Who.two{}, l)), q))

def idle.flag() -> F.Flag:
  F.Flag{False{}, False{}}

def says.next(+gg: Nat, +f: Ho.Fix, +k: Nat, +y: Ne.Y, r: Ho.Run) -> Go.Zero(gg, v => Si.Says(f, v, gg, 2n, k, y, Si.Run.rs(Ho.Run.next(r)), Si.qs(Ho.Run.next(r))), r):
  match r:
    case Ho.Run{Nil{}, +rs, +seen}: Tu.says.zero(gg, f, k, y, Ho.Run{Nil{}, rs, seen})
    case Ho.Run{Con{_, +fate}, +rs, +seen}: Tu.says.zero(gg, f, k, y, Ho.Run{fate, rs, seen})

def two.said(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, +n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +y0: I.X,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +c: Ctx, +yy: I.X, +w: Ro.Tell, +k: Nat, +le: Si.NLe(Si.Needs(Ho.Run.next(r), 1n), k),
  below: Si.Below(~Ctx, ~F, n), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, Ho.Act.runs{y0, H.Pulse.reply{yy, Ro.Tell.bytes(w)}}), +no: {Ho.Run.yes(r) == False{} : Bool}, +flag: {Re.flag(l, L.Who.two{}) == Go.run.flag() : F.Flag}, +places: Te.Ps(l, Nil{}),
  keeps: F(c)(Si.Run.rs(Ho.Run.next(r)))(Ne.both(Ne.told.two(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, yy, w), Nil{})), h: Hd.Told(Ho.rest(f, Ho.Run.next(r)), t, m, w, yy, 1n, x, z)) ->
  Go.Goal(gg, 1n+uu, n, f, r, t, m, +v => Si.Says(f, v, gg, 2n, k, Ne.told.two(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, yy, w), Si.Run.rs(Ho.Run.next(r)), Si.qs(Ho.Run.next(r))), a, Ho.Act.runs{y0, H.Pulse.reply{yy, Ro.Tell.bytes(w)}}, To.Top.take(L.Who.two{}, l, x)):
  match h:
    case Tuple{+t2, Tuple{+m2, Tuple{+ps, Tuple{+x2, M.P3{+pub, +read, +same}}}}}:
      +b: Ho.Act = Ho.Act.runs{y0, H.Pulse.reply{yy, Ro.Tell.bytes(w)}}
      +y: Ne.Y = Ne.Y{ya, yb, l, z, la, ra, lb, rb}
      +y2: Ne.Y = Ne.told.two(y, yy, w)
      +l1: L.Link = L.Link.taken(l, L.Who.two{})
      +l2: L.Link = Ne.heard(l1, L.Who.two{}, w, yy, z)
      +e: Re.P(l, l1, L.Who.two{}, idle.flag()) = taken.flags(l, L.Who.two{}, flag)
      +pk: Te.Ps(l1, Nil{}) = Re.p.places(l, l1, L.Who.two{}, idle.flag(), Nil{}, e, places)
      +e2: Re.P(l, l2, L.Who.two{}, idle.flag()) = Equal.trans(F.Flags, F.flags(l2), F.flags(l1), Mo.put(F.flags(l), L.Who.two{}, idle.flag()), Te.told.none(l1, L.Who.two{}, Ne.news(w, yy, z), Hd.Tell.ns(w), Hd.Tell.last(w), Ne.quest(w, yy, z), pk), e)
      +r2: Ho.Run = Ho.Run.next(r)
      d => Go.one(n, gg, uu, f, r, t, m, a, b, To.Top{To.At.takes{L.Who.two{}}, l, x}, H.Request.collect{1n}, r2, t2, m2, a, Ho.Act.idle{yy}, H.Answer.output{Pa.head(w), ps}, +v => Si.Says(f, v, gg, 2n, k, y2, Si.Run.rs(r2), Si.qs(r2)), says.next(gg, f, k, y2, r),
        Ho.said.two(f, r, t, m, a, y0, yy, w, t2, m2, ps, no, pub), Unit{}, d,
        +j => lt => (%Equal.sym(To.Act(), To.Top.taken(L.Who.two{}, H.Answer.output{Pa.head(w), ps}, l1, x), To.Top.say(l2, x2), two.act(l1, x, Pa.head(w), ps, x2, Ne.news(w, yy, z), Hd.Tell.ns(w), Hd.Tell.last(w), Ne.quest(w, yy, z), pk, read)) :
            Go.Goal(gg, uu, j, f, r2, t2, m2, +v => Si.Says(f, v, gg, 2n, k, y2, Si.Run.rs(r2), Si.qs(r2)), a, Ho.Act.idle{yy}, _);
          Si.after.sim(~Ctx, ~F, j, gg, uu, f, r2, t2, m2, x2, a, Ho.Act.idle{yy}, y2, c, 1n, k, Si.rests.one(y2, L.Side.runs(L.Link.side(Ne.link(Ne.started(y2)), L.Who.one{})), {==}), le, below(j)(lt),
            Re.turn.two(ya, yb, l, z, la, ra, lb, rb, t, m, x, a, b, l2, idle.flag(), yy, Ne.more(w, yy, z), N.Entries.lend(Hd.Tell.es(w), lb), Nil{}, t2, m2, x2, Ho.Act.idle{yy}, e2, same, Tuple{{==}, {==}}, rel), keeps)))

# the helper is lost, or comes to an end
def two.lost(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, +n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +y0: I.X, +p: H.Pulse<I.X>,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +c: Ctx, +k: Nat, +le: Si.NLe(Si.Needs(Ho.Run.next(r), 1n), k),
  below: Si.Below(~Ctx, ~F, n), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, Ho.Act.runs{y0, p}), +yes: {Ho.Run.yes(r) == True{} : Bool},
  keeps: F(c)(Si.Run.rs(Ho.Run.next(r)))(Ne.both(Ne.dead(Ne.Y{ya, yb, l, z, la, ra, lb, rb}), Nil{}))) ->
  Go.Goal(gg, 2n+uu, n, f, r, t, m, +v => Si.Says(f, v, gg, 2n, k, Ne.dead(Ne.Y{ya, yb, l, z, la, ra, lb, rb}), Si.Run.rs(Ho.Run.next(r)), Si.qs(Ho.Run.next(r))), a, Ho.Act.runs{y0, p}, To.Top.take(L.Who.two{}, l, x)):
  +b: Ho.Act = Ho.Act.runs{y0, p}
  +y2: Ne.Y = Ne.dead(Ne.Y{ya, yb, l, z, la, ra, lb, rb})
  +r2: Ho.Run = Ho.Run.next(r)
  d => Go.one(n, gg, 1n+uu, f, r, t, m, a, b, To.Top{To.At.takes{L.Who.two{}}, l, x}, H.Request.collect{1n}, r2, t, m, a, Ho.Act.ended{y0}, H.Answer.lost{}, +v => Si.Says(f, v, gg, 2n, k, y2, Si.Run.rs(r2), Si.qs(r2)), says.next(gg, f, k, y2, r),
    Ho.lost.two(f, r, t, m, a, y0, p, yes), Unit{}, d,
    +j => lt => Tu.left(~Ctx, ~F, j, gg, uu, f, r2, t, m, x, a, b, ya, yb, l, z, la, ra, lb, rb, c, t, m, y0, yb, rb, H.Answer.lost{}, k, le, Si.lower(~Ctx, ~F, j, n, lt, below), rel, Go.rel.same(ya, yb, l, z, la, ra, lb, rb, t, m, x, a, b, rel), Unit{}, keeps))

def end.ends(-t: C.Table, o: Oc.Outcome) -> Tu.Ends(Ho.Ended.a(t, o)):
  match o:
    case Oc.Outcome.halt{_, _}: Unit{}
    case Oc.Outcome.yield{_}: Unit{}
    case Oc.Outcome.out_of_memory{}: Unit{}
    case Oc.Outcome.out_of_stack{}: Unit{}
    case Oc.Outcome.refused{}: Unit{}
    case Oc.Outcome.trap{}: Unit{}
    case Oc.Outcome.not_done{}: Unit{}
    case Oc.Outcome.no_result{}: Unit{}
    case Oc.Outcome.unsupported{}: Unit{}

def two.end(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, +n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +y0: I.X, +yy: I.X, +e: Oc.Outcome,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +c: Ctx, +k: Nat, +le: Si.NLe(Si.Needs(Ho.Run.next(r), 1n), k),
  below: Si.Below(~Ctx, ~F, n), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, Ho.Act.runs{y0, H.Pulse.end{yy, e}}), +no: {Ho.Run.yes(r) == False{} : Bool}, goes: Lo.Goes(Ho.Ended.a(t, e)),
  keeps: F(c)(Si.Run.rs(Ho.Run.next(r)))(Ne.both(Ne.dead(Ne.over.two(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, yy)), Nil{}))) ->
  Go.Goal(gg, 2n+uu, n, f, r, t, m, +v => Si.Says(f, v, gg, 2n, k, Ne.dead(Ne.over.two(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, yy)), Si.Run.rs(Ho.Run.next(r)), Si.qs(Ho.Run.next(r))), a, Ho.Act.runs{y0, H.Pulse.end{yy, e}}, To.Top.take(L.Who.two{}, l, x)):
  +b: Ho.Act = Ho.Act.runs{y0, H.Pulse.end{yy, e}}
  +l2: L.Link = L.Link.died(l, L.Who.two{})
  +y2: Ne.Y = Ne.Y{ya, yy, l2, z, la, ra, lb, Nil{}}
  +r2: Ho.Run = Ho.Run.next(r)
  +t2: C.Table = Ho.Ended.t(t, e)
  +m2: M.Mem() = Ho.Ended.m(t, m, e)
  +ans: H.Answer = Ho.Ended.a(t, e)
  +same: He.Same(x, z, t2, m2) = Tu.grown(e, x, z, t, m, Go.rel.same(ya, yb, l, z, la, ra, lb, rb, t, m, x, a, b, rel))
  +w: {L.Link.died(L.Link.taken(l, L.Who.two{}), L.Who.two{}) == l2 : L.Link} = Ne.died.taken(l)
  %Equal.sym(L.Link, L.Link.died(L.Link.taken(l, L.Who.two{}), L.Who.two{}), l2, w) : Go.Goal(gg, 2n+uu, n, f, r, t, m, +v => Si.Says(f, v, gg, 2n, k, Ne.Y{ya, yy, _, z, la, ra, lb, Nil{}}, Si.Run.rs(r2), Si.qs(r2)), a, b, To.Top.take(L.Who.two{}, l, x))
  d => Go.one(n, gg, 1n+uu, f, r, t, m, a, b, To.Top{To.At.takes{L.Who.two{}}, l, x}, H.Request.collect{1n}, r2, t2, m2, a, Ho.Act.ended{y0}, ans, +v => Si.Says(f, v, gg, 2n, k, y2, Si.Run.rs(r2), Si.qs(r2)), says.next(gg, f, k, y2, r),
    Ho.ended.two(f, r, t, m, a, y0, yy, e, no), goes, d,
    +j => lt => Tu.left(~Ctx, ~F, j, gg, uu, f, r2, t, m, x, a, b, ya, yb, l, z, la, ra, lb, rb, c, t2, m2, y0, yy, Nil{}, ans, k, le, Si.lower(~Ctx, ~F, j, n, lt, below), rel, same, end.ends(t, e),
      (%w : F(c)(Si.Run.rs(r2))(Ne.both(Ne.Y{ya, yy, _, z, la, ra, lb, Nil{}}, Nil{})); keeps)))

# too little fuel: the loop ends, and the pair
def ended.short(+t: C.Table, +e: Oc.Outcome, h: {e == Oc.Outcome.not_done{} : Oc.Outcome}) -> {Ho.Ended.a(t, e) == H.Answer.not_done{} : H.Answer}:
  %Equal.sym(Oc.Outcome, e, Oc.Outcome.not_done{}, h) : {Ho.Ended.a(t, _) == H.Answer.not_done{} : H.Answer}
  {==}

def taking.zero(+gg: Nat, +f: Ho.Fix, +k: Nat, +y: Ne.Y, +ts: List<&2, N.Take>, r: Ho.Run) -> Go.Zero(gg, v => Si.Taking(f, v, gg, k, y, Si.Run.rs(Ho.Run.next(r)), Si.qs(Ho.Run.next(r)), ts), r):
  match r:
    case Ho.Run{Nil{}, +rs, +seen}: Si.zero.if(Nat.is_le(gg, Go.Most()), v => Si.Taking(f, v, gg, k, y, rs, List.reverse(&2, T.Bytes(), seen), ts), Lo.Fin{Oc.Outcome.not_done{}, List.reverse(&2, T.Bytes(), seen)}, e => Si.Alt.cut{Tuple{{==}, Si.room.two(gg, e)}})
    case Ho.Run{Con{_, _}, +rs, +seen}: Si.zero.if(Nat.is_le(gg, Go.Most()), v => Si.Taking(f, v, gg, k, y, rs, List.reverse(&2, T.Bytes(), seen), ts), Lo.Fin{Oc.Outcome.not_done{}, List.reverse(&2, T.Bytes(), seen)}, e => Si.Alt.cut{Tuple{{==}, Si.room.two(gg, e)}})

def two.short(+n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +y0: I.X, +yy: I.X, +e: Oc.Outcome,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +k: Nat, +no: {Ho.Run.yes(r) == False{} : Bool}, +ep: {Re.ran(L.Who.two{}, yb, rb) == Some{H.Pulse.end{yy, e}} : Re.MX()},
  +runs: {L.Side.runs(L.Link.side(l, L.Who.two{})) == True{} : Bool}, +tired: {e == Oc.Outcome.not_done{} : Oc.Outcome}) ->
  Go.Goal(gg, uu, n, f, r, t, m, +v => Si.Taking(f, v, gg, k, Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Si.Run.rs(Ho.Run.next(r)), Si.qs(Ho.Run.next(r)), [Ne.taker(L.Who.two{}, False{})]), a, Ho.Act.runs{y0, H.Pulse.end{yy, e}}, To.Top.take(L.Who.two{}, l, x)):
  +y: Ne.Y = Ne.Y{ya, yb, l, z, la, ra, lb, rb}
  +y2: Ne.Y = Ne.over.two(y, yy)
  +r2: Ho.Run = Ho.Run.next(r)
  +ts: List<&2, N.Take> = [Ne.taker(L.Who.two{}, False{})]
  +short: {N.Outcome.is_short(e) == True{} : Bool} = (%Equal.sym(Oc.Outcome, e, Oc.Outcome.not_done{}, tired) : {N.Outcome.is_short(_) == True{} : Bool}; {==})
  +v0: Lo.Fin = Lo.Fin{Oc.Outcome.not_done{}, Si.qs(r2)}
  d => Go.stops(n, gg, uu, f, r, t, m, a, Ho.Act.runs{y0, H.Pulse.end{yy, e}}, To.Top{To.At.takes{L.Who.two{}}, l, x}, H.Request.collect{1n}, r2, Ho.Ended.t(t, e), Ho.Ended.m(t, m, e), a, Ho.Act.ended{y0},
    +v => Si.Taking(f, v, gg, k, y, Si.Run.rs(r2), Si.qs(r2), ts), taking.zero(gg, f, k, y, ts, r),
    (%ended.short(t, e, tired) : {Ho.does(Ho.host(f, r, t, m, a, Ho.Act.runs{y0, H.Pulse.end{yy, e}}), H.Request.collect{1n}) == H.Response{Ho.host(f, r2, Ho.Ended.t(t, e), Ho.Ended.m(t, m, e), a, Ho.Act.ended{y0}), _} : Ho.Res()}; Ho.ended.two(f, r, t, m, a, y0, yy, e, no)), d,
    Tu.taking.end(f, v0, gg, k, L.Who.two{}, False{}, y, Si.Run.rs(r2), Si.qs(r2), y2, e, next => Ne.end.short(y, Nil{}, next, yy, e, short, runs, ep), next => Ne.end.short(y, Nil{}, next, yy, e, short, runs, ep), next => Ne.end.short(y, Nil{}, next, yy, e, short, runs, ep),
      (%Equal.sym(Oc.Outcome, e, Oc.Outcome.not_done{}, tired) : {v0 == Si.ended(f, _, Si.qs(r2)) : Lo.Fin}; Tu.short.ended(f, Si.qs(r2)))))

def two.over(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, +n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +y0: I.X, +yy: I.X, +e: Oc.Outcome, alt: Si.Alt<Lo.Goes(Ho.Ended.a(t, e)), {e == Oc.Outcome.not_done{} : Oc.Outcome}>,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +c: Ctx, +k: Nat, +le: Si.NLe(Si.Needs(Ho.Run.next(r), 1n), k),
  below: Si.Below(~Ctx, ~F, n), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, Ho.Act.runs{y0, H.Pulse.end{yy, e}}), +ey: {Ho.Run.yes(r) == False{} : Bool}, +ep: {Re.ran(L.Who.two{}, yb, rb) == Some{H.Pulse.end{yy, e}} : Re.MX()},
  +runs: {L.Side.runs(L.Link.side(l, L.Who.two{})) == True{} : Bool},
  keeps: Fa.Took.keeps(F(c)(Si.Run.rs(Ho.Run.next(r))), Fa.take(Ne.both(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{}), L.Who.two{}, False{}))) ->
  Go.Goal(gg, 2n+uu, n, f, r, t, m, +v => Tu.Takens(f, v, gg, k, Ho.Run.next(r), Ne.Y{ya, yb, l, z, la, ra, lb, rb}), a, Ho.Act.runs{y0, H.Pulse.end{yy, e}}, To.Top.take(L.Who.two{}, l, x)):
  match alt:
    case Si.Alt.live{+tired}: d => Tuple{[Ne.taker(L.Who.two{}, False{})], two.short(n, gg, 2n+uu, f, r, t, m, x, a, y0, yy, e, ya, yb, l, z, la, ra, lb, rb, k, ey, ep, runs, tired)(d)}
    case Si.Alt.cut{+goes}:
      +y: Ne.Y = Ne.Y{ya, yb, l, z, la, ra, lb, rb}
      +y2: Ne.Y = Ne.dead(Ne.over.two(y, yy))
      +v: Lo.Fin = Go.run(n, f, r, t, m, a, Ho.Act.runs{y0, H.Pulse.end{yy, e}}, To.Top.take(L.Who.two{}, l, x))
      +qs: Si.Bytes() = Si.qs(Ho.Run.next(r))
      +rs: Si.Bytes() = Si.Run.rs(Ho.Run.next(r))
      +long: {N.Outcome.is_short(e) == False{} : Bool} = Tu.goes.long(t, e, goes)
      d => Tuple{[Ne.taker(L.Who.two{}, False{})], Tu.taking.step(f, v, gg, k, L.Who.two{}, False{}, y, y2, rs, qs, Nil{}, +ts => +cs => next => Ne.end.two(y, cs, q => Ne.takes(ts, q, next), yy, e, long, runs, ep), +ts => +cs => next => Ne.end.two(y, cs, q => Ne.takes(ts, q, next), yy, e, long, runs, ep), +ts => +cs => next => Ne.end.two(y, cs, q => Ne.takes(ts, q, next), yy, e, long, runs, ep),
        Si.taking.none(f, v, gg, k, y2, rs, qs, two.end(~Ctx, ~F, n, gg, uu, f, r, t, m, x, a, y0, yy, e, ya, yb, l, z, la, ra, lb, rb, c, k, le, below, rel, ey, goes, Tu.kept(F(c)(rs), L.Who.two{}, False{}, y, y2, Ne.end.two(y, Nil{}, Tu.stop(), yy, e, long, runs, ep), keeps))(d)))}

# the message of the helper
def two.reply(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, +n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +y0: I.X,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +c: Ctx, +yy: I.X, +bs: T.Bytes(), +w: Ro.Tell, +k: Nat, +le: Si.NLe(Si.Needs(Ho.Run.next(r), 1n), k),
  below: Si.Below(~Ctx, ~F, n), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, Ho.Act.runs{y0, H.Pulse.reply{yy, bs}}), +ey: {Ho.Run.yes(r) == False{} : Bool}, +ep: {Re.ran(L.Who.two{}, yb, rb) == Some{H.Pulse.reply{yy, bs}} : Re.MX()},
  +runs: {L.Side.runs(L.Link.side(l, L.Who.two{})) == True{} : Bool}, +places: Te.Ps(l, Nil{}), +flag: {Re.flag(l, L.Who.two{}) == Go.run.flag() : F.Flag}, fair: {bs == Ro.Tell.bytes(w) : T.Bytes()} & (Fa.Tell.is_there(yy, w) & Fa.Tell.is_own(L.Who.two{}, w)),
  keeps: Fa.Took.keeps(F(c)(Si.Run.rs(Ho.Run.next(r))), Fa.take(Ne.both(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{}), L.Who.two{}, False{}))) ->
  Go.Goal(gg, 1n+uu, n, f, r, t, m, +v => Tu.Takens(f, v, gg, k, Ho.Run.next(r), Ne.Y{ya, yb, l, z, la, ra, lb, rb}), a, Ho.Act.runs{y0, H.Pulse.reply{yy, bs}}, To.Top.take(L.Who.two{}, l, x)):
  (+eb, more) = fair
  (there, _) = more
  +y: Ne.Y = Ne.Y{ya, yb, l, z, la, ra, lb, rb}
  +y2: Ne.Y = Ne.told.two(y, yy, w)
  +p: H.Pulse<I.X> = H.Pulse.reply{yy, Ro.Tell.bytes(w)}
  +qs: Si.Bytes() = Si.qs(Ho.Run.next(r))
  +rs: Si.Bytes() = Si.Run.rs(Ho.Run.next(r))
  +ep2: {Re.ran(L.Who.two{}, yb, rb) == Some{p} : Re.MX()} = (%eb : {Re.ran(L.Who.two{}, yb, rb) == Some{H.Pulse.reply{yy, _}} : Re.MX()}; ep)
  +rel2: Re.Rel(y, t, m, x, a, Ho.Act.runs{y0, p}) = (%eb : Re.Rel(y, t, m, x, a, Ho.Act.runs{y0, H.Pulse.reply{yy, _}}); rel)
  %Equal.sym(T.Bytes(), bs, Ro.Tell.bytes(w), eb) : Go.Goal(gg, 1n+uu, n, f, r, t, m, +v => Tu.Takens(f, v, gg, k, Ho.Run.next(r), y), a, Ho.Act.runs{y0, H.Pulse.reply{yy, _}}, To.Top.take(L.Who.two{}, l, x))
  +v: Lo.Fin = Go.run(n, f, r, t, m, a, Ho.Act.runs{y0, p}, To.Top.take(L.Who.two{}, l, x))
  d => Tuple{[Ne.taker(L.Who.two{}, False{})], Tu.taking.step(f, v, gg, k, L.Who.two{}, False{}, y, y2, rs, qs, Nil{}, +ts => +cs => next => Ne.run.two(y, cs, q => Ne.takes(ts, q, next), yy, w, runs, ep2), +ts => +cs => next => Ne.run.two(y, cs, q => Ne.takes(ts, q, next), yy, w, runs, ep2), +ts => +cs => next => Ne.run.two(y, cs, q => Ne.takes(ts, q, next), yy, w, runs, ep2),
    Si.taking.none(f, v, gg, k, y2, rs, qs, two.said(~Ctx, ~F, n, gg, uu, f, r, t, m, x, a, y0, ya, yb, l, z, la, ra, lb, rb, c, yy, w, k, le, below, rel2, ey, flag, places,
      Tu.kept(F(c)(rs), L.Who.two{}, False{}, y, y2, Ne.run.two(y, Nil{}, Tu.stop(), yy, w, runs, ep2), keeps),
      Hd.told(Ho.rest(f, Ho.Run.next(r)), t, m, w, yy, 1n, x, z, Ho.copies(f, Ho.Run.next(r), L.Who.two{}), there, Go.rel.same(ya, yb, l, z, la, ra, lb, rb, t, m, x, a, Ho.Act.runs{y0, p}, rel2)))(d)))}

# LEMMA: whatever the helper gives, and whether it is lost
def two.at(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, yes: Bool, p: H.Pulse<I.X>, +n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +y0: I.X,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +c: Ctx, +k: Nat, +le: Si.NLe(Si.Needs(Ho.Run.next(r), 1n), k),
  below: Si.Below(~Ctx, ~F, n), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, Ho.Act.runs{y0, p}), +ey: {Ho.Run.yes(r) == yes : Bool}, +ep: {Re.ran(L.Who.two{}, yb, rb) == Some{p} : Re.MX()},
  +runs: {L.Side.runs(L.Link.side(l, L.Who.two{})) == True{} : Bool}, +places: Te.Ps(l, Nil{}), +flag: {Re.flag(l, L.Who.two{}) == Go.run.flag() : F.Flag}, fair: Fa.Pulse.is_fair(L.Who.two{}, Some{p}),
  keeps: Fa.Took.keeps(F(c)(Si.Run.rs(Ho.Run.next(r))), Fa.take(Ne.both(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{}), L.Who.two{}, yes))) ->
  Go.Goal(gg, 2n+uu, n, f, r, t, m, +v => Tu.Takens(f, v, gg, k, Ho.Run.next(r), Ne.Y{ya, yb, l, z, la, ra, lb, rb}), a, Ho.Act.runs{y0, p}, To.Top.take(L.Who.two{}, l, x)):
  match yes p:
    case True{} +p:
      +y: Ne.Y = Ne.Y{ya, yb, l, z, la, ra, lb, rb}
      +y2: Ne.Y = Ne.dead(y)
      +v: Lo.Fin = Go.run(n, f, r, t, m, a, Ho.Act.runs{y0, p}, To.Top.take(L.Who.two{}, l, x))
      +qs: Si.Bytes() = Si.qs(Ho.Run.next(r))
      +rs: Si.Bytes() = Si.Run.rs(Ho.Run.next(r))
      d => Tuple{[Ne.taker(L.Who.two{}, True{})], Tu.taking.step(f, v, gg, k, L.Who.two{}, True{}, y, y2, rs, qs, Nil{}, +ts => +cs => next => Ne.lost.two(y, cs, q => Ne.takes(ts, q, next)), +ts => +cs => next => Ne.lost.two(y, cs, q => Ne.takes(ts, q, next)), +ts => +cs => next => Ne.lost.two(y, cs, q => Ne.takes(ts, q, next)),
        Si.taking.none(f, v, gg, k, y2, rs, qs, two.lost(~Ctx, ~F, n, gg, uu, f, r, t, m, x, a, y0, p, ya, yb, l, z, la, ra, lb, rb, c, k, le, below, rel, ey, Tu.kept(F(c)(rs), L.Who.two{}, True{}, y, y2, Ne.lost.two(y, Nil{}, Tu.stop()), keeps))(d)))}
    case False{} H.Pulse.end{+yy, +e}: two.over(~Ctx, ~F, n, gg, uu, f, r, t, m, x, a, y0, yy, e, Tu.end.alt(t, e, fair), ya, yb, l, z, la, ra, lb, rb, c, k, le, below, rel, ey, ep, runs, keeps)
    case False{} H.Pulse.reply{+yy, +bs}:
      (+w, more) = fair
      d => two.reply(~Ctx, ~F, n, gg, uu, f, r, t, m, x, a, y0, ya, yb, l, z, la, ra, lb, rb, c, yy, bs, w, k, le, below, rel, ey, ep, runs, places, flag, more, keeps)(Go.w.less(gg, 1n+uu, n, d))

def use.two.at(yes: Bool, p: H.Pulse<I.X>, +n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +y0: I.X, +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +k: Nat, +le: Si.NLe(Si.Needs(Ho.Run.next(r), 1n), k), below: Si.Below(~Unit, ~Si.use.F, n), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, Ho.Act.runs{y0, p}), +ey: {Ho.Run.yes(r) == yes : Bool}, +ep: {Re.ran(L.Who.two{}, yb, rb) == Some{p} : Re.MX()}, +runs: {L.Side.runs(L.Link.side(l, L.Who.two{})) == True{} : Bool}, +places: Te.Ps(l, Nil{}), +flag: {Re.flag(l, L.Who.two{}) == Go.run.flag() : F.Flag}, fair: Fa.Pulse.is_fair(L.Who.two{}, Some{p}), keeps: Fa.Took.keeps(Si.use.F(Unit{})(Si.Run.rs(Ho.Run.next(r))), Fa.take(Ne.both(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{}), L.Who.two{}, yes))) ->
  Go.Goal(gg, 2n+uu, n, f, r, t, m, +v => Tu.Takens(f, v, gg, k, Ho.Run.next(r), Ne.Y{ya, yb, l, z, la, ra, lb, rb}), a, Ho.Act.runs{y0, p}, To.Top.take(L.Who.two{}, l, x)):
  two.at(~Unit, ~Si.use.F, yes, p, n, gg, uu, f, r, t, m, x, a, y0, ya, yb, l, z, la, ra, lb, rb, Unit{}, k, le, below, rel, ey, ep, runs, places, flag, fair, keeps)
