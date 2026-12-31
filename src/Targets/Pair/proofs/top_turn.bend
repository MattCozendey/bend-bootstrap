# One role comes to its end: the coordinator collects it, and the pair takes it in
# ===============================================================================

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

# The pair takes in
# -----------------

# a take of w gives the pair y2, whatever comes later
def Step(+w: L.Who, +is_lost: Bool, +y: Ne.Y, +y2: Ne.Y) -> Type:
  @+ts: List<&2, N.Take> -> @+cs: Si.Cs() -> {Ne.take(w, is_lost, y, cs, q => Ne.takes(ts, q, Ne.says())) == Ne.takes(ts, Ne.both(y2, cs), Ne.says()) : Ne.MP()}

def takes.step(+f: Ho.Fix, +o: Oc.Outcome, +w: L.Who, +is_lost: Bool, +y: Ne.Y, +y2: Ne.Y, +rs: Si.Bytes(), +qs: Si.Bytes(), e: Step(w, is_lost, y, y2), h: Si.Takes(f, o, y2, rs, qs)) -> Si.Takes(f, o, y, rs, qs):
  match h:
    case Tuple{+ts, more}:
      Tuple{Con{Ne.taker(w, is_lost), ts}, Si.ends.as(f, o, cs => n => Si.after(n, Ne.takes(ts, Ne.both(y2, cs), Ne.says()), rs, qs), cs => n => Si.after(n, Ne.takes(Con{Ne.taker(w, is_lost), ts}, Ne.both(y, cs), Ne.says()), rs, qs), more, cs => cs, n => n,
        +cs => +n => Equal.cong(Ne.MP(), Si.ME(), z => Si.after(n, z, rs, qs), Ne.take(w, is_lost, y, cs, q => Ne.takes(ts, q, Ne.says())), Ne.takes(ts, Ne.both(y2, cs), Ne.says()), e(ts)(cs)))}

# a take of main that ends the pair with o2
def takes.end(+f: Ho.Fix, +o: Oc.Outcome, +is_lost: Bool, +y: Ne.Y, +rs: Si.Bytes(), +qs: Si.Bytes(), +y2: Ne.Y, +o2: Oc.Outcome,
  e: @+cs: Si.Cs() -> {Ne.take(L.Who.one{}, is_lost, y, cs, q => Ne.takes(Nil{}, q, Ne.says())) == Some{H.Pulse.end{Ne.both(y2, cs), o2}} : Ne.MP()}, h: {o == Si.outcome(f, X.End{qs, o2}) : Oc.Outcome}) -> Si.Takes(f, o, y, rs, qs):
  Tuple{[Ne.taker(L.Who.one{}, is_lost)], Tuple{Nil{}, Tuple{0n, Tuple{X.End{qs, o2}, Tuple{
    Equal.cong(Ne.MP(), Si.ME(), z => Si.after(0n, z, rs, qs), Ne.take(L.Who.one{}, is_lost, y, Nil{}, q => Ne.takes(Nil{}, q, Ne.says())), Some{H.Pulse.end{Ne.both(y2, Nil{}), o2}}, e(Nil{})), h}}}}}

# F stays
def stop() -> Ne.Next():
  p => Some{H.Pulse.reply{p, Nil{}}}

def kept(-F: X.P() -> Type, +w: L.Who, +is_lost: Bool, +y: Ne.Y, +y2: Ne.Y, e: {Ne.take(w, is_lost, y, Nil{}, stop()) == stop()(Ne.both(y2, Nil{})) : Ne.MP()}, h: Fa.Took.keeps(F, Fa.take(Ne.both(y, Nil{}), w, is_lost))) -> F(Ne.both(y2, Nil{})):
  %e : Fa.Took.keeps(F, _)
  h

# The host answers
# ----------------

def next.rs(r: Ho.Run) -> {Si.Run.rs(Ho.Run.next(r)) == Si.Run.rs(r) : Si.Bytes()}:
  match r:
    case Ho.Run{Nil{}, _, _}: {==}
    case Ho.Run{Con{_, _}, _, _}: {==}

def next.seen(r: Ho.Run) -> {Lo.Run.seen(Ho.Run.next(r)) == Lo.Run.seen(r) : Si.Bytes()}:
  match r:
    case Ho.Run{Nil{}, _, _}: {==}
    case Ho.Run{Con{_, _}, _, _}: {==}

# without a decision more
def says.next(+f: Ho.Fix, +r: Ho.Run, -o: Oc.Outcome, +y: Ne.Y, h: Si.Says(f, o, y, Si.Run.rs(Ho.Run.next(r)), Si.qs(Ho.Run.next(r)))) -> Si.Says(f, o, y, Si.Run.rs(r), Si.qs(r)):
  %next.rs(r) : Si.Says(f, o, y, _, Si.qs(r))
  %next.seen(r) : Si.Says(f, o, y, Si.Run.rs(Ho.Run.next(r)), List.reverse(&2, T.Bytes(), _))
  h

def takes.next(+f: Ho.Fix, +r: Ho.Run, -o: Oc.Outcome, +y: Ne.Y, h: Si.Takes(f, o, y, Si.Run.rs(Ho.Run.next(r)), Si.qs(Ho.Run.next(r)))) -> Si.Takes(f, o, y, Si.Run.rs(r), Si.qs(r)):
  %next.rs(r) : Si.Takes(f, o, y, _, Si.qs(r))
  %next.seen(r) : Si.Takes(f, o, y, Si.Run.rs(Ho.Run.next(r)), List.reverse(&2, T.Bytes(), _))
  h

# no end is worse than not_done
def Fair(a: H.Answer) -> Data:
  match a:
    case H.Answer.unsupported{}: Empty
    case _: Unit

def never(+k: Nat, f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +a: Ho.Act, +b: Ho.Act, +c: To.Top, +q: H.Request, r2: Ho.Run, +t2: C.Table, +m2: M.Mem(), +a2: Ho.Act, +b2: Ho.Act,
  e: {Ho.does(Ho.host(f, r, t, m, a, b), q) == H.Response{Ho.host(f, r2, t2, m2, a2, b2), H.Answer.not_done{}} : Ho.Res()}, d: Lo.Done(Go.run(1n+k, f, r, t, m, a, b, H.Action.send{c, q}))) -> Empty:
  match f r2:
    case Ho.Fix{+roles, +y, +i, +all} Ho.Run{+fate, +rs, +seen}:
      +g: Ho.Fix = Ho.Fix{roles, y, i, all}
      K.ff(Empty, (%e : Lo.Done(Bi.observe(~I.X, ~I.read, H.Response.next(~Ho.Host(), _, h => z => Lo.looped(k, h, To.Top.next(c, z))))); d))

# one request. When the answer is not_done, the run is not done
def one(n: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +a: Ho.Act, +b: Ho.Act, +c: To.Top, +q: H.Request, +r2: Ho.Run, +t2: C.Table, +m2: M.Mem(), +a2: Ho.Act, +b2: Ho.Act, y: H.Answer, -G: Oc.Outcome -> Type,
  +e: {Ho.does(Ho.host(f, r, t, m, a, b), q) == H.Response{Ho.host(f, r2, t2, m2, a2, b2), y} : Ho.Res()}, fair: Fair(y), +d: Lo.Done(Go.run(n, f, r, t, m, a, b, H.Action.send{c, q})),
  go: Lo.Goes(y) -> G(Go.run(n, f, r, t, m, a, b, H.Action.send{c, q}))) -> G(Go.run(n, f, r, t, m, a, b, H.Action.send{c, q})):
  match n y:
    case 0n _: Empty.absurd(G(Go.run(0n, f, r, t, m, a, b, H.Action.send{c, q})), Lo.none.done(Ho.host(f, r, t, m, a, b), c, q, d))
    case _ H.Answer.ok{}: go(Unit{})
    case _ H.Answer.links{_}: go(Unit{})
    case _ H.Answer.bit{_}: go(Unit{})
    case _ H.Answer.output{_, _}: go(Unit{})
    case _ H.Answer.region{_}: go(Unit{})
    case _ H.Answer.lost{}: go(Unit{})
    case _ H.Answer.halt{_}: go(Unit{})
    case _ H.Answer.yield{}: go(Unit{})
    case _ H.Answer.out_of_memory{}: go(Unit{})
    case _ H.Answer.out_of_stack{}: go(Unit{})
    case _ H.Answer.refused{}: go(Unit{})
    case _ H.Answer.no_result{}: go(Unit{})
    case _ H.Answer.trap{}: go(Unit{})
    case _ H.Answer.unsupported{}: Empty.absurd(G(Go.run(n, f, r, t, m, a, b, H.Action.send{c, q})), fair)
    case 1n+(+k) H.Answer.not_done{}: Empty.absurd(G(Go.run(1n+k, f, r, t, m, a, b, H.Action.send{c, q})), never(k, f, r, t, m, a, b, c, q, r2, t2, m2, a2, b2, e, d))

# A role that is gone
# -------------------

def grown(o: Oc.Outcome, +x: N.Heap<H.Range>, +z: N.Heap<T.Bytes()>, +t: C.Table, +m: M.Mem(), h: He.Same(x, z, t, m)) -> He.Same(x, z, Ho.Ended.t(t, o), Ho.Ended.m(t, m, o)):
  match o:
    case Oc.Outcome.halt{_, +bs}: He.grow(x, z, t, m, bs, h)
    case Oc.Outcome.yield{_}: h
    case Oc.Outcome.out_of_memory{}: h
    case Oc.Outcome.out_of_stack{}: h
    case Oc.Outcome.refused{}: h
    case Oc.Outcome.trap{}: h
    case Oc.Outcome.not_done{}: h
    case Oc.Outcome.no_result{}: h
    case Oc.Outcome.unsupported{}: h

# the coordinator stops a helper that ended, whatever its answer is
def Ends(a: H.Answer) -> Data:
  match a:
    case H.Answer.output{_, _}: Empty
    case _: Unit

def ended.two(a: H.Answer, +l: L.Link, +x: N.Heap<H.Range>, h: Ends(a)) ->
  {To.Top.taken(L.Who.two{}, a, l, x) == H.Action.send{To.Top{To.At.left{}, L.Link.died(l, L.Who.two{}), x}, H.Request.stop{1n}} : To.Act()}:
  match a:
    case H.Answer.output{+p, +q}: Empty.absurd({To.Top.taken(L.Who.two{}, H.Answer.output{p, q}, l, x) == H.Action.send{To.Top{To.At.left{}, L.Link.died(l, L.Who.two{}), x}, H.Request.stop{1n}} : To.Act()}, h)
    case H.Answer.ok{}: {==}
    case H.Answer.links{_}: {==}
    case H.Answer.bit{_}: {==}
    case H.Answer.region{_}: {==}
    case H.Answer.lost{}: {==}
    case H.Answer.halt{_}: {==}
    case H.Answer.yield{}: {==}
    case H.Answer.out_of_memory{}: {==}
    case H.Answer.out_of_stack{}: {==}
    case H.Answer.refused{}: {==}
    case H.Answer.no_result{}: {==}
    case H.Answer.trap{}: {==}
    case H.Answer.unsupported{}: {==}
    case H.Answer.not_done{}: {==}

def dead.flag() -> F.Flag:
  F.Flag{False{}, True{}}

# the run after the end of the helper
def left(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, +n: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +c: Ctx, +t2: C.Table, +m2: M.Mem(), +a0: I.X, +yb2: I.X, +rb2: T.Bytes(), +ans: H.Answer,
  below: Si.Below(~Ctx, ~F, n), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b), +same: He.Same(x, z, t2, m2), ends: Ends(ans),
  keeps: F(c)(Si.Run.rs(r))(Ne.both(Ne.Y{ya, yb2, L.Link.died(l, L.Who.two{}), z, la, ra, lb, rb2}, Nil{}))) ->
  Go.Goal(n, f, r, t2, m2, +o => Si.Says(f, o, Ne.Y{ya, yb2, L.Link.died(l, L.Who.two{}), z, la, ra, lb, rb2}, Si.Run.rs(r), Si.qs(r)), a, Ho.Act.ended{a0}, To.Top.taken(L.Who.two{}, ans, L.Link.taken(l, L.Who.two{}), x)):
  +k: L.Link = L.Link.died(l, L.Who.two{})
  +y2: Ne.Y = Ne.Y{ya, yb2, k, z, la, ra, lb, rb2}
  %Equal.sym(To.Act(), To.Top.taken(L.Who.two{}, ans, L.Link.taken(l, L.Who.two{}), x), H.Action.send{To.Top{To.At.left{}, L.Link.died(L.Link.taken(l, L.Who.two{}), L.Who.two{}), x}, H.Request.stop{1n}}, ended.two(ans, L.Link.taken(l, L.Who.two{}), x, ends)) :
    Go.Goal(n, f, r, t2, m2, +o => Si.Says(f, o, y2, Si.Run.rs(r), Si.qs(r)), a, Ho.Act.ended{a0}, _)
  %Equal.sym(L.Link, L.Link.died(L.Link.taken(l, L.Who.two{}), L.Who.two{}), k, Ne.died.taken(l)) :
    Go.Goal(n, f, r, t2, m2, +o => Si.Says(f, o, y2, Si.Run.rs(r), Si.qs(r)), a, Ho.Act.ended{a0}, H.Action.send{To.Top{To.At.left{}, _, x}, H.Request.stop{1n}})
  +d => Go.one(n, f, r, t2, m2, a, Ho.Act.ended{a0}, To.Top{To.At.left{}, k, x}, H.Request.stop{1n}, r, t2, m2, a, Ho.Act.gone{}, H.Answer.ok{}, +o => Si.Says(f, o, y2, Si.Run.rs(r), Si.qs(r)),
    Ho.stop.two(f, r, t2, m2, a, Ho.Act.ended{a0}, Unit{}), Unit{}, d,
    +j => lt => below(j)(lt)(f)(r)(t2)(m2)(x)(a)(Ho.Act.gone{})(y2)(c)(Re.turn.two(ya, yb, l, z, la, ra, lb, rb, t, m, x, a, b, k, dead.flag(), yb2, z, lb, rb2, t2, m2, x, Ho.Act.gone{}, Mo.died(l, L.Who.two{}), same, {==}, rel))(keeps))

def use.left(+n: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +t2: C.Table, +m2: M.Mem(), +a0: I.X, +yb2: I.X, +rb2: T.Bytes(), +ans: H.Answer,
  below: Si.Below(~Unit, ~Si.use.F, n), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b), +same: He.Same(x, z, t2, m2), ends: Ends(ans), keeps: Empty) ->
  Go.Goal(n, f, r, t2, m2, +o => Si.Says(f, o, Ne.Y{ya, yb2, L.Link.died(l, L.Who.two{}), z, la, ra, lb, rb2}, Si.Run.rs(r), Si.qs(r)), a, Ho.Act.ended{a0}, To.Top.taken(L.Who.two{}, ans, L.Link.taken(l, L.Who.two{}), x)):
  left(~Unit, ~Si.use.F, n, f, r, t, m, x, a, b, ya, yb, l, z, la, ra, lb, rb, Unit{}, t2, m2, a0, yb2, rb2, ans, below, rel, same, ends, keeps)
