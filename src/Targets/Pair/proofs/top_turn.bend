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

# The pair takes in
# -----------------

# a take of w gives the pair y2, whatever comes later
def Step(+w: L.Who, +is_lost: Bool, +y: Ne.Y, +y2: Ne.Y) -> Type:
  @+ts: List<&2, N.Take> -> @+cs: Si.Cs() -> @-next: Ne.Next() -> {Ne.take(w, is_lost, y, cs, q => Ne.takes(ts, q, next)) == Ne.takes(ts, Ne.both(y2, cs), next) : Ne.MP()}

def taking.step(+f: Ho.Fix, +v: Lo.Fin, +gg: Nat, +m: Nat, +w: L.Who, +is_lost: Bool, +y: Ne.Y, +y2: Ne.Y, +rs: Si.Bytes(), +qs: Si.Bytes(), +ts: List<&2, N.Take>, e: Step(w, is_lost, y, y2), e2: Step(w, is_lost, y, y2),
  e3: Step(w, is_lost, y, y2), h: Si.Taking(f, v, gg, m, y2, rs, qs, ts)) -> Si.Taking(f, v, gg, m, y, rs, qs, Con{Ne.taker(w, is_lost), ts}):
  Si.ends.as(f, v, gg, 2n, m, qs, cs => n => Si.after(n, Ne.takes(ts, Ne.both(y2, cs), Ne.says()), rs, qs), cs => n => Si.after(n, Ne.takes(Con{Ne.taker(w, is_lost), ts}, Ne.both(y, cs), Ne.says()), rs, qs), Si.FlatT(y2, ts), Si.FlatT(y, Con{Ne.taker(w, is_lost), ts}), h,
    +cs => +n => Equal.cong(Ne.MP(), Ex.Run, z => Si.after(n, z, rs, qs), Ne.take(w, is_lost, y, cs, q => Ne.takes(ts, q, Ne.says())), Ne.takes(ts, Ne.both(y2, cs), Ne.says()), e(ts)(cs)(Ne.says())),
    flat => K.trans3(Ne.MP(), Ne.take(w, is_lost, y, Nil{}, q => Ne.takes(ts, q, Si.last())), Ne.takes(ts, Ne.both(y2, Nil{}), Si.last()), Ne.takes(ts, Ne.both(y2, Nil{}), Ne.says()), Ne.take(w, is_lost, y, Nil{}, q => Ne.takes(ts, q, Ne.says())),
      e2(ts)(Nil{})(Si.last()), flat, Equal.sym(Ne.MP(), Ne.take(w, is_lost, y, Nil{}, q => Ne.takes(ts, q, Ne.says())), Ne.takes(ts, Ne.both(y2, Nil{}), Ne.says()), e3(ts)(Nil{})(Ne.says()))))

# a take of w that ends the pair y2 with o
def Stops(+w: L.Who, +is_lost: Bool, +y: Ne.Y, +y2: Ne.Y, +o: Oc.Outcome) -> Type:
  @-next: Ne.Next() -> {Ne.take(w, is_lost, y, Nil{}, next) == Some{H.Pulse.end{Ne.both(y2, Nil{}), o}} : Ne.MP()}

def taking.end(+f: Ho.Fix, +v: Lo.Fin, +gg: Nat, +m: Nat, +w: L.Who, +is_lost: Bool, +y: Ne.Y, +rs: Si.Bytes(), +qs: Si.Bytes(), +y2: Ne.Y, +o: Oc.Outcome, e: Stops(w, is_lost, y, y2, o), e2: Stops(w, is_lost, y, y2, o), e3: Stops(w, is_lost, y, y2, o),
  h: {v == Si.ended(f, o, qs) : Lo.Fin}) -> Si.Taking(f, v, gg, m, y, rs, qs, [Ne.taker(w, is_lost)]):
  +p: Ne.MP() = Some{H.Pulse.end{Ne.both(y2, Nil{}), o}}
  Si.Alt.live{Tuple{Nil{}, Tuple{0n, M.P3{K.le.of_zero(m),
    (%Equal.sym(Ne.MP(), Ne.take(w, is_lost, y, Nil{}, q => Ne.takes(Nil{}, q, Ne.says())), p, e(q => Ne.takes(Nil{}, q, Ne.says()))) : Si.Is(Si.after(0n, _, rs, qs), f, v, gg, 2n, 0n); h),
    Equal.trans(Ne.MP(), Ne.take(w, is_lost, y, Nil{}, q => Ne.takes(Nil{}, q, Si.last())), p, Ne.take(w, is_lost, y, Nil{}, q => Ne.takes(Nil{}, q, Ne.says())), e2(q => Ne.takes(Nil{}, q, Si.last())),
      Equal.sym(Ne.MP(), Ne.take(w, is_lost, y, Nil{}, q => Ne.takes(Nil{}, q, Ne.says())), p, e3(q => Ne.takes(Nil{}, q, Ne.says()))))}}}}

# the pair y takes in some roles, whatever the machines show
def Takens(+f: Ho.Fix, +v: Lo.Fin, +gg: Nat, +m: Nat, +r: Ho.Run, +y: Ne.Y) -> Data:
  M.Ex(List<&2, N.Take>, ts => Si.Taking(f, v, gg, m, y, Si.Run.rs(r), Si.qs(r), ts))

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

# a decision more changes nothing here
def takens.next(+f: Ho.Fix, +v: Lo.Fin, +gg: Nat, +m: Nat, +r: Ho.Run, +y: Ne.Y, h: Takens(f, v, gg, m, Ho.Run.next(r), y)) -> Takens(f, v, gg, m, r, y):
  match r h:
    case Ho.Run{Nil{}, _, _} h: h
    case Ho.Run{Con{_, _}, _, _} h: h

# with an entry of the machines the choice is free
def Entry(r: Ho.Run) -> Data:
  match r:
    case Ho.Run{Nil{}, _, _}: Empty
    case Ho.Run{Con{_, _}, _, _}: Unit

def yes.entry(r: Ho.Run, h: {Ho.Run.yes(r) == True{} : Bool}) -> Entry(r):
  match r:
    case Ho.Run{Nil{}, _, _}: K.ff(Empty, h)
    case Ho.Run{Con{_, _}, _, _}: Unit{}

def entry.free(r: Ho.Run, -ts: List<&2, N.Take>, h: Entry(r)) -> Si.NoTake(Si.Run.fate(r), ts):
  match r:
    case Ho.Run{Nil{}, _, _}: Empty.absurd({ts == Nil{} : List<&2, N.Take>}, h)
    case Ho.Run{Con{_, _}, _, _}: Unit{}

def takens.free(+f: Ho.Fix, +v: Lo.Fin, +gg: Nat, +m: Nat, +r: Ho.Run, +y: Ne.Y, e: Entry(r), h: Takens(f, v, gg, m, r, y)) -> Si.Takes(f, v, gg, m, r, y):
  match h:
    case Tuple{+ts, more}: Tuple{ts, Tuple{entry.free(r, ts, e), more}}

# a decision more, and nobody is taken in: no entry before is no entry after
def none.next(r: Ho.Run, -ts: List<&2, N.Take>, h: Si.NoTake(Si.Run.fate(Ho.Run.next(r)), ts)) -> Si.NoTake(Si.Run.fate(r), ts):
  match r:
    case Ho.Run{Nil{}, _, _}: h
    case Ho.Run{Con{_, _}, _, _}: Unit{}

def takes.next(+f: Ho.Fix, +v: Lo.Fin, +gg: Nat, +m: Nat, +r: Ho.Run, +y: Ne.Y, h: Si.Takes(f, v, gg, m, Ho.Run.next(r), y)) -> Si.Takes(f, v, gg, m, r, y):
  match h:
    case Tuple{+ts, Tuple{no, more}}: Tuple{ts, Tuple{none.next(r, ts, no),
      (%next.rs(r) : Si.Taking(f, v, gg, m, y, _, Si.qs(r), ts); %next.seen(r) : Si.Taking(f, v, gg, m, y, Si.Run.rs(Ho.Run.next(r)), List.reverse(&2, T.Bytes(), _), ts); more)}}

# a decision takes an entry, so there is room for one choice more
def double.le(+a: Nat, +b: Nat) -> Si.NLe(1n+Nat.double(Nat.add(a, b)), Nat.double(1n+Nat.add(a, b))):
  K.le.succ(Nat.double(Nat.add(a, b)), Nat.double(Nat.add(a, b)), K.le.refl(Nat.double(Nat.add(a, b))))

def need.next(fate: Si.Vs(), +rs: Si.Bytes()) -> Si.NLe(Si.Need(fate, rs, 1n), 1n+Nat.double(Nat.add(List.length(&2, Bool, fate), Si.rslen(rs)))):
  match fate:
    case Nil{}: {==}
    case Con{_, +more}: K.le.refl(1n+Nat.double(1n+Nat.add(List.length(&2, Bool, more), Si.rslen(rs))))

# m: what is left for the choices after this one
def Left(r: Ho.Run, +e: Nat, +m: Nat) -> Data:
  match r:
    case Ho.Run{Nil{}, _, _}: {m == 0n : Nat}
    case Ho.Run{Con{b, more}, rs, _}: {1n+m == Si.Need(Con{b, more}, rs, e) : Nat}

# A role with too little fuel
# ---------------------------

def end.alt(-t: C.Table, e: Oc.Outcome, h: Fa.Outcome.is_fair(e)) -> Si.Alt<Lo.Goes(Ho.Ended.a(t, e)), {e == Oc.Outcome.not_done{} : Oc.Outcome}>:
  match e:
    case Oc.Outcome.not_done{}: Si.Alt.live{{==}}
    case Oc.Outcome.halt{_, _}: Si.Alt.cut{Unit{}}
    case Oc.Outcome.yield{+qs}: Empty.absurd(Si.Alt<Empty, {Oc.Outcome.yield{qs} == Oc.Outcome.not_done{} : Oc.Outcome}>, h)
    case Oc.Outcome.out_of_memory{}: Si.Alt.cut{Unit{}}
    case Oc.Outcome.out_of_stack{}: Si.Alt.cut{Unit{}}
    case Oc.Outcome.refused{}: Si.Alt.cut{Unit{}}
    case Oc.Outcome.trap{}: Si.Alt.cut{Unit{}}
    case Oc.Outcome.no_result{}: Si.Alt.cut{Unit{}}
    case Oc.Outcome.unsupported{}: Empty.absurd(Si.Alt<Empty, {Oc.Outcome.unsupported{} == Oc.Outcome.not_done{} : Oc.Outcome}>, h)

def goes.long(-t: C.Table, e: Oc.Outcome, h: Lo.Goes(Ho.Ended.a(t, e))) -> {N.Outcome.is_short(e) == False{} : Bool}:
  match e:
    case Oc.Outcome.not_done{}: Empty.absurd({True{} == False{} : Bool}, h)
    case Oc.Outcome.halt{_, _}: {==}
    case Oc.Outcome.yield{_}: {==}
    case Oc.Outcome.out_of_memory{}: {==}
    case Oc.Outcome.out_of_stack{}: {==}
    case Oc.Outcome.refused{}: {==}
    case Oc.Outcome.trap{}: {==}
    case Oc.Outcome.no_result{}: {==}
    case Oc.Outcome.unsupported{}: {==}

def short.ended(f: Ho.Fix, -qs: Si.Bytes()) -> {Lo.Fin{Oc.Outcome.not_done{}, qs} == Si.ended(f, Oc.Outcome.not_done{}, qs) : Lo.Fin}:
  match f:
    case Ho.Fix{_, _, _, _}: {==}

# A role that is gone
# -------------------

def says.zero(+gg: Nat, +f: Ho.Fix, +m: Nat, +y: Ne.Y, r: Ho.Run) -> Go.Zero(gg, v => Si.Says(f, v, gg, 2n, m, y, Si.Run.rs(r), Si.qs(r)), r):
  match r:
    case Ho.Run{+fate, +rs, +seen}:
      +r: Ho.Run = Ho.Run{fate, rs, seen}
      Si.zero.if(Nat.is_le(gg, Go.Most()), v => Si.Says(f, v, gg, 2n, m, y, Si.Run.rs(r), Si.qs(r)), Lo.Fin{Oc.Outcome.not_done{}, Lo.reqs(r)}, e => Si.Alt.cut{Tuple{{==}, Si.room.two(gg, e)}})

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
def left(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, +n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +c: Ctx, +t2: C.Table, +m2: M.Mem(), +a0: I.X, +yb2: I.X, +rb2: T.Bytes(), +ans: H.Answer, +k: Nat, +le: Si.NLe(Si.Needs(r, 1n), k),
  below: Si.Below(~Ctx, ~F, n), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b), +same: He.Same(x, z, t2, m2), ends: Ends(ans),
  keeps: F(c)(Si.Run.rs(r))(Ne.both(Ne.Y{ya, yb2, L.Link.died(l, L.Who.two{}), z, la, ra, lb, rb2}, Nil{}))) ->
  Go.Goal(gg, 1n+uu, n, f, r, t2, m2, +v => Si.Says(f, v, gg, 2n, k, Ne.Y{ya, yb2, L.Link.died(l, L.Who.two{}), z, la, ra, lb, rb2}, Si.Run.rs(r), Si.qs(r)), a, Ho.Act.ended{a0}, To.Top.taken(L.Who.two{}, ans, L.Link.taken(l, L.Who.two{}), x)):
  +w: L.Link = L.Link.died(l, L.Who.two{})
  +y2: Ne.Y = Ne.Y{ya, yb2, w, z, la, ra, lb, rb2}
  %Equal.sym(To.Act(), To.Top.taken(L.Who.two{}, ans, L.Link.taken(l, L.Who.two{}), x), H.Action.send{To.Top{To.At.left{}, L.Link.died(L.Link.taken(l, L.Who.two{}), L.Who.two{}), x}, H.Request.stop{1n}}, ended.two(ans, L.Link.taken(l, L.Who.two{}), x, ends)) :
    Go.Goal(gg, 1n+uu, n, f, r, t2, m2, +v => Si.Says(f, v, gg, 2n, k, y2, Si.Run.rs(r), Si.qs(r)), a, Ho.Act.ended{a0}, _)
  %Equal.sym(L.Link, L.Link.died(L.Link.taken(l, L.Who.two{}), L.Who.two{}), w, Ne.died.taken(l)) :
    Go.Goal(gg, 1n+uu, n, f, r, t2, m2, +v => Si.Says(f, v, gg, 2n, k, y2, Si.Run.rs(r), Si.qs(r)), a, Ho.Act.ended{a0}, H.Action.send{To.Top{To.At.left{}, _, x}, H.Request.stop{1n}})
  d => Go.one(n, gg, uu, f, r, t2, m2, a, Ho.Act.ended{a0}, To.Top{To.At.left{}, w, x}, H.Request.stop{1n}, r, t2, m2, a, Ho.Act.gone{}, H.Answer.ok{}, +v => Si.Says(f, v, gg, 2n, k, y2, Si.Run.rs(r), Si.qs(r)), says.zero(gg, f, k, y2, r),
    Ho.stop.two(f, r, t2, m2, a, Ho.Act.ended{a0}, Unit{}), Unit{}, d,
    +j => lt => Si.after.sim(~Ctx, ~F, j, gg, uu, f, r, t2, m2, x, a, Ho.Act.gone{}, y2, c, 1n, k, Si.rests.one(y2, L.Side.runs(L.Link.side(Ne.link(Ne.started(y2)), L.Who.one{})), {==}), le, below(j)(lt),
      Re.turn.two(ya, yb, l, z, la, ra, lb, rb, t, m, x, a, b, w, dead.flag(), yb2, z, lb, rb2, t2, m2, x, Ho.Act.gone{}, Mo.died(l, L.Who.two{}), same, {==}, rel), keeps))

def use.left(+n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act, +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +t2: C.Table, +m2: M.Mem(), +a0: I.X, +yb2: I.X, +rb2: T.Bytes(), +ans: H.Answer, +k: Nat, +le: Si.NLe(Si.Needs(r, 1n), k), below: Si.Below(~Unit, ~Si.use.F, n), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b), +same: He.Same(x, z, t2, m2), ends: Ends(ans), keeps: Si.use.F(Unit{})(Si.Run.rs(r))(Ne.both(Ne.Y{ya, yb2, L.Link.died(l, L.Who.two{}), z, la, ra, lb, rb2}, Nil{}))) ->
  Go.Goal(gg, 1n+uu, n, f, r, t2, m2, +v => Si.Says(f, v, gg, 2n, k, Ne.Y{ya, yb2, L.Link.died(l, L.Who.two{}), z, la, ra, lb, rb2}, Si.Run.rs(r), Si.qs(r)), a, Ho.Act.ended{a0}, To.Top.taken(L.Who.two{}, ans, L.Link.taken(l, L.Who.two{}), x)):
  left(~Unit, ~Si.use.F, n, gg, uu, f, r, t, m, x, a, b, ya, yb, l, z, la, ra, lb, rb, Unit{}, t2, m2, a0, yb2, rb2, ans, k, le, below, rel, same, ends, keeps)
