# The coordinator does what the pair of nest.bend does
# ====================================================
#
# F is what the facts of the link keep (top_facts.bend). The proof goes down on the fuel of the loop.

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

def Bytes() -> Data:
  List<&2, T.Bytes()>

def Cs() -> Data:
  List<&2, N.Choice>

def ME() -> Data:
  Maybe<&2, X.End>

# How the pair ends
# -----------------

def outcome(f: Ho.Fix, e: X.End) -> Oc.Outcome:
  match f:
    case Ho.Fix{_, x, i, all}: X.End.outcome(e, x, i, all)

# with some choices and enough steps the session s ends as o says
def Ends(+f: Ho.Fix, +o: Oc.Outcome, -s: Cs() -> Nat -> ME()) -> Data:
  M.Ex(Cs(), cs => M.Ex(Nat, n => M.Ex(X.End, e => K.P2({s(cs)(n) == Some{e} : ME()}, {o == outcome(f, e) : Oc.Outcome}))))

# the session after the step m of the pair
def after(n: Nat, m: Ne.MP(), rs: Bytes(), qs: Bytes()) -> ME():
  X.pulse(m, rs, qs, p => row => rest => all => X.session(n, p, row, rest, all))

# the pair y speaks next
def Says(+f: Ho.Fix, +o: Oc.Outcome, +y: Ne.Y, +rs: Bytes(), +qs: Bytes()) -> Data:
  Ends(f, o, cs => n => after(n, Ne.said(y, cs), rs, qs))

# the pair y takes in some roles, and speaks
def Takes(+f: Ho.Fix, +o: Oc.Outcome, +y: Ne.Y, +rs: Bytes(), +qs: Bytes()) -> Data:
  M.Ex(List<&2, N.Take>, ts => Ends(f, o, cs => n => after(n, Ne.takes(ts, Ne.both(y, cs), Ne.says()), rs, qs)))

# the pair y hears the row
def Hears(+f: Ho.Fix, +o: Oc.Outcome, +y: Ne.Y, +row: Ne.Row(), +rs: Bytes(), +qs: Bytes()) -> Data:
  Ends(f, o, cs => n => X.session(n, Ne.both(y, cs), row, rs, qs))

def ends.as(+f: Ho.Fix, +o: Oc.Outcome, -s: Cs() -> Nat -> ME(), -u: Cs() -> Nat -> ME(), h: Ends(f, o, s), step: Cs() -> Cs(), more: Nat -> Nat, e: @+cs: Cs() -> @+n: Nat -> {u(step(cs))(more(n)) == s(cs)(n) : ME()}) -> Ends(f, o, u):
  match h:
    case Tuple{+cs, Tuple{+n, Tuple{+x, Tuple{a, b}}}}: Tuple{step(cs), Tuple{more(n), Tuple{x, Tuple{Equal.trans(ME(), u(step(cs))(more(n)), s(cs)(n), Some{x}, e(cs)(n), a), b}}}}

# the choice of a step without a take
def takes.none(+f: Ho.Fix, +o: Oc.Outcome, +y: Ne.Y, +rs: Bytes(), +qs: Bytes(), h: Says(f, o, y, rs, qs)) -> Takes(f, o, y, rs, qs):
  Tuple{Nil{}, ends.as(f, o, cs => n => after(n, Ne.said(y, cs), rs, qs), cs => n => after(n, Ne.takes(Nil{}, Ne.both(y, cs), Ne.says()), rs, qs), h, cs => cs, n => n,
    +cs => +n => Equal.cong(Ne.MP(), ME(), z => after(n, z, rs, qs), N.Both.say(~I.X, ~I.X, Ne.both(y, cs), Nil{}, False{}), Ne.said(y, cs), Ne.say.is(y, cs)))}

# A request to the user
# ---------------------

def body.if(b: Bool, +cs: T.Bytes(), +bs: T.Bytes(), h: {Bool.pick(Maybe<&2, T.Bytes()>, b, Some{cs}, None{}) == Some{bs} : Maybe<&2, T.Bytes()>}) -> {Some{cs} == Some{bs} : Maybe<&2, T.Bytes()>}:
  match b:
    case True{}: h
    case False{}: K.none.some(T.Bytes(), {Some{cs} == Some{bs} : Maybe<&2, T.Bytes()>}, bs, h)

def body.read(b: Maybe<&2, T.Bytes()>, +n: Nat, +bs: T.Bytes(), h: {N.Body.read(b, n) == Some{bs} : Maybe<&2, T.Bytes()>}) -> {b == Some{bs} : Maybe<&2, T.Bytes()>}:
  match b:
    case None{}: h
    case Some{+cs}: body.if(Nat.is_eq(Ro.size(cs), n), cs, bs, h)

def Rng(+x: N.Heap<H.Range>, +n: U32, +t: C.Table, +m: M.Mem(), +bs: T.Bytes()) -> Data:
  M.Ex(H.Range, r => K.P2({N.Heap.get(~H.Range, x, n) == Some{r} : Maybe<&2, H.Range>}, M.Has(C.Table.live(t), m, r, bs)))

def range.of(a: Maybe<&2, H.Range>, b: Maybe<&2, T.Bytes()>, +t: C.Table, +m: M.Mem(), +bs: T.Bytes(), h: He.Cell(C.Table.live(t), m, a, b), e: {b == Some{bs} : Maybe<&2, T.Bytes()>}) ->
  M.Ex(H.Range, r => K.P2({a == Some{r} : Maybe<&2, H.Range>}, M.Has(C.Table.live(t), m, r, bs))):
  match a b:
    case Some{+r} Some{+cs}: Tuple{r, Tuple{{==}, (%K.some.inj(T.Bytes(), cs, bs, e) : M.Has(C.Table.live(t), m, r, _); h)}}
    case None{} Some{+cs}: Empty.absurd(M.Ex(H.Range, r => K.P2({None{} == Some{r} : Maybe<&2, H.Range>}, M.Has(C.Table.live(t), m, r, bs))), h)
    case None{} None{}: K.none.some(T.Bytes(), M.Ex(H.Range, r => K.P2({None{} == Some{r} : Maybe<&2, H.Range>}, M.Has(C.Table.live(t), m, r, bs))), bs, e)
    case Some{+r} None{}: K.none.some(T.Bytes(), M.Ex(H.Range, q => K.P2({Some{r} == Some{q} : Maybe<&2, H.Range>}, M.Has(C.Table.live(t), m, q, bs))), bs, e)

# the body that the pair can read has a range
def ranged(x: N.Heap<H.Range>, z: N.Heap<T.Bytes()>, +n: U32, +t: C.Table, +m: M.Mem(), +bs: T.Bytes(), h: He.Same(x, z, t, m), e: {N.Heap.get(~T.Bytes(), z, n) == Some{bs} : Maybe<&2, T.Bytes()>}) -> Rng(x, n, t, m, bs):
  match x z h:
    case N.Heap{_, +xs} N.Heap{_, +zs} He.Rel{_, cells, _, _, _}: range.of(He.rat(xs, n), He.bat(zs, n), t, m, bs, He.cell.at(C.Table.live(t), m, xs, zs, cells, n), e)

# the word of the user reaches the link
def user(+l: L.Link, +s: Ro.Say<L.Body>) -> F.E(l, L.Link.user(l, s)):
  F.set(l, L.Who.one{}, L.Side.with_user(L.Link.side(l, L.Who.one{}), Some{s}), F.s.user(L.Link.side(l, L.Who.one{}), Some{s}))

def next.none(l: L.Link, h: Te.Ps(l, Nil{})) -> F.E(l, L.Link.next(l, Nil{})):
  match l:
    case L.Link{+main, _, _, _, _, _, +one, +two, +out, +ps, _, _, _, _}: Equal.cong(List<&2, L.Who>, F.Flags, z => F.Flags{F.flag(one), F.flag(two), F.flag(out), z, main}, Nil{}, ps, Equal.sym(List<&2, L.Who>, ps, Nil{}, h))

def worded(+l: L.Link, +b: L.Body, h: Te.Ps(l, Nil{})) -> F.E(l, L.Link.says([Ro.Say.response{b}], L.Link.next(l, Nil{}))):
  F.tr(l, L.Link.next(l, Nil{}), L.Link.says([Ro.Say.response{b}], L.Link.next(l, Nil{})), next.none(l, h), user(L.Link.next(l, Nil{}), Ro.Say.response{b}))

def kept.body(k: N.Kept<H.Range>, -n: Nat, -l: L.Link, -say: L.Body -> Ro.Say<L.Body>) -> {To.Top.body(k, n, l, say) == To.Top.say(L.Link.says([say(L.Body{He.Kept.n(H.Range, k), n})], L.Link.next(l, Nil{})), He.Kept.h(H.Range, k)) : To.Act()}:
  match k:
    case N.Kept{_, _}: {==}

def kept.worded(k: N.Kept<T.Bytes()>, +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +n: Nat, -say: L.Body -> Ro.Say<L.Body>) ->
  {Ne.worded(k, Ne.Y{ya, yb, l, z, la, ra, lb, rb}, n, say) == Ne.Y{ya, yb, L.Link.says([say(L.Body{He.Kept.n(T.Bytes(), k), n})], L.Link.next(l, Nil{})), He.Kept.h(T.Bytes(), k), la, ra, lb, rb} : Ne.Y}:
  match k:
    case N.Kept{_, _}: {==}

# What the proof keeps
# --------------------

def Run.rs(r: Ho.Run) -> Bytes():
  match r:
    case Ho.Run{_, rs, _}: rs

# the requests so far, the first one first
def qs(r: Ho.Run) -> Bytes():
  List.reverse(&2, T.Bytes(), Lo.Run.seen(r))

# THE STATEMENT for the fuel g: when both are at the same point, before they start roles, they end in the same way
def Sim(~Ctx: Data, ~F: Ctx -> Bytes() -> X.P() -> Type, +g: Nat) -> Type:
  @+f: Ho.Fix -> @+r: Ho.Run -> @+t: C.Table -> @+m: M.Mem() -> @+x: N.Heap<H.Range> -> @+a: Ho.Act -> @+b: Ho.Act -> @+y: Ne.Y -> @+c: Ctx ->
    Re.Rel(y, t, m, x, a, b) -> F(c)(Run.rs(r))(Ne.both(y, Nil{})) -> Lo.Done(Go.run(g, f, r, t, m, a, b, To.Top.say(Ne.link(y), x))) ->
    Says(f, Go.run(g, f, r, t, m, a, b, To.Top.say(Ne.link(y), x)), y, Run.rs(r), qs(r))

def Below(~Ctx: Data, ~F: Ctx -> Bytes() -> X.P() -> Type, +n: Nat) -> Type:
  @+g: Nat -> {Nat.is_lt(g, n) == True{} : Bool} -> Sim(~Ctx, ~F, g)

def lower(~Ctx: Data, ~F: Ctx -> Bytes() -> X.P() -> Type, +k: Nat, +n: Nat, +lt: {Nat.is_lt(k, n) == True{} : Bool}, below: Below(~Ctx, ~F, n)) -> Below(~Ctx, ~F, k):
  +g => lg => below(g)(K.lt.le.lt(g, k, n, lg, K.lt.weak(k, n, lt)))

# what the pair y owes after it asked for bs
def Asked(+f: Ho.Fix, +o: Oc.Outcome, +y: Ne.Y, +bs: T.Bytes(), rs: Bytes(), +seen: Bytes()) -> Data:
  match rs:
    case Nil{}: {o == Oc.Outcome.yield{List.reverse(&2, T.Bytes(), Con{bs, seen})} : Oc.Outcome}
    case Con{+q, +rest}: Says(f, o, Ne.answered(y, q), rest, List.reverse(&2, T.Bytes(), Con{bs, seen}))

# the act after a response
def act.is(+t: C.Table, +q: T.Bytes(), +l: L.Link, +x: N.Heap<H.Range>, +j: U32, e: {He.Kept.n(H.Range, N.Heap.add(~H.Range, x, M.Issued.r(He.issued(t, q)))) == j : U32}) ->
  {To.Top.next(To.Top{To.At.asked{}, l, x}, H.Answer.region{M.Issued.r(He.issued(t, q))}) == To.Top.say(L.Link.says([Ro.Say.response{L.Body{j, Ro.size(q)}}], L.Link.next(l, Nil{})), He.Kept.h(H.Range, N.Heap.add(~H.Range, x, M.Issued.r(He.issued(t, q))))) : To.Act()}:
  +r: H.Range = M.Issued.r(He.issued(t, q))
  +k: N.Kept<H.Range> = N.Heap.add(~H.Range, x, r)
  %e : {To.Top.body(k, To.Size.of(r), l, b => Ro.Say.response{b}) == To.Top.say(L.Link.says([Ro.Say.response{L.Body{_, Ro.size(q)}}], L.Link.next(l, Nil{})), He.Kept.h(H.Range, k)) : To.Act()}
  %Hd.size.issued(t, q, Ro.size(q), {==}) : {To.Top.body(k, To.Size.of(r), l, b => Ro.Say.response{b}) == To.Top.say(L.Link.says([Ro.Say.response{L.Body{He.Kept.n(H.Range, k), _}}], L.Link.next(l, Nil{})), He.Kept.h(H.Range, k)) : To.Act()}
  kept.body(k, To.Size.of(r), l, b => Ro.Say.response{b})

# the run goes on with the response q
def more(~Ctx: Data, ~F: Ctx -> Bytes() -> X.P() -> Type, +k: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +c: Ctx, +q: T.Bytes(),
  sim: Sim(~Ctx, ~F, k), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b), keeps: F(c)(Run.rs(r))(Fa.heard(Ne.both(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{}), [Ro.Say.response{q}], 0n, Nil{})),
  h: K.P2(He.Same(He.Kept.h(H.Range, N.Heap.add(~H.Range, x, M.Issued.r(He.issued(t, q)))), He.Kept.h(T.Bytes(), N.Heap.add(~T.Bytes(), z, q)), M.Issued.t(He.issued(t, q)), M.held(m, t, q)),
    {He.Kept.n(H.Range, N.Heap.add(~H.Range, x, M.Issued.r(He.issued(t, q)))) == He.Kept.n(T.Bytes(), N.Heap.add(~T.Bytes(), z, q)) : U32})) ->
  Go.Goal(k, f, r, M.Issued.t(He.issued(t, q)), M.held(m, t, q), +o => Says(f, o, Ne.answered(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, q), Run.rs(r), qs(r)), a, b, To.Top.next(To.Top{To.At.asked{}, l, x}, H.Answer.region{M.Issued.r(He.issued(t, q))})):
  match rel h:
    case Re.Rels{_, +one, +two, +places, +main, +lives} Tuple{+same, +e}:
      +y: Ne.Y = Ne.Y{ya, yb, l, z, la, ra, lb, rb}
      +xk: N.Heap<H.Range> = He.Kept.h(H.Range, N.Heap.add(~H.Range, x, M.Issued.r(He.issued(t, q))))
      +zk: N.Kept<T.Bytes()> = N.Heap.add(~T.Bytes(), z, q)
      +j: U32 = He.Kept.n(T.Bytes(), zk)
      +t2: C.Table = M.Issued.t(He.issued(t, q))
      +m2: M.Mem() = M.held(m, t, q)
      +l2: L.Link = L.Link.says([Ro.Say.response{L.Body{j, Ro.size(q)}}], L.Link.next(l, Nil{}))
      +y2: Ne.Y = Ne.Y{ya, yb, l2, He.Kept.h(T.Bytes(), zk), la, ra, lb, rb}
      +w: {Ne.answered(y, q) == y2 : Ne.Y} = kept.worded(zk, ya, yb, l, z, la, ra, lb, rb, Ro.size(q), b => Ro.Say.response{b})
      %Equal.sym(To.Act(), To.Top.next(To.Top{To.At.asked{}, l, x}, H.Answer.region{M.Issued.r(He.issued(t, q))}), To.Top.say(l2, xk), act.is(t, q, l, x, j, e)) :
        Go.Goal(k, f, r, t2, m2, +o => Says(f, o, Ne.answered(y, q), Run.rs(r), qs(r)), a, b, _)
      %Equal.sym(Ne.Y, Ne.answered(y, q), y2, w) : Go.Goal(k, f, r, t2, m2, +o => Says(f, o, _, Run.rs(r), qs(r)), a, b, To.Top.say(l2, xk))
      sim(f)(r)(t2)(m2)(xk)(a)(b)(y2)(c)(
        Re.move(Ne.Y{ya, yb, l, He.Kept.h(T.Bytes(), zk), la, ra, lb, rb}, t2, m2, xk, a, b, l2, worded(l, L.Body{j, Ro.size(q)}, places), Re.Rels{same, one, two, places, main, lives}))(
        (%w : F(c)(Run.rs(r))(Ne.both(_, Nil{})); %Ne.answered.is(y, q, Nil{}, Nil{}) : F(c)(Run.rs(r))(_); keeps))

# the user stops
def yields(n: Nat, +f: Ho.Fix, +fate: List<&2, Bool>, +seen: Bytes(), +t: C.Table, +m: M.Mem(), +a: Ho.Act, +b: Ho.Act) ->
  {Go.run(n, f, Ho.Run{fate, Nil{}, seen}, t, m, a, b, H.Action.done{H.Answer.yield{}}) == Oc.Outcome.yield{List.reverse(&2, T.Bytes(), seen)} : Oc.Outcome}:
  match f:
    case Ho.Fix{+roles, +y, +i, +all}:
      +h: Ho.Host() = Ho.host(Ho.Fix{roles, y, i, all}, Ho.Run{fate, Nil{}, seen}, t, m, a, b)
      %Equal.sym(Ho.Res(), Lo.looped(n, h, H.Action.done{H.Answer.yield{}}), H.Response{h, H.Answer.yield{}}, Lo.done(n, h, H.Answer.yield{})) : {Bi.observe(~I.X, ~I.read, _) == Oc.Outcome.yield{List.reverse(&2, T.Bytes(), seen)} : Oc.Outcome}
      {==}

def ask.if(~Ctx: Data, ~F: Ctx -> Bytes() -> X.P() -> Type, rs: Bytes(), +n: Nat, +f: Ho.Fix, +fate: List<&2, Bool>, +seen: Bytes(), +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +c: Ctx, +es: List<&2, Ro.Entry>, +ns: List<&2, Ro.Note>, +sp: Ro.Spot, +g: H.Range, +bs: T.Bytes(),
  below: Below(~Ctx, ~F, n), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b), next: Fa.Told.next(F(c), Ne.both(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{}), Some{Ro.Tell{es, ns, Ro.Last.ask{sp}}}, rs),
  +has: M.Has(C.Table.live(t), m, g, bs), +d: Lo.Done(Go.run(n, f, Ho.Run{fate, rs, seen}, t, m, a, b, H.Action.send{To.Top{To.At.asked{}, l, x}, H.Request.ask{g}}))) ->
  Asked(f, Go.run(n, f, Ho.Run{fate, rs, seen}, t, m, a, b, H.Action.send{To.Top{To.At.asked{}, l, x}, H.Request.ask{g}}), Ne.Y{ya, yb, l, z, la, ra, lb, rb}, bs, rs, seen):
  match rs:
    case Nil{}:
      +o: Oc.Outcome = Oc.Outcome.yield{List.reverse(&2, T.Bytes(), Con{bs, seen})}
      Go.one(n, f, Ho.Run{fate, Nil{}, seen}, t, m, a, b, To.Top{To.At.asked{}, l, x}, H.Request.ask{g}, Ho.Run{fate, Nil{}, Con{bs, seen}}, t, m, a, b, H.Answer.yield{}, p => {p == o : Oc.Outcome},
        Lo.ask.none(f, fate, seen, t, m, a, b, g, bs, has), Unit{}, d, +k => lt => dk => yields(k, f, fate, Con{bs, seen}, t, m, a, b))
    case Con{+q, +rest}:
      +y: Ne.Y = Ne.Y{ya, yb, l, z, la, ra, lb, rb}
      Go.one(n, f, Ho.Run{fate, Con{q, rest}, seen}, t, m, a, b, To.Top{To.At.asked{}, l, x}, H.Request.ask{g}, Ho.Run{fate, rest, Con{bs, seen}}, M.Issued.t(He.issued(t, q)), M.held(m, t, q), a, b, H.Answer.region{M.Issued.r(He.issued(t, q))},
        +o => Says(f, o, Ne.answered(y, q), rest, List.reverse(&2, T.Bytes(), Con{bs, seen})),
        Lo.ask.more(f, fate, q, rest, seen, t, m, a, b, g, bs, has), Unit{}, d,
        +k => lt => more(~Ctx, ~F, k, f, Ho.Run{fate, rest, Con{bs, seen}}, t, m, x, a, b, ya, yb, l, z, la, ra, lb, rb, c, q, below(k)(lt), rel, next(0n)(Nil{}), He.add(x, z, t, m, q, Go.rel.same(ya, yb, l, z, la, ra, lb, rb, t, m, x, a, b, rel))))

def use.F(c: Unit) -> Bytes() -> X.P() -> Type:
  rs => p => Empty

def use.ask() -> Type:
  @+n: Nat -> Below(~Unit, ~use.F, n)

def use.ask.if(rs: Bytes(), +n: Nat, +f: Ho.Fix, +fate: List<&2, Bool>, +seen: Bytes(), +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +es: List<&2, Ro.Entry>, +ns: List<&2, Ro.Note>, +sp: Ro.Spot, +g: H.Range, +bs: T.Bytes(),
  below: Below(~Unit, ~use.F, n), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b), next: Fa.Told.next(use.F(Unit{}), Ne.both(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{}), Some{Ro.Tell{es, ns, Ro.Last.ask{sp}}}, rs),
  +has: M.Has(C.Table.live(t), m, g, bs), +d: Lo.Done(Go.run(n, f, Ho.Run{fate, rs, seen}, t, m, a, b, H.Action.send{To.Top{To.At.asked{}, l, x}, H.Request.ask{g}}))) ->
  Asked(f, Go.run(n, f, Ho.Run{fate, rs, seen}, t, m, a, b, H.Action.send{To.Top{To.At.asked{}, l, x}, H.Request.ask{g}}), Ne.Y{ya, yb, l, z, la, ra, lb, rb}, bs, rs, seen):
  ask.if(~Unit, ~use.F, rs, n, f, fate, seen, t, m, x, a, b, ya, yb, l, z, la, ra, lb, rb, Unit{}, es, ns, sp, g, bs, below, rel, next, has, d)
