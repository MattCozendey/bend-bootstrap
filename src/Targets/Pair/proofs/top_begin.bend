# The begin of the coordinator, and the end of the whole run
# ==========================================================

import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/proofs/kit.bend as K
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../Model/host.bend as H
import ../Model/bind.bend as Bi
import ../Model/raw.bend as Raw
import ../Model/raw_loop.bend as Rl
import ../control.bend as C
import ../steps.bend as St
import ../instances.bend as I
import ../link.bend as L
import ../nest.bend as N
import ../read.bend as Rd
import ../role.bend as Ro
import ../top.bend as To
import ./link/message.bend as Me
import ./own_law.bend as Ow
import ./top_text.bend as X
import ./top_mem.bend as M
import ./top_heap.bend as He
import ./top_facts.bend as Fa
import ./top_flags.bend as F
import ./top_tells.bend as Te
import ./top_moves.bend as Mo
import ./top_packet.bend as Pa
import ./top_row.bend as Rw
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
import ./top_all.bend as Al
import ./top_whole.bend as Wh

# The host before its first request
# ---------------------------------

def empty(+q: Hd.Rest, +t: C.Table, +m: M.Mem()) -> Ho.Host():
  H.Host{Hd.env(q, t, m), Tr.Tree.none{}, Tr.Tree.none{}}

def then(r: Ho.Res()) -> Ho.Host():
  match r:
    case H.Response{h, _}: h

def link0(+cap: Nat, +slots: U32) -> L.Link:
  L.Link.new(True{}, cap, slots)

def heap0(-A: Data) -> N.Heap<A>:
  N.Heap{L.Supply.new(), Tr.Tree.none{}}

def t0() -> C.Table:
  C.Table.new()

def m0() -> M.Mem():
  Tr.Tree.none{}

# the input is a range
def initial(+q: Hd.Rest, +roles: Tr.Tree<Maybe<&2, I.X>>, +x: I.X, +i: T.Bytes(), +rs: Si.Bytes(), +fate: List<&2, Bool>) ->
  {Ho.does(empty(Ho.rest(Ho.Fix{roles, x, i, rs}, Ho.Run{fate, rs, Nil{}}), t0(), m0()), H.Request.initial{})
    == H.Response{empty(Ho.rest(Ho.Fix{roles, x, i, rs}, Ho.Run{fate, rs, Nil{}}), M.Issued.t(He.issued(t0(), i)), M.held(m0(), t0(), i)), H.Answer.region{M.Issued.r(He.issued(t0(), i))}} : Ho.Res()}:
  +q: Hd.Rest = Ho.rest(Ho.Fix{roles, x, i, rs}, Ho.Run{fate, rs, Nil{}})
  Equal.cong(Hd.Res(), Ho.Res(), z => H.Host.reply(~Rw.Env(), ~I.X, Tr.Tree.none{}, Tr.Tree.none{}, z), Bi.private(~I.X, Hd.env(q, t0(), m0()), i),
    H.Response{Hd.env(q, M.Issued.t(He.issued(t0(), i)), M.held(m0(), t0(), i)), H.Answer.region{M.Issued.r(He.issued(t0(), i))}}, Ho.private(q, t0(), m0(), i))

def kept.input(k: N.Kept<H.Range>, -n: Nat, -l: L.Link) -> {To.Top.input(k, n, l) == H.Action.send{To.Top{To.At.main{}, L.Link.says([Ro.Say.begin{L.Body{He.Kept.n(H.Range, k), n}}], l), He.Kept.h(H.Range, k)}, H.Request.start{0n}} : To.Act()}:
  match k:
    case N.Kept{_, _}: {==}

def Y0(+cap: Nat, +slots: U32, a: I.X, b: I.X) -> Ne.Y:
  Ne.Y{a, b, link0(cap, slots), heap0(T.Bytes()), Nil{}, Nil{}, Nil{}, Nil{}}

# a step without a take, for the row of the begin
def begins(+y: Ne.Y, +i: T.Bytes(), +cs: Si.Cs(), +k: Nat, +rs: Si.Bytes(), +qs: Si.Bytes()) ->
  {X.session(1n+k, Ne.both(y, Con{Ne.choice(Nil{}, 0n), cs}), [Ro.Say.begin{i}], rs, qs) == Si.after(k, Ne.said(Ne.begun(y, i), cs), rs, qs) : Si.ME()}:
  +p: X.P() = Ne.both(y, Con{Ne.choice(Nil{}, 0n), cs})
  +row: Ne.Row() = [Ro.Say.begin{i}]
  Equal.cong(Ne.MP(), Si.ME(), z => Si.after(k, z, rs, qs), X.drive(p, row), Ne.said(Ne.begun(y, i), cs),
    K.trans3(Ne.MP(), X.drive(p, row), N.Both.say(~I.X, ~I.X, Fa.heard(p, row, 0n, cs), Nil{}, False{}), N.Both.say(~I.X, ~I.X, Ne.both(Ne.begun(y, i), cs), Nil{}, False{}), Ne.said(Ne.begun(y, i), cs),
      Ne.drive(y, row, Nil{}, 0n, cs), Equal.cong(X.P(), Ne.MP(), z => N.Both.say(~I.X, ~I.X, z, Nil{}, False{}), Fa.heard(p, row, 0n, cs), Ne.both(Ne.begun(y, i), cs), Ne.begun.is(y, i, Con{Ne.choice(Nil{}, 0n), cs}, cs)),
      Ne.say.is(Ne.begun(y, i), cs)))

def hears(+f: Ho.Fix, +o: Oc.Outcome, +y: Ne.Y, +i: T.Bytes(), +rs: Si.Bytes(), +qs: Si.Bytes(), h: Si.Says(f, o, Ne.begun(y, i), rs, qs)) -> Si.Hears(f, o, y, [Ro.Say.begin{i}], rs, qs):
  Si.ends.as(f, o, cs => k => Si.after(k, Ne.said(Ne.begun(y, i), cs), rs, qs), cs => k => X.session(k, Ne.both(y, cs), [Ro.Say.begin{i}], rs, qs), h, cs => Con{Ne.choice(Nil{}, 0n), cs}, k => 1n+k,
    +cs => +k => begins(y, i, cs, k, rs, qs))

# Both at the first point
# -----------------------

def user(+l: L.Link, +b: L.Body) -> F.E(l, L.Link.says([Ro.Say.begin{b}], l)):
  Si.user(l, Ro.Say.begin{b})

def X1(+i: T.Bytes()) -> N.Kept<H.Range>:
  N.Heap.add(~H.Range, heap0(H.Range), M.Issued.r(He.issued(t0(), i)))

def Z1(+i: T.Bytes()) -> N.Kept<T.Bytes()>:
  N.Heap.add(~T.Bytes(), heap0(T.Bytes()), i)

def L1(+cap: Nat, +slots: U32, +i: T.Bytes()) -> L.Link:
  L.Link.says([Ro.Say.begin{L.Body{He.Kept.n(T.Bytes(), Z1(i)), Ro.size(i)}}], link0(cap, slots))

def Y1(+cap: Nat, +slots: U32, a: I.X, b: I.X, +i: T.Bytes()) -> Ne.Y:
  Ne.Y{a, b, L1(cap, slots, i), He.Kept.h(T.Bytes(), Z1(i)), Nil{}, Nil{}, Nil{}, Nil{}}

def begun.y1(+cap: Nat, +slots: U32, +a: I.X, +b: I.X, +i: T.Bytes()) -> {Ne.begun(Y0(cap, slots, a, b), i) == Y1(cap, slots, a, b, i) : Ne.Y}:
  Si.kept.worded(Z1(i), a, b, link0(cap, slots), heap0(T.Bytes()), Nil{}, Nil{}, Nil{}, Nil{}, Ro.size(i), z => Ro.Say.begin{z})

def T1(+i: T.Bytes()) -> C.Table:
  M.Issued.t(He.issued(t0(), i))

def M1(+i: T.Bytes()) -> M.Mem():
  M.held(m0(), t0(), i)

def SameN(+i: T.Bytes()) -> Data:
  {He.Kept.n(H.Range, X1(i)) == He.Kept.n(T.Bytes(), Z1(i)) : U32}

def first(+i: T.Bytes()) -> K.P2(He.Same(He.Kept.h(H.Range, X1(i)), He.Kept.h(T.Bytes(), Z1(i)), T1(i), M1(i)), SameN(i)):
  He.add(heap0(H.Range), heap0(T.Bytes()), t0(), m0(), i, He.new())

def rel1(+cap: Nat, +slots: U32, +a: I.X, +b: I.X, +i: T.Bytes(), same: He.Same(He.Kept.h(H.Range, X1(i)), He.Kept.h(T.Bytes(), Z1(i)), T1(i), M1(i))) -> Re.Rel(Y1(cap, slots, a, b, i), T1(i), M1(i), He.Kept.h(H.Range, X1(i)), Ho.Act.idle{a}, Ho.Act.idle{b}):
  Re.move(Ne.Y{a, b, link0(cap, slots), He.Kept.h(T.Bytes(), Z1(i)), Nil{}, Nil{}, Nil{}, Nil{}}, T1(i), M1(i), He.Kept.h(H.Range, X1(i)), Ho.Act.idle{a}, Ho.Act.idle{b}, L1(cap, slots, i), user(link0(cap, slots), L.Body{He.Kept.n(T.Bytes(), Z1(i)), Ro.size(i)}),
    Re.Rels{same, Tuple{{==}, {==}}, Tuple{{==}, {==}}, {==}, {==}, {==}})

# the act after the input
def act1(+cap: Nat, +slots: U32, +i: T.Bytes(), e: SameN(i)) -> {To.Top.next(To.Top{To.At.input{}, link0(cap, slots), heap0(H.Range)}, H.Answer.region{M.Issued.r(He.issued(t0(), i))}) == H.Action.send{To.Top{To.At.main{}, L1(cap, slots, i), He.Kept.h(H.Range, X1(i))}, H.Request.start{0n}} : To.Act()}:
  +r: H.Range = M.Issued.r(He.issued(t0(), i))
  %e : {To.Top.input(X1(i), To.Size.of(r), link0(cap, slots)) == H.Action.send{To.Top{To.At.main{}, L.Link.says([Ro.Say.begin{L.Body{_, Ro.size(i)}}], link0(cap, slots)), He.Kept.h(H.Range, X1(i))}, H.Request.start{0n}} : To.Act()}
  %Hd.size.issued(t0(), i, Ro.size(i), {==}) : {To.Top.input(X1(i), To.Size.of(r), link0(cap, slots)) == H.Action.send{To.Top{To.At.main{}, L.Link.says([Ro.Say.begin{L.Body{He.Kept.n(H.Range, X1(i)), _}}], link0(cap, slots)), He.Kept.h(H.Range, X1(i))}, H.Request.start{0n}} : To.Act()}
  kept.input(X1(i), To.Size.of(r), link0(cap, slots))

def Fx(a: I.X, b: I.X, x: I.X, i: T.Bytes(), rs: Si.Bytes()) -> Ho.Fix:
  Ho.Fix{X.roles(a, b), x, i, rs}

def Rn(rs: Si.Bytes(), fate: List<&2, Bool>) -> Ho.Run:
  Ho.Run{fate, rs, Nil{}}

# the end of the session from the first row
def End(+cap: Nat, +slots: U32, +a: I.X, +b: I.X, +x: I.X, +i: T.Bytes(), +rs: Si.Bytes()) -> Oc.Outcome -> Type:
  +o => Si.Hears(Fx(a, b, x, i, rs), o, Y0(cap, slots, a, b), [Ro.Say.begin{i}], rs, Nil{})

def Goal(-n: Nat, -h: Ho.Host(), -act: To.Act(), -G: Oc.Outcome -> Type) -> Type:
  Lo.Done(Lo.run(n, h, act)) -> G(Lo.run(n, h, act))

def Hz(+a: I.X, +b: I.X, +x: I.X, +i: T.Bytes(), +rs: Si.Bytes(), +fate: List<&2, Bool>) -> Ho.Host():
  empty(Ho.rest(Fx(a, b, x, i, rs), Rn(rs, fate)), t0(), m0())

def Hy(+a: I.X, +b: I.X, +x: I.X, +i: T.Bytes(), +rs: Si.Bytes(), +fate: List<&2, Bool>) -> Ho.Host():
  empty(Ho.rest(Fx(a, b, x, i, rs), Rn(rs, fate)), T1(i), M1(i))

def Hw(+a: I.X, +b: I.X, +x: I.X, +i: T.Bytes(), +rs: Si.Bytes(), +fate: List<&2, Bool>) -> Ho.Host():
  then(Ho.does(Hy(a, b, x, i, rs, fate), H.Request.start{0n}))

def Hv(+a: I.X, +b: I.X, +x: I.X, +i: T.Bytes(), +rs: Si.Bytes(), +fate: List<&2, Bool>) -> Ho.Host():
  Ho.host(Fx(a, b, x, i, rs), Rn(rs, fate), T1(i), M1(i), Ho.Act.idle{a}, Ho.Act.idle{b})

def Xk(+i: T.Bytes()) -> N.Heap<H.Range>:
  He.Kept.h(H.Range, X1(i))

def start.one(+a: I.X, +b: I.X, +x: I.X, +i: T.Bytes(), +rs: Si.Bytes(), +fate: List<&2, Bool>) -> {Ho.does(Hy(a, b, x, i, rs, fate), H.Request.start{0n}) == H.Response{Hw(a, b, x, i, rs, fate), H.Answer.ok{}} : Ho.Res()}:
  {==}

def start.two(+a: I.X, +b: I.X, +x: I.X, +i: T.Bytes(), +rs: Si.Bytes(), +fate: List<&2, Bool>) -> {Ho.does(Hw(a, b, x, i, rs, fate), H.Request.start{1n}) == H.Response{Hv(a, b, x, i, rs, fate), H.Answer.ok{}} : Ho.Res()}:
  {==}

# both roles are there
def run.sim(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, ~facts: Ma.FF(~Ctx, ~F), +n: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act, +y0: Ne.Y, +y: Ne.Y, +i: T.Bytes(), +c: Ctx,
  +e: {Ne.begun(y0, i) == y : Ne.Y}, rel: Re.Rel(y, t, m, x, a, b), keeps: F(c)(Si.Run.rs(r))(Fa.heard(Ne.both(y0, Nil{}), [Ro.Say.begin{i}], 0n, Nil{}))) ->
  Go.Goal(n, f, r, t, m, +o => Si.Hears(f, o, y0, [Ro.Say.begin{i}], Si.Run.rs(r), Si.qs(r)), a, b, To.Top.say(Ne.link(y), x)):
  d => hears(f, Go.run(n, f, r, t, m, a, b, To.Top.say(Ne.link(y), x)), y0, i, Si.Run.rs(r), Si.qs(r),
    (%Equal.sym(Ne.Y, Ne.begun(y0, i), y, e) : Si.Says(f, Go.run(n, f, r, t, m, a, b, To.Top.say(Ne.link(y), x)), _, Si.Run.rs(r), Si.qs(r));
     Wh.sim(~Ctx, ~F, ~facts, n)(f)(r)(t)(m)(x)(a)(b)(y)(c)(rel)((%e : F(c)(Si.Run.rs(r))(Ne.both(_, Nil{})); %Ne.begun.is(y0, i, Nil{}, Nil{}) : F(c)(Si.Run.rs(r))(_); keeps))(d)))

# a request whose answer is ok
def okay(+n: Nat, +h: Ho.Host(), +c: To.Top, +q: H.Request, +g: Ho.Host(), +act: To.Act(), -G: Oc.Outcome -> Type, e: {Ho.does(h, q) == H.Response{g, H.Answer.ok{}} : Ho.Res()}, +s: {To.Top.next(c, H.Answer.ok{}) == act : To.Act()}, go: @+k: Nat -> Goal(k, g, act, G)) ->
  Goal(n, h, H.Action.send{c, q}, G):
  +d => Lo.one(n, h, c, q, g, H.Answer.ok{}, G, e, Unit{}, d, +k => l => (%Equal.sym(To.Act(), To.Top.next(c, H.Answer.ok{}), act, s) : Goal(k, g, _, G); go(k)))

def ranged(+n: Nat, +h: Ho.Host(), +c: To.Top, +q: H.Request, +g: Ho.Host(), +r: H.Range, +act: To.Act(), -G: Oc.Outcome -> Type, e: {Ho.does(h, q) == H.Response{g, H.Answer.region{r}} : Ho.Res()}, +s: {To.Top.next(c, H.Answer.region{r}) == act : To.Act()}, go: @+k: Nat -> Goal(k, g, act, G)) ->
  Goal(n, h, H.Action.send{c, q}, G):
  +d => Lo.one(n, h, c, q, g, H.Answer.region{r}, G, e, Unit{}, d, +k => l => (%Equal.sym(To.Act(), To.Top.next(c, H.Answer.region{r}), act, s) : Goal(k, g, _, G); go(k)))

def run.one(+cap: Nat, +slots: U32, +n: Nat, +a: I.X, +b: I.X, +x: I.X, +i: T.Bytes(), +rs: Si.Bytes(), +fate: List<&2, Bool>, +e: SameN(i), go: @+k: Nat -> Goal(k, Hy(a, b, x, i, rs, fate), H.Action.send{To.Top{To.At.main{}, L1(cap, slots, i), Xk(i)}, H.Request.start{0n}}, End(cap, slots, a, b, x, i, rs))) ->
  Goal(n, Hz(a, b, x, i, rs, fate), To.Top.start(cap, slots), End(cap, slots, a, b, x, i, rs)):
  +r: H.Range = M.Issued.r(He.issued(t0(), i))
  +c: To.Top = To.Top{To.At.input{}, link0(cap, slots), heap0(H.Range)}
  ranged(n, Hz(a, b, x, i, rs, fate), c, H.Request.initial{}, Hy(a, b, x, i, rs, fate), r, H.Action.send{To.Top{To.At.main{}, L1(cap, slots, i), Xk(i)}, H.Request.start{0n}}, End(cap, slots, a, b, x, i, rs), initial(Ho.rest(Fx(a, b, x, i, rs), Rn(rs, fate)), X.roles(a, b), x, i, rs, fate), act1(cap, slots, i, e), go)

# the acts of the coordinator while the roles start
def Send1(+cap: Nat, +slots: U32, +i: T.Bytes()) -> To.Top:
  To.Top{To.At.main{}, L1(cap, slots, i), Xk(i)}

def Send2(+cap: Nat, +slots: U32, +i: T.Bytes()) -> To.Top:
  To.Top{To.At.helper{}, L1(cap, slots, i), Xk(i)}

def next.one(+cap: Nat, +slots: U32, +i: T.Bytes()) -> {To.Top.next(Send1(cap, slots, i), H.Answer.ok{}) == H.Action.send{Send2(cap, slots, i), H.Request.start{1n}} : To.Act()}:
  {==}

def next.two(+cap: Nat, +slots: U32, +i: T.Bytes()) -> {To.Top.next(Send2(cap, slots, i), H.Answer.ok{}) == To.Top.say(L1(cap, slots, i), Xk(i)) : To.Act()}:
  {==}

def main.starts(+cap: Nat, +slots: U32, +n: Nat, +a: I.X, +b: I.X, +x: I.X, +i: T.Bytes(), +rs: Si.Bytes(), +fate: List<&2, Bool>, go: @+k: Nat -> Goal(k, Hw(a, b, x, i, rs, fate), H.Action.send{Send2(cap, slots, i), H.Request.start{1n}}, End(cap, slots, a, b, x, i, rs))) ->
  Goal(n, Hy(a, b, x, i, rs, fate), H.Action.send{Send1(cap, slots, i), H.Request.start{0n}}, End(cap, slots, a, b, x, i, rs)):
  okay(n, Hy(a, b, x, i, rs, fate), Send1(cap, slots, i), H.Request.start{0n}, Hw(a, b, x, i, rs, fate), H.Action.send{Send2(cap, slots, i), H.Request.start{1n}}, End(cap, slots, a, b, x, i, rs), start.one(a, b, x, i, rs, fate), next.one(cap, slots, i), go)

def helper.starts(+cap: Nat, +slots: U32, +n: Nat, +a: I.X, +b: I.X, +x: I.X, +i: T.Bytes(), +rs: Si.Bytes(), +fate: List<&2, Bool>, go: @+k: Nat -> Goal(k, Hv(a, b, x, i, rs, fate), To.Top.say(L1(cap, slots, i), Xk(i)), End(cap, slots, a, b, x, i, rs))) ->
  Goal(n, Hw(a, b, x, i, rs, fate), H.Action.send{Send2(cap, slots, i), H.Request.start{1n}}, End(cap, slots, a, b, x, i, rs)):
  okay(n, Hw(a, b, x, i, rs, fate), Send2(cap, slots, i), H.Request.start{1n}, Hv(a, b, x, i, rs, fate), To.Top.say(L1(cap, slots, i), Xk(i)), End(cap, slots, a, b, x, i, rs), start.two(a, b, x, i, rs, fate), next.two(cap, slots, i), go)

def goes.on(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, ~facts: Ma.FF(~Ctx, ~F), +cap: Nat, +slots: U32, +n: Nat, +c: Ctx, +a: I.X, +b: I.X, +x: I.X, +i: T.Bytes(), +rs: Si.Bytes(), +fate: List<&2, Bool>, begin: F(c)(rs)(Fa.heard(Ne.both(Y0(cap, slots, a, b), Nil{}), [Ro.Say.begin{i}], 0n, Nil{})),
  same: He.Same(He.Kept.h(H.Range, X1(i)), He.Kept.h(T.Bytes(), Z1(i)), T1(i), M1(i))) -> Goal(n, Hv(a, b, x, i, rs, fate), To.Top.say(L1(cap, slots, i), Xk(i)), End(cap, slots, a, b, x, i, rs)):
  run.sim(~Ctx, ~F, ~facts, n, Fx(a, b, x, i, rs), Rn(rs, fate), T1(i), M1(i), Xk(i), Ho.Act.idle{a}, Ho.Act.idle{b}, Y0(cap, slots, a, b), Y1(cap, slots, a, b, i), i, c, begun.y1(cap, slots, a, b, i), rel1(cap, slots, a, b, i, same), begin)

# LEMMA: the whole run
def whole(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, ~facts: Ma.FF(~Ctx, ~F), +cap: Nat, +slots: U32, +n: Nat, +c: Ctx, +a: I.X, +b: I.X, +x: I.X, +i: T.Bytes(), +rs: Si.Bytes(), +fate: List<&2, Bool>, begin: F(c)(rs)(Fa.heard(Ne.both(Y0(cap, slots, a, b), Nil{}), [Ro.Say.begin{i}], 0n, Nil{})),
  h: K.P2(He.Same(He.Kept.h(H.Range, X1(i)), He.Kept.h(T.Bytes(), Z1(i)), T1(i), M1(i)), SameN(i))) ->
  Goal(n, Hz(a, b, x, i, rs, fate), To.Top.start(cap, slots), End(cap, slots, a, b, x, i, rs)):
  match h:
    case Tuple{+same, +e}:
      run.one(cap, slots, n, a, b, x, i, rs, fate, e, +j => main.starts(cap, slots, j, a, b, x, i, rs, fate, +k => helper.starts(cap, slots, k, a, b, x, i, rs, fate, +g => goes.on(~Ctx, ~F, ~facts, cap, slots, g, c, a, b, x, i, rs, fate, begin, same))))


def use.whole(+cap: Nat, +slots: U32, +n: Nat, +a: I.X, +b: I.X, +x: I.X, +i: T.Bytes(), +rs: Si.Bytes(), +fate: List<&2, Bool>, begin: Si.use.F(Unit{})(rs)(Fa.heard(Ne.both(Y0(cap, slots, a, b), Nil{}), [Ro.Say.begin{i}], 0n, Nil{})), h: K.P2(He.Same(He.Kept.h(H.Range, X1(i)), He.Kept.h(T.Bytes(), Z1(i)), T1(i), M1(i)), SameN(i))) ->
  Goal(n, Hz(a, b, x, i, rs, fate), To.Top.start(cap, slots), End(cap, slots, a, b, x, i, rs)):
  whole(~Unit, ~Si.use.F, ~Ma.use.facts, cap, slots, n, Unit{}, a, b, x, i, rs, fate, begin, h)
