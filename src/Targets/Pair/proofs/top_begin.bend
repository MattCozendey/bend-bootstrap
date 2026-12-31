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
import ./top_exact.bend as Ex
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
def begins(+y: Ne.Y, +i: T.Bytes(), +cs: Si.Cs()) -> {X.drive(Ne.both(y, Con{Ne.choice(Nil{}, 0n), cs}), [Ro.Say.begin{i}]) == Ne.said(Ne.begun(y, i), cs) : Ne.MP()}:
  +p: X.P() = Ne.both(y, Con{Ne.choice(Nil{}, 0n), cs})
  +row: Ne.Row() = [Ro.Say.begin{i}]
  K.trans3(Ne.MP(), X.drive(p, row), N.Both.say(~I.X, ~I.X, Fa.heard(p, row, 0n, cs), Nil{}, False{}), N.Both.say(~I.X, ~I.X, Ne.both(Ne.begun(y, i), cs), Nil{}, False{}), Ne.said(Ne.begun(y, i), cs),
    Ne.drive(y, row, Nil{}, 0n, cs), Equal.cong(X.P(), Ne.MP(), z => N.Both.say(~I.X, ~I.X, z, Nil{}, False{}), Fa.heard(p, row, 0n, cs), Ne.both(Ne.begun(y, i), cs), Ne.begun.is(y, i, Con{Ne.choice(Nil{}, 0n), cs}, cs)),
    Ne.say.is(Ne.begun(y, i), cs))

# The count for the whole run
# ---------------------------

# v is what the loop gives with g requests for the session r of n steps
def Is(r: Ex.Run, +f: Ho.Fix, +v: Lo.Fin, +g: Nat, +n: Nat) -> Data:
  match r:
    case Ex.Run.end{+qs, +e}: {v == Si.ended(f, e, qs) : Lo.Fin}
    case Ex.Run.short{+qs}: K.P2({v == Lo.Fin{Oc.Outcome.not_done{}, qs} : Lo.Fin}, {Nat.is_le(g, Nat.mul(1n+n, Ex.Cost())) == True{} : Bool})
    case Ex.Run.other{}: Empty

# the pair y hears the row at its begin. m: the most choices
def All(+f: Ho.Fix, +v: Lo.Fin, +g: Nat, +m: Nat, +y: Ne.Y, +row: Ne.Row(), +rs: Si.Bytes()) -> Data:
  M.Ex(Si.Cs(), cs => M.Ex(Nat, n => K.P2(Si.NLe(Si.len(cs), m), Is(Si.session(n, Ne.both(y, cs), row, rs, Nil{}), f, v, g, n))))

def mul.le(m: Nat) -> Si.NLe(Nat.mul(m, Go.Most()), Nat.mul(m, Ex.Cost())):
  match m:
    case 0n: {==}
    case 1n+(+k): K.le.trans(Nat.add(Go.Most(), Nat.mul(k, Go.Most())), Nat.add(Go.Most(), Nat.mul(k, Ex.Cost())), Nat.add(Ex.Cost(), Nat.mul(k, Ex.Cost())), K.le.mono(Go.Most(), Nat.mul(k, Go.Most()), Nat.mul(k, Ex.Cost()), mul.le(k)), K.le.right(3n, Nat.add(Go.Most(), Nat.mul(k, Ex.Cost()))))

# the three requests of the begin have room too
def cost.le(+g: Nat, +n: Nat, +k: Nat, l: Si.NLe(g, 3n+n), h: Si.Room(n, 1n+k)) -> Si.NLe(g, Nat.mul(1n+k, Ex.Cost())):
  K.le.trans(g, 3n+n, Nat.mul(1n+k, Ex.Cost()), l, K.le.trans(3n+n, 3n+Nat.mul(1n+k, Go.Most()), Nat.add(Ex.Cost(), Nat.mul(k, Ex.Cost())), h, K.le.mono(Ex.Cost(), Nat.mul(k, Go.Most()), Nat.mul(k, Ex.Cost()), mul.le(k))))

def is.of(r: Ex.Run, +f: Ho.Fix, +v: Lo.Fin, +g: Nat, +n: Nat, +k: Nat, l: Si.NLe(g, 3n+n), h: Si.Is(r, f, v, n, 1n, k)) -> Is(r, f, v, g, 1n+k):
  match r h:
    case Ex.Run.end{_, _} e: e
    case Ex.Run.short{_} Tuple{e, c}: Tuple{e, cost.le(g, n, 1n+k, l, c)}
    case Ex.Run.other{} no: no

def all.of(+f: Ho.Fix, +v: Lo.Fin, +g: Nat, +n: Nat, +m: Nat, +y: Ne.Y, +i: T.Bytes(), +rs: Si.Bytes(), +l: Si.NLe(g, 3n+n), h: Si.Says(f, v, n, 1n, m, Ne.begun(y, i), rs, Nil{})) -> All(f, v, g, 1n+m, y, [Ro.Say.begin{i}], rs):
  match h:
    case Si.Alt.cut{Tuple{e, c}}: Tuple{Nil{}, Tuple{0n, Tuple{{==}, Tuple{e, cost.le(g, n, 0n, l, c)}}}}
    case Si.Alt.live{Tuple{+cs, Tuple{+k, M.P3{l1, is0, _}}}}:
      Tuple{Con{Ne.choice(Nil{}, 0n), cs}, Tuple{1n+k, Tuple{l1,
        (%Equal.sym(Ne.MP(), X.drive(Ne.both(y, Con{Ne.choice(Nil{}, 0n), cs}), [Ro.Say.begin{i}]), Ne.said(Ne.begun(y, i), cs), begins(y, i, cs)) : Is(Si.after(k, _, rs, Nil{}), f, v, g, 1n+k);
         is.of(Si.after(k, Ne.said(Ne.begun(y, i), cs), rs, Nil{}), f, v, g, n, k, l, is0))}}}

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

# the most choices of the pair with its begin
def Cs1(+rs: Si.Bytes(), +fate: Si.Vs()) -> Nat:
  2n+Nat.double(Nat.add(List.length(&2, Bool, fate), Si.rslen(rs)))

# the session from the first row
def End(+g: Nat, +cap: Nat, +slots: U32, +a: I.X, +b: I.X, +x: I.X, +i: T.Bytes(), +rs: Si.Bytes(), +fate: Si.Vs()) -> Lo.Fin -> Data:
  +v => All(Fx(a, b, x, i, rs), v, g, Cs1(rs, fate), Y0(cap, slots, a, b), [Ro.Say.begin{i}], rs)

# j: the requests before
def Goal(+g: Nat, +j: Nat, +n: Nat, -h: Ho.Host(), -act: To.Act(), G: Lo.Fin -> Data) -> Type:
  Si.NLe(g, Nat.add(j, n)) -> G(Lo.run(n, h, act))

def Zero(+g: Nat, G: Lo.Fin -> Data) -> Data:
  Go.ZeroIf(Nat.is_le(g, Ex.Cost()), G, Lo.Fin{Oc.Outcome.not_done{}, Nil{}})

def end.zero(+g: Nat, +cap: Nat, +slots: U32, +a: I.X, +b: I.X, +x: I.X, +i: T.Bytes(), +rs: Si.Bytes(), +fate: Si.Vs()) -> Zero(g, End(g, cap, slots, a, b, x, i, rs, fate)):
  Si.zero.if(Nat.is_le(g, Ex.Cost()), End(g, cap, slots, a, b, x, i, rs, fate), Lo.Fin{Oc.Outcome.not_done{}, Nil{}}, e => Tuple{Nil{}, Tuple{0n, Tuple{{==}, Tuple{{==}, e}}}})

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

def needs.first(fate: Si.Vs(), +rs: Si.Bytes(), +e: Nat, l: Si.NLe(e, 1n)) -> Si.NLe(1n+Si.Need(fate, rs, e), Cs1(rs, fate)):
  match fate:
    case Nil{}: K.le.of_zero(1n+Nat.double(Si.rslen(rs)))
    case Con{_, +more}:
      +d: Nat = Nat.double(1n+Nat.add(List.length(&2, Bool, more), Si.rslen(rs)))
      %K.add.comm(d, e) : Si.NLe(1n+_, 2n+d)
      %K.add.comm(d, 1n) : Si.NLe(1n+Nat.add(d, e), 1n+_)
      K.le.mono(d, e, 1n, l)

def all.more(+f: Ho.Fix, +v: Lo.Fin, +g: Nat, +m: Nat, +k: Nat, +y: Ne.Y, +row: Ne.Row(), +rs: Si.Bytes(), l: Si.NLe(m, k), h: All(f, v, g, m, y, row, rs)) -> All(f, v, g, k, y, row, rs):
  match h:
    case Tuple{+cs, Tuple{+n, Tuple{a, b}}}: Tuple{cs, Tuple{n, Tuple{K.le.trans(Si.len(cs), m, k, a, l), b}}}

# both roles are there
def run.sim(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, ~facts: Ma.FF(~Ctx, ~F), +n: Nat, +g: Nat, +f: Ho.Fix, +fate: Si.Vs(), +rs: Si.Bytes(), +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act, +y0: Ne.Y, +y: Ne.Y, +i: T.Bytes(), +c: Ctx,
  +e: {Ne.begun(y0, i) == y : Ne.Y}, rel: Re.Rel(y, t, m, x, a, b), keeps: F(c)(rs)(Fa.heard(Ne.both(y0, Nil{}), [Ro.Say.begin{i}], 0n, Nil{})), l: Si.NLe(g, 3n+n)) ->
  All(f, Go.run(n, f, Rn(rs, fate), t, m, a, b, To.Top.say(Ne.link(y), x)), g, Cs1(rs, fate), y0, [Ro.Say.begin{i}], rs):
  +v: Lo.Fin = Go.run(n, f, Rn(rs, fate), t, m, a, b, To.Top.say(Ne.link(y), x))
  +k: Nat = Si.Need(fate, rs, Si.rests(y))
  all.more(f, v, g, 1n+k, Cs1(rs, fate), y0, [Ro.Say.begin{i}], rs, needs.first(fate, rs, Si.rests(y), Si.rests.one(y, L.Side.runs(L.Link.side(Ne.link(Ne.started(y)), L.Who.one{})), {==})),
    all.of(f, v, g, n, k, y0, i, rs, l,
      (%Equal.sym(Ne.Y, Ne.begun(y0, i), y, e) : Si.Says(f, v, n, 1n, k, _, rs, Nil{});
       Wh.sim(~Ctx, ~F, ~facts, n)(f)(Rn(rs, fate))(t)(m)(x)(a)(b)(y)(c)(rel)((%e : F(c)(rs)(Ne.both(_, Nil{})); %Ne.begun.is(y0, i, Nil{}, Nil{}) : F(c)(rs)(_); keeps)))))

# one request of the begin
def sends(n: Nat, +g: Nat, +j: Nat, +h: Ho.Host(), +c: To.Top, +q: H.Request, +k: Ho.Host(), +y: H.Answer, +act: To.Act(), -G: Lo.Fin -> Data, zero: Zero(g, G), +lj: Si.NLe(Nat.add(j, 0n), Ex.Cost()),
  e0: {Lo.run(0n, h, H.Action.send{c, q}) == Lo.Fin{Oc.Outcome.not_done{}, Nil{}} : Lo.Fin}, e: {Ho.does(h, q) == H.Response{k, y} : Ho.Res()}, goes: Lo.Goes(y), +s: {To.Top.next(c, y) == act : To.Act()}, go: @+m: Nat -> Goal(g, 1n+j, m, k, act, G)) ->
  Goal(g, j, n, h, H.Action.send{c, q}, G):
  match n:
    case 0n: l => (%Equal.sym(Lo.Fin, Lo.run(0n, h, H.Action.send{c, q}), Lo.Fin{Oc.Outcome.not_done{}, Nil{}}, e0) : G(_);
      Go.zero.get(Nat.is_le(g, Ex.Cost()), G, Lo.Fin{Oc.Outcome.not_done{}, Nil{}}, K.le.trans(g, Nat.add(j, 0n), Ex.Cost(), l, lj), zero))
    case 1n+(+m): l => (%Equal.sym(Lo.Fin, Lo.run(1n+m, h, H.Action.send{c, q}), Lo.run(m, k, To.Top.next(c, y)), Lo.next(m, h, c, q, k, y, e, goes)) : G(_);
      %Equal.sym(To.Act(), To.Top.next(c, y), act, s) : G(Lo.run(m, k, _));
      go(m)((%K.add.succ(j, m) : Si.NLe(g, _); l)))

def run.one(+cap: Nat, +slots: U32, +n: Nat, +g: Nat, +a: I.X, +b: I.X, +x: I.X, +i: T.Bytes(), +rs: Si.Bytes(), +fate: List<&2, Bool>, +e: SameN(i), go: @+k: Nat -> Goal(g, 1n, k, Hy(a, b, x, i, rs, fate), H.Action.send{To.Top{To.At.main{}, L1(cap, slots, i), Xk(i)}, H.Request.start{0n}}, End(g, cap, slots, a, b, x, i, rs, fate))) ->
  Goal(g, 0n, n, Hz(a, b, x, i, rs, fate), To.Top.start(cap, slots), End(g, cap, slots, a, b, x, i, rs, fate)):
  +r: H.Range = M.Issued.r(He.issued(t0(), i))
  +c: To.Top = To.Top{To.At.input{}, link0(cap, slots), heap0(H.Range)}
  sends(n, g, 0n, Hz(a, b, x, i, rs, fate), c, H.Request.initial{}, Hy(a, b, x, i, rs, fate), H.Answer.region{r}, H.Action.send{To.Top{To.At.main{}, L1(cap, slots, i), Xk(i)}, H.Request.start{0n}}, End(g, cap, slots, a, b, x, i, rs, fate), end.zero(g, cap, slots, a, b, x, i, rs, fate), {==}, {==},
    initial(Ho.rest(Fx(a, b, x, i, rs), Rn(rs, fate)), X.roles(a, b), x, i, rs, fate), Unit{}, act1(cap, slots, i, e), go)

# the acts of the coordinator while the roles start
def Send1(+cap: Nat, +slots: U32, +i: T.Bytes()) -> To.Top:
  To.Top{To.At.main{}, L1(cap, slots, i), Xk(i)}

def Send2(+cap: Nat, +slots: U32, +i: T.Bytes()) -> To.Top:
  To.Top{To.At.helper{}, L1(cap, slots, i), Xk(i)}

def next.one(+cap: Nat, +slots: U32, +i: T.Bytes()) -> {To.Top.next(Send1(cap, slots, i), H.Answer.ok{}) == H.Action.send{Send2(cap, slots, i), H.Request.start{1n}} : To.Act()}:
  {==}

def next.two(+cap: Nat, +slots: U32, +i: T.Bytes()) -> {To.Top.next(Send2(cap, slots, i), H.Answer.ok{}) == To.Top.say(L1(cap, slots, i), Xk(i)) : To.Act()}:
  {==}

def main.starts(+cap: Nat, +slots: U32, +n: Nat, +g: Nat, +a: I.X, +b: I.X, +x: I.X, +i: T.Bytes(), +rs: Si.Bytes(), +fate: List<&2, Bool>, go: @+k: Nat -> Goal(g, 2n, k, Hw(a, b, x, i, rs, fate), H.Action.send{Send2(cap, slots, i), H.Request.start{1n}}, End(g, cap, slots, a, b, x, i, rs, fate))) ->
  Goal(g, 1n, n, Hy(a, b, x, i, rs, fate), H.Action.send{Send1(cap, slots, i), H.Request.start{0n}}, End(g, cap, slots, a, b, x, i, rs, fate)):
  sends(n, g, 1n, Hy(a, b, x, i, rs, fate), Send1(cap, slots, i), H.Request.start{0n}, Hw(a, b, x, i, rs, fate), H.Answer.ok{}, H.Action.send{Send2(cap, slots, i), H.Request.start{1n}}, End(g, cap, slots, a, b, x, i, rs, fate), end.zero(g, cap, slots, a, b, x, i, rs, fate), {==}, {==},
    start.one(a, b, x, i, rs, fate), Unit{}, next.one(cap, slots, i), go)

def helper.starts(+cap: Nat, +slots: U32, +n: Nat, +g: Nat, +a: I.X, +b: I.X, +x: I.X, +i: T.Bytes(), +rs: Si.Bytes(), +fate: List<&2, Bool>, go: @+k: Nat -> Goal(g, 3n, k, Hv(a, b, x, i, rs, fate), To.Top.say(L1(cap, slots, i), Xk(i)), End(g, cap, slots, a, b, x, i, rs, fate))) ->
  Goal(g, 2n, n, Hw(a, b, x, i, rs, fate), H.Action.send{Send2(cap, slots, i), H.Request.start{1n}}, End(g, cap, slots, a, b, x, i, rs, fate)):
  sends(n, g, 2n, Hw(a, b, x, i, rs, fate), Send2(cap, slots, i), H.Request.start{1n}, Hv(a, b, x, i, rs, fate), H.Answer.ok{}, To.Top.say(L1(cap, slots, i), Xk(i)), End(g, cap, slots, a, b, x, i, rs, fate), end.zero(g, cap, slots, a, b, x, i, rs, fate), {==}, {==},
    start.two(a, b, x, i, rs, fate), Unit{}, next.two(cap, slots, i), go)

def goes.on(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, ~facts: Ma.FF(~Ctx, ~F), +cap: Nat, +slots: U32, +n: Nat, +g: Nat, +a: I.X, +b: I.X, +x: I.X, +i: T.Bytes(), +rs: Si.Bytes(), +fate: List<&2, Bool>, +c: Ctx, begin: F(c)(rs)(Fa.heard(Ne.both(Y0(cap, slots, a, b), Nil{}), [Ro.Say.begin{i}], 0n, Nil{})),
  same: He.Same(He.Kept.h(H.Range, X1(i)), He.Kept.h(T.Bytes(), Z1(i)), T1(i), M1(i))) -> Goal(g, 3n, n, Hv(a, b, x, i, rs, fate), To.Top.say(L1(cap, slots, i), Xk(i)), End(g, cap, slots, a, b, x, i, rs, fate)):
  l => run.sim(~Ctx, ~F, ~facts, n, g, Fx(a, b, x, i, rs), fate, rs, T1(i), M1(i), Xk(i), Ho.Act.idle{a}, Ho.Act.idle{b}, Y0(cap, slots, a, b), Y1(cap, slots, a, b, i), i, c, begun.y1(cap, slots, a, b, i), rel1(cap, slots, a, b, i, same), begin, l)

# LEMMA: the whole run
def whole(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, ~facts: Ma.FF(~Ctx, ~F), +cap: Nat, +slots: U32, +n: Nat, +g: Nat, +a: I.X, +b: I.X, +x: I.X, +i: T.Bytes(), +rs: Si.Bytes(), +fate: List<&2, Bool>, +c: Ctx, begin: F(c)(rs)(Fa.heard(Ne.both(Y0(cap, slots, a, b), Nil{}), [Ro.Say.begin{i}], 0n, Nil{})),
  h: K.P2(He.Same(He.Kept.h(H.Range, X1(i)), He.Kept.h(T.Bytes(), Z1(i)), T1(i), M1(i)), SameN(i))) ->
  Goal(g, 0n, n, Hz(a, b, x, i, rs, fate), To.Top.start(cap, slots), End(g, cap, slots, a, b, x, i, rs, fate)):
  match h:
    case Tuple{+same, +e}:
      run.one(cap, slots, n, g, a, b, x, i, rs, fate, e, +j => main.starts(cap, slots, j, g, a, b, x, i, rs, fate, +k => helper.starts(cap, slots, k, g, a, b, x, i, rs, fate, +o => goes.on(~Ctx, ~F, ~facts, cap, slots, o, g, a, b, x, i, rs, fate, c, begin, same))))

def use.whole(+cap: Nat, +slots: U32, +n: Nat, +g: Nat, +a: I.X, +b: I.X, +x: I.X, +i: T.Bytes(), +rs: Si.Bytes(), +fate: List<&2, Bool>, begin: Si.use.F(Unit{})(rs)(Fa.heard(Ne.both(Y0(cap, slots, a, b), Nil{}), [Ro.Say.begin{i}], 0n, Nil{})), h: K.P2(He.Same(He.Kept.h(H.Range, X1(i)), He.Kept.h(T.Bytes(), Z1(i)), T1(i), M1(i)), SameN(i))) ->
  Goal(g, 0n, n, Hz(a, b, x, i, rs, fate), To.Top.start(cap, slots), End(g, cap, slots, a, b, x, i, rs, fate)):
  whole(~Unit, ~Si.use.F, ~Ma.use.facts, cap, slots, n, g, a, b, x, i, rs, fate, Unit{}, begin, h)
