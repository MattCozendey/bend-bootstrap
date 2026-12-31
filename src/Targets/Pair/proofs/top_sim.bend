# The coordinator does what the pair of nest.bend does
# ====================================================
#
# F is what the facts of the link keep (top_facts.bend). The proof goes down on the fuel of the loop.

import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/proofs/kit.bend as K
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../../shared/reach.bend as R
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

def Bytes() -> Data:
  List<&2, T.Bytes()>

def Cs() -> Data:
  List<&2, N.Choice>

def Vs() -> Data:
  List<&2, Bool>

# The session of the pair with machines of the host
# -------------------------------------------------

def rd(x: X.P(), a: Nat, n: Nat) -> Maybe<&2, T.Bytes()>:
  N.Both.read(~I.X, ~I.X, x, a, n)

def dr(live: H.Live, mapped: Bool, f: Nat, x: X.P(), bs: T.Bytes()) -> Ne.MP():
  N.Both.drive(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)),
    ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, live, mapped, f, x, bs)

def session(n: Nat, p: X.P(), row: Ne.Row(), rs: Bytes(), qs: Bytes()) -> Ex.Run:
  Ex.session(~X.P(), ~rd, ~(l => m => f => x => bs => dr(l, m, f, x, bs)), n, 0n, p, row, rs, qs)

# the session after the step m of the pair
def after(n: Nat, m: Ne.MP(), rs: Bytes(), qs: Bytes()) -> Ex.Run:
  Ex.pulse(~X.P(), ~rd, m, rs, qs, p => row => rest => all => session(n, p, row, rest, all))

def Run.rs(r: Ho.Run) -> Bytes():
  match r:
    case Ho.Run{_, rs, _}: rs

def Run.fate(r: Ho.Run) -> Vs():
  match r:
    case Ho.Run{fate, _, _}: fate

# the requests so far, the first one first
def qs(r: Ho.Run) -> Bytes():
  Lo.reqs(r)

# How the pair ends
# -----------------

# what the loop gives when the pair ended with e after the requests qs
def ended(f: Ho.Fix, e: Oc.Outcome, +qs: Bytes()) -> Lo.Fin:
  match f:
    case Ho.Fix{_, x, i, all}:
      +o: Oc.Outcome = Ex.End.outcome(e, qs, x, i, all)
      Lo.Fin{o, Ex.End.sent(o, qs)}

# j steps are enough room for gg requests
def Room(+gg: Nat, +j: Nat) -> Data:
  {Nat.is_le(gg, Nat.mul(j, Go.Most())) == True{} : Bool}

# v is what the loop gives for the session r of n steps. j: the steps of the pair before them, and one
def Is(r: Ex.Run, +f: Ho.Fix, +v: Lo.Fin, +gg: Nat, +j: Nat, +n: Nat) -> Data:
  match r:
    case Ex.Run.end{+qs, +e}: {v == ended(f, e, qs) : Lo.Fin}
    case Ex.Run.short{+qs}: K.P2({v == Lo.Fin{Oc.Outcome.not_done{}, qs} : Lo.Fin}, Room(gg, Nat.add(1n+j, n)))
    case Ex.Run.other{}: Empty

# cut: the fuel ended before the step of the pair said its message
type Alt<-A: Data, -B: Data> is Data:
  Alt.cut{a: A}
  Alt.live{b: B}

def Cut(+v: Lo.Fin, +gg: Nat, +j: Nat, +qs: Bytes()) -> Data:
  K.P2({v == Lo.Fin{Oc.Outcome.not_done{}, qs} : Lo.Fin}, Room(gg, j))

def len(cs: Cs()) -> Nat:
  List.length(&2, N.Choice, cs)

# with at most m choices more and enough steps the session s is what the loop gives. X: what else holds then
def Ends(+f: Ho.Fix, +v: Lo.Fin, +gg: Nat, +j: Nat, +m: Nat, +qs: Bytes(), -s: Cs() -> Nat -> Ex.Run, -X: Data) -> Data:
  Alt<Cut(v, gg, j, qs), M.Ex(Cs(), cs => M.Ex(Nat, n => M.P3<{Nat.is_le(len(cs), m) == True{} : Bool}, Is(s(cs)(n), f, v, gg, j, n), X>))>

# the step of the pair when no choice is left
def last() -> Ne.Next():
  q => N.Both.say(~I.X, ~I.X, q, Nil{}, True{})

# the pair says the same when it has no choice more
def Flat(+y: Ne.Y) -> Data:
  {last()(Ne.both(y, Nil{})) == Ne.said(y, Nil{}) : Ne.MP()}

# the pair y speaks next
def Says(+f: Ho.Fix, +v: Lo.Fin, +gg: Nat, +j: Nat, +m: Nat, +y: Ne.Y, +rs: Bytes(), +qs: Bytes()) -> Data:
  Ends(f, v, gg, j, m, qs, cs => n => after(n, Ne.said(y, cs), rs, qs), Flat(y))

# a pair without an entry of the machines takes nobody
def NoTake(fate: Vs(), +ts: List<&2, N.Take>) -> Data:
  match fate:
    case Nil{}: {ts == Nil{} : List<&2, N.Take>}
    case Con{_, _}: Unit

def FlatT(+y: Ne.Y, +ts: List<&2, N.Take>) -> Data:
  {Ne.takes(ts, Ne.both(y, Nil{}), last()) == Ne.takes(ts, Ne.both(y, Nil{}), Ne.says()) : Ne.MP()}

def Taking(+f: Ho.Fix, +v: Lo.Fin, +gg: Nat, +m: Nat, +y: Ne.Y, +rs: Bytes(), +qs: Bytes(), +ts: List<&2, N.Take>) -> Data:
  Ends(f, v, gg, 2n, m, qs, cs => n => after(n, Ne.takes(ts, Ne.both(y, cs), Ne.says()), rs, qs), FlatT(y, ts))

# the pair y takes in some roles, and speaks
def Takes(+f: Ho.Fix, +v: Lo.Fin, +gg: Nat, +m: Nat, +r: Ho.Run, +y: Ne.Y) -> Data:
  M.Ex(List<&2, N.Take>, ts => K.P2(NoTake(Run.fate(r), ts), Taking(f, v, gg, m, y, Run.rs(r), qs(r), ts)))

def ends.as(+f: Ho.Fix, +v: Lo.Fin, +gg: Nat, +j: Nat, +m: Nat, +qs: Bytes(), -s: Cs() -> Nat -> Ex.Run, -u: Cs() -> Nat -> Ex.Run, -X: Data, -Z: Data, h: Ends(f, v, gg, j, m, qs, s, X),
  e: @+cs: Cs() -> @+n: Nat -> {u(cs)(n) == s(cs)(n) : Ex.Run}, z: X -> Z) -> Ends(f, v, gg, j, m, qs, u, Z):
  match h:
    case Alt.cut{c}: Alt.cut{c}
    case Alt.live{Tuple{+cs, Tuple{+n, M.P3{l, is0, x}}}}:
      Alt.live{Tuple{cs, Tuple{n, M.P3{l, (%Equal.sym(Ex.Run, u(cs)(n), s(cs)(n), e(cs)(n)) : Is(_, f, v, gg, j, n); is0), z(x)}}}}

def fate.none(fate: Vs()) -> NoTake(fate, Nil{}):
  match fate:
    case Nil{}: {==}
    case Con{_, _}: Unit{}

# the choice of a step without a take
def taking.none(+f: Ho.Fix, +v: Lo.Fin, +gg: Nat, +m: Nat, +y: Ne.Y, +rs: Bytes(), +qs: Bytes(), h: Says(f, v, gg, 2n, m, y, rs, qs)) -> Taking(f, v, gg, m, y, rs, qs, Nil{}):
  ends.as(f, v, gg, 2n, m, qs, cs => n => after(n, Ne.said(y, cs), rs, qs), cs => n => after(n, Ne.takes(Nil{}, Ne.both(y, cs), Ne.says()), rs, qs), Flat(y), FlatT(y, Nil{}), h,
    +cs => +n => Equal.cong(Ne.MP(), Ex.Run, z => after(n, z, rs, qs), N.Both.say(~I.X, ~I.X, Ne.both(y, cs), Nil{}, False{}), Ne.said(y, cs), Ne.say.is(y, cs)),
    e => Equal.trans(Ne.MP(), last()(Ne.both(y, Nil{})), Ne.said(y, Nil{}), Ne.says()(Ne.both(y, Nil{})), e, Equal.sym(Ne.MP(), Ne.says()(Ne.both(y, Nil{})), Ne.said(y, Nil{}), Ne.say.is(y, Nil{}))))

def takes.none(+f: Ho.Fix, +v: Lo.Fin, +gg: Nat, +m: Nat, +r: Ho.Run, +y: Ne.Y, h: Says(f, v, gg, 2n, m, y, Run.rs(r), qs(r))) -> Takes(f, v, gg, m, r, y):
  Tuple{Nil{}, Tuple{fate.none(Run.fate(r)), taking.none(f, v, gg, m, y, Run.rs(r), qs(r), h)}}

# The bounds
# ----------

def rslen(rs: Bytes()) -> Nat:
  List.length(&2, T.Bytes(), rs)

# how many choices the pair needs: none without an entry of the machines. e: one more
def Need(fate: Vs(), rs: Bytes(), e: Nat) -> Nat:
  match fate:
    case Nil{}: 0n
    case Con{_, more}: Nat.add(e, Nat.double(1n+Nat.add(List.length(&2, Bool, more), rslen(rs))))

def Needs(r: Ho.Run, e: Nat) -> Nat:
  match r:
    case Ho.Run{fate, rs, _}: Need(fate, rs, e)

# whether main does not run after the start of the pair y
def rests(+y: Ne.Y) -> Nat:
  Bool.pick(Nat, L.Side.runs(L.Link.side(Ne.link(Ne.started(y)), L.Who.one{})), 0n, 1n)

def NLe(+a: Nat, +b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def need.more(fate: Vs(), +rs: Bytes(), +a: Nat, +b: Nat, l: NLe(a, b)) -> NLe(Need(fate, rs, a), Need(fate, rs, b)):
  match fate:
    case Nil{}: {==}
    case Con{_, +more}:
      +x: Nat = Nat.double(1n+Nat.add(List.length(&2, Bool, more), rslen(rs)))
      %K.add.comm(x, a) : NLe(_, Nat.add(b, x))
      %K.add.comm(x, b) : NLe(Nat.add(x, a), _)
      K.le.mono(x, a, b, l)

def needs.more(r: Ho.Run, +a: Nat, +b: Nat, l: NLe(a, b)) -> NLe(Needs(r, a), Needs(r, b)):
  match r:
    case Ho.Run{+fate, +rs, _}: need.more(fate, rs, a, b, l)

def rests.one(+y: Ne.Y, b: Bool, e: {L.Side.runs(L.Link.side(Ne.link(Ne.started(y)), L.Who.one{})) == b : Bool}) -> NLe(rests(y), 1n):
  match b:
    case True{}: (%Equal.sym(Bool, L.Side.runs(L.Link.side(Ne.link(Ne.started(y)), L.Who.one{})), True{}, e) : NLe(Bool.pick(Nat, _, 0n, 1n), 1n); {==})
    case False{}: (%Equal.sym(Bool, L.Side.runs(L.Link.side(Ne.link(Ne.started(y)), L.Who.one{})), False{}, e) : NLe(Bool.pick(Nat, _, 0n, 1n), 1n); {==})

def room.up(+gg: Nat, +uu: Nat, +k: Nat, +j: Nat, w: Go.W(gg, uu, k), h: Room(k, j)) -> Room(gg, 1n+j):
  K.le.trans(gg, Nat.add(Go.Most(), k), Nat.add(Go.Most(), Nat.mul(j, Go.Most())), K.le.trans(gg, Nat.add(uu, gg), Nat.add(Go.Most(), k), K.le.right(uu, gg), w), K.le.mono(Go.Most(), k, Nat.mul(j, Go.Most()), h))

# A request to the user
# ---------------------

def body.if(b: Bool, +cs: T.Bytes(), +bs: T.Bytes(), h: {Bool.pick(Maybe<&2, T.Bytes()>, b, Some{cs}, None{}) == Some{bs} : Maybe<&2, T.Bytes()>}) -> {Some{cs} == Some{bs} : Maybe<&2, T.Bytes()>}:
  match b:
    case True{}: h
    case False{}: K.none.some(T.Bytes(), {Some{cs} == Some{bs} : Maybe<&2, T.Bytes()>}, bs, h)

def body.read(b: Maybe<&2, T.Bytes()>, +n: Nat, +bs: T.Bytes(), h: {Ro.Bytes.exact(b, n) == Some{bs} : Maybe<&2, T.Bytes()>}) -> {b == Some{bs} : Maybe<&2, T.Bytes()>}:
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

# THE STATEMENT for the fuel g: when both are at the same point, before they start roles, they give the same
def Sim(~Ctx: Data, ~F: Ctx -> Bytes() -> X.P() -> Type, +g: Nat) -> Type:
  @+f: Ho.Fix -> @+r: Ho.Run -> @+t: C.Table -> @+m: M.Mem() -> @+x: N.Heap<H.Range> -> @+a: Ho.Act -> @+b: Ho.Act -> @+y: Ne.Y -> @+c: Ctx ->
    Re.Rel(y, t, m, x, a, b) -> F(c)(Run.rs(r))(Ne.both(y, Nil{})) ->
    Says(f, Go.run(g, f, r, t, m, a, b, To.Top.say(Ne.link(y), x)), g, 1n, Needs(r, rests(y)), y, Run.rs(r), qs(r))

def Below(~Ctx: Data, ~F: Ctx -> Bytes() -> X.P() -> Type, +n: Nat) -> Type:
  @+g: Nat -> {Nat.is_lt(g, n) == True{} : Bool} -> Sim(~Ctx, ~F, g)

def lower(~Ctx: Data, ~F: Ctx -> Bytes() -> X.P() -> Type, +k: Nat, +n: Nat, +lt: {Nat.is_lt(k, n) == True{} : Bool}, below: Below(~Ctx, ~F, n)) -> Below(~Ctx, ~F, k):
  +g => lg => below(g)(K.lt.le.lt(g, k, n, lg, K.lt.weak(k, n, lt)))

# The next step, seen from this one
# ---------------------------------

def is.up(r: Ex.Run, +f: Ho.Fix, +v: Lo.Fin, +gg: Nat, +uu: Nat, +k: Nat, +n: Nat, w: Go.W(gg, uu, k), h: Is(r, f, v, k, 1n, n)) -> Is(r, f, v, gg, 2n, n):
  match r h:
    case Ex.Run.end{_, _} e: e
    case Ex.Run.short{_} Tuple{e, l}: Tuple{e, room.up(gg, uu, k, 2n+n, w, l)}
    case Ex.Run.other{} no: no

def later(+f: Ho.Fix, +v: Lo.Fin, +gg: Nat, +uu: Nat, +k: Nat, +m: Nat, +m2: Nat, +y: Ne.Y, +rs: Bytes(), +qs: Bytes(), w: Go.W(gg, uu, k), l: NLe(m, m2), h: Says(f, v, k, 1n, m, y, rs, qs)) -> Says(f, v, gg, 2n, m2, y, rs, qs):
  match h:
    case Alt.cut{Tuple{e, c}}: Alt.cut{Tuple{e, room.up(gg, uu, k, 1n, w, c)}}
    case Alt.live{Tuple{+cs, Tuple{+n, M.P3{le, is0, flat}}}}:
      Alt.live{Tuple{cs, Tuple{n, M.P3{K.le.trans(len(cs), m, m2, le, l), is.up(after(n, Ne.said(y, cs), rs, qs), f, v, gg, uu, k, n, w, is0), flat}}}}

# the pair after its start needs one choice more at most
def after.sim(~Ctx: Data, ~F: Ctx -> Bytes() -> X.P() -> Type, +k: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act, +y: Ne.Y, +c: Ctx, +e: Nat, +m2: Nat, l: NLe(rests(y), e), le: NLe(Needs(r, e), m2),
  sim: Sim(~Ctx, ~F, k), rel: Re.Rel(y, t, m, x, a, b), keeps: F(c)(Run.rs(r))(Ne.both(y, Nil{}))) ->
  Go.Goal(gg, uu, k, f, r, t, m, +v => Says(f, v, gg, 2n, m2, y, Run.rs(r), qs(r)), a, b, To.Top.say(Ne.link(y), x)):
  d => later(f, Go.run(k, f, r, t, m, a, b, To.Top.say(Ne.link(y), x)), gg, uu, k, Needs(r, rests(y)), m2, y, Run.rs(r), qs(r), d, K.le.trans(Needs(r, rests(y)), Needs(r, e), m2, needs.more(r, rests(y), e, l), le),
    sim(f)(r)(t)(m)(x)(a)(b)(y)(c)(rel)(keeps))

def zero.if(b: Bool, -G: Lo.Fin -> Data, -x: Lo.Fin, mk: {b == True{} : Bool} -> G(x)) -> Go.ZeroIf(b, G, x):
  match b:
    case True{}: mk({==})
    case False{}: Unit{}

# one step is enough room for the fuel that ends in it
def room.one(+gg: Nat, h: {Nat.is_le(gg, Go.Most()) == True{} : Bool}) -> Room(gg, 1n):
  h

def room.two(+gg: Nat, h: {Nat.is_le(gg, Go.Most()) == True{} : Bool}) -> Room(gg, 2n):
  K.le.trans(gg, Go.Most(), Nat.mul(2n, Go.Most()), h, {==})

# The request
# -----------

# what the pair y owes after it asked for bs
def Asked(+f: Ho.Fix, +v: Lo.Fin, +gg: Nat, +y: Ne.Y, +bs: T.Bytes(), +fate: Vs(), rs: Bytes(), +seen: Bytes()) -> Data:
  match rs:
    case Nil{}: Alt<Cut(v, gg, 1n, List.reverse(&2, T.Bytes(), seen)), {v == Lo.Fin{Oc.Outcome.yield{List.reverse(&2, T.Bytes(), Con{bs, seen})}, List.reverse(&2, T.Bytes(), Con{bs, seen})} : Lo.Fin}>
    case Con{+q, +rest}: Alt<Cut(v, gg, 1n, List.reverse(&2, T.Bytes(), seen)), Says(f, v, gg, 2n, Need(fate, rest, 1n), Ne.answered(y, q), rest, List.reverse(&2, T.Bytes(), Con{bs, seen}))>

def asked.zero(rs: Bytes(), +gg: Nat, +f: Ho.Fix, +y: Ne.Y, +bs: T.Bytes(), +fate: Vs(), +seen: Bytes()) -> Go.Zero(gg, v => Asked(f, v, gg, y, bs, fate, rs, seen), Ho.Run{fate, rs, seen}):
  match rs:
    case Nil{}: zero.if(Nat.is_le(gg, Go.Most()), v => Asked(f, v, gg, y, bs, fate, Nil{}, seen), Lo.Fin{Oc.Outcome.not_done{}, List.reverse(&2, T.Bytes(), seen)}, e => Alt.cut{Tuple{{==}, room.one(gg, e)}})
    case Con{+q, +rest}: zero.if(Nat.is_le(gg, Go.Most()), v => Asked(f, v, gg, y, bs, fate, Con{q, rest}, seen), Lo.Fin{Oc.Outcome.not_done{}, List.reverse(&2, T.Bytes(), seen)}, e => Alt.cut{Tuple{{==}, room.one(gg, e)}})

# the act after a response
def act.is(+t: C.Table, +q: T.Bytes(), +l: L.Link, +x: N.Heap<H.Range>, +j: U32, e: {He.Kept.n(H.Range, N.Heap.add(~H.Range, x, M.Issued.r(He.issued(t, q)))) == j : U32}) ->
  {To.Top.next(To.Top{To.At.asked{}, l, x}, H.Answer.region{M.Issued.r(He.issued(t, q))}) == To.Top.say(L.Link.says([Ro.Say.response{L.Body{j, Ro.size(q)}}], L.Link.next(l, Nil{})), He.Kept.h(H.Range, N.Heap.add(~H.Range, x, M.Issued.r(He.issued(t, q))))) : To.Act()}:
  +r: H.Range = M.Issued.r(He.issued(t, q))
  +k: N.Kept<H.Range> = N.Heap.add(~H.Range, x, r)
  %e : {To.Top.body(k, To.Size.of(r), l, b => Ro.Say.response{b}) == To.Top.say(L.Link.says([Ro.Say.response{L.Body{_, Ro.size(q)}}], L.Link.next(l, Nil{})), He.Kept.h(H.Range, k)) : To.Act()}
  %Hd.size.issued(t, q, Ro.size(q), {==}) : {To.Top.body(k, To.Size.of(r), l, b => Ro.Say.response{b}) == To.Top.say(L.Link.says([Ro.Say.response{L.Body{He.Kept.n(H.Range, k), _}}], L.Link.next(l, Nil{})), He.Kept.h(H.Range, k)) : To.Act()}
  kept.body(k, To.Size.of(r), l, b => Ro.Say.response{b})

# the run goes on with the response q
def more(~Ctx: Data, ~F: Ctx -> Bytes() -> X.P() -> Type, +k: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +c: Ctx, +q: T.Bytes(),
  sim: Sim(~Ctx, ~F, k), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b), keeps: F(c)(Run.rs(r))(Fa.heard(Ne.both(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{}), [Ro.Say.response{q}], 0n, Nil{})),
  h: K.P2(He.Same(He.Kept.h(H.Range, N.Heap.add(~H.Range, x, M.Issued.r(He.issued(t, q)))), He.Kept.h(T.Bytes(), N.Heap.add(~T.Bytes(), z, q)), M.Issued.t(He.issued(t, q)), M.held(m, t, q)),
    {He.Kept.n(H.Range, N.Heap.add(~H.Range, x, M.Issued.r(He.issued(t, q)))) == He.Kept.n(T.Bytes(), N.Heap.add(~T.Bytes(), z, q)) : U32})) ->
  Go.Goal(gg, uu, k, f, r, M.Issued.t(He.issued(t, q)), M.held(m, t, q), +v => Says(f, v, gg, 2n, Needs(r, 1n), Ne.answered(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, q), Run.rs(r), qs(r)), a, b, To.Top.next(To.Top{To.At.asked{}, l, x}, H.Answer.region{M.Issued.r(He.issued(t, q))})):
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
        Go.Goal(gg, uu, k, f, r, t2, m2, +v => Says(f, v, gg, 2n, Needs(r, 1n), Ne.answered(y, q), Run.rs(r), qs(r)), a, b, _)
      %Equal.sym(Ne.Y, Ne.answered(y, q), y2, w) : Go.Goal(gg, uu, k, f, r, t2, m2, +v => Says(f, v, gg, 2n, Needs(r, 1n), _, Run.rs(r), qs(r)), a, b, To.Top.say(l2, xk))
      after.sim(~Ctx, ~F, k, gg, uu, f, r, t2, m2, xk, a, b, y2, c, 1n, Needs(r, 1n), rests.one(y2, L.Side.runs(L.Link.side(Ne.link(Ne.started(y2)), L.Who.one{})), {==}), K.le.refl(Needs(r, 1n)), sim,
        Re.move(Ne.Y{ya, yb, l, He.Kept.h(T.Bytes(), zk), la, ra, lb, rb}, t2, m2, xk, a, b, l2, worded(l, L.Body{j, Ro.size(q)}, places), Re.Rels{same, one, two, places, main, lives}),
        (%w : F(c)(Run.rs(r))(Ne.both(_, Nil{})); %Ne.answered.is(y, q, Nil{}, Nil{}) : F(c)(Run.rs(r))(_); keeps))

# the user stops
def yields(n: Nat, +f: Ho.Fix, +fate: Vs(), +seen: Bytes(), +t: C.Table, +m: M.Mem(), +a: Ho.Act, +b: Ho.Act) ->
  {Go.run(n, f, Ho.Run{fate, Nil{}, seen}, t, m, a, b, H.Action.done{H.Answer.yield{}}) == Lo.Fin{Oc.Outcome.yield{List.reverse(&2, T.Bytes(), seen)}, List.reverse(&2, T.Bytes(), seen)} : Lo.Fin}:
  match f:
    case Ho.Fix{+roles, +y, +i, +all}:
      +h: Ho.Host() = Ho.host(Ho.Fix{roles, y, i, all}, Ho.Run{fate, Nil{}, seen}, t, m, a, b)
      %Equal.sym(Ho.Res(), Lo.looped(n, h, H.Action.done{H.Answer.yield{}}), H.Response{h, H.Answer.yield{}}, Lo.done(n, h, H.Answer.yield{})) :
        {Lo.Fin.of(_) == Lo.Fin{Oc.Outcome.yield{List.reverse(&2, T.Bytes(), seen)}, List.reverse(&2, T.Bytes(), seen)} : Lo.Fin}
      {==}

def ask.if(~Ctx: Data, ~F: Ctx -> Bytes() -> X.P() -> Type, rs: Bytes(), +n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +fate: Vs(), +seen: Bytes(), +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +c: Ctx, +es: List<&2, Ro.Entry>, +ns: List<&2, Ro.Note>, +sp: Ro.Spot, +g: H.Range, +bs: T.Bytes(),
  below: Below(~Ctx, ~F, n), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b), next: Fa.Told.next(F(c), Ne.both(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{}), Some{Ro.Tell{es, ns, Ro.Last.ask{sp}}}, rs),
  +has: M.Has(C.Table.live(t), m, g, bs)) ->
  Go.Goal(gg, 1n+uu, n, f, Ho.Run{fate, rs, seen}, t, m, +v => Asked(f, v, gg, Ne.Y{ya, yb, l, z, la, ra, lb, rb}, bs, fate, rs, seen), a, b, H.Action.send{To.Top{To.At.asked{}, l, x}, H.Request.ask{g}}):
  match rs:
    case Nil{}:
      +y: Ne.Y = Ne.Y{ya, yb, l, z, la, ra, lb, rb}
      d => Go.one(n, gg, uu, f, Ho.Run{fate, Nil{}, seen}, t, m, a, b, To.Top{To.At.asked{}, l, x}, H.Request.ask{g}, Ho.Run{fate, Nil{}, Con{bs, seen}}, t, m, a, b, H.Answer.yield{}, +v => Asked(f, v, gg, y, bs, fate, Nil{}, seen),
        asked.zero(Nil{}, gg, f, y, bs, fate, seen), Lo.ask.none(f, fate, seen, t, m, a, b, g, bs, has), Unit{}, d, +k => lt => dk => Alt.live{yields(k, f, fate, Con{bs, seen}, t, m, a, b)})
    case Con{+q, +rest}:
      +y: Ne.Y = Ne.Y{ya, yb, l, z, la, ra, lb, rb}
      d => Go.one(n, gg, uu, f, Ho.Run{fate, Con{q, rest}, seen}, t, m, a, b, To.Top{To.At.asked{}, l, x}, H.Request.ask{g}, Ho.Run{fate, rest, Con{bs, seen}}, M.Issued.t(He.issued(t, q)), M.held(m, t, q), a, b, H.Answer.region{M.Issued.r(He.issued(t, q))},
        +v => Asked(f, v, gg, y, bs, fate, Con{q, rest}, seen), asked.zero(Con{q, rest}, gg, f, y, bs, fate, seen), Lo.ask.more(f, fate, q, rest, seen, t, m, a, b, g, bs, has), Unit{}, d,
        +k => lt => dk => Alt.live{more(~Ctx, ~F, k, gg, uu, f, Ho.Run{fate, rest, Con{bs, seen}}, t, m, x, a, b, ya, yb, l, z, la, ra, lb, rb, c, q, below(k)(lt), rel, next(0n)(Nil{}), He.add(x, z, t, m, q, Go.rel.same(ya, yb, l, z, la, ra, lb, rb, t, m, x, a, b, rel)))(dk)})

def use.F(c: Unit) -> Bytes() -> X.P() -> Type:
  rs => p => Empty

def use.ask.if(rs: Bytes(), +n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +fate: Vs(), +seen: Bytes(), +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act, +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +es: List<&2, Ro.Entry>, +ns: List<&2, Ro.Note>, +sp: Ro.Spot, +g: H.Range, +bs: T.Bytes(), below: Below(~Unit, ~use.F, n), +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b), next: Fa.Told.next(use.F(Unit{}), Ne.both(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{}), Some{Ro.Tell{es, ns, Ro.Last.ask{sp}}}, rs), +has: M.Has(C.Table.live(t), m, g, bs)) ->
  Go.Goal(gg, 1n+uu, n, f, Ho.Run{fate, rs, seen}, t, m, +v => Asked(f, v, gg, Ne.Y{ya, yb, l, z, la, ra, lb, rb}, bs, fate, rs, seen), a, b, H.Action.send{To.Top{To.At.asked{}, l, x}, H.Request.ask{g}}):
  ask.if(~Unit, ~use.F, rs, n, gg, uu, f, fate, seen, t, m, x, a, b, ya, yb, l, z, la, ra, lb, rb, Unit{}, es, ns, sp, g, bs, below, rel, next, has)
