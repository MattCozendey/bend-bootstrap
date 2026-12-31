# What the outside said is right for the link
# ===========================================
#
# LAW says, by induction on the row: each command that the talk hears, the link takes in.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/target.bend as T
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./opens.bend as Op
import ./supply.bend as Su
import ./atoms.bend as At
import ./tables.bend as Tb
import ./traces.bend as Tc
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./stops.bend as St
import ./release_run.bend as Rn
import ./blocks.bend as Bl
import ./tokens.bend as Tk
import ./talks.bend as Ta
import ./talk_steps.bend as Ts
import ./talk_says.bend as Sa
import ./rows.bend as R
import ./row_start.bend as Rw
import ./row_cut.bend as Rc
import ./line.bend as Ln
import ./arrive.bend as Ar
import ./block_link.bend as Bk
import ./wide.bend as Wi
import ./born.bend as Bn
import ./aside.bend as As
import ./room.bend as Rm
import ./rekey.bend as Rk
import ./says_law.bend as Sl
import ./step.bend as Sp
import ../../../../Shared/proofs/tree.bend as Tp
import ./lag.bend as La
import ./lag_key.bend as Lk
import ./unkey.bend as Uk
import ./says_block.bend as Sb
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/taut.bend as Tt
import ../../partner.bend as Pa
import ./keys.bend as Ks
import ./gets.bend as Ge
import ./direct.bend as Dc
import ./sees.bend as Se
import ./sees_value.bend as Sv
import ./talk_value.bend as Tv
import ./talk_over.bend as To
import ./talk_rows.bend as Rt
import ./free.bend as Fr
import ./close.bend as Cs
import ./over.bend as Ov
import ./ends.bend as Es
import ./ended.bend as Ed
import ./evict.bend as Ec
import ./says_evict.bend as Sv0
import ./call_over.bend as Co
import ./rest_use.bend as Us
import ./call_token.bend as Ct
import ./opens.bend as Os
import ./says_over.bend as So0
import ./firm.bend as Fm
import ./serve.bend as Se0
import ./new_call.bend as Nc
import ./says_submit.bend as Sm
import ./says_call.bend as Sc
import ./word.bend as Wo
import ../../../../Shared/proofs/lin.bend as Li
import ./says_word.bend as Wd
import ./says_main.bend as Mn
import ./lose.bend as Lo2
import ../../nest.bend as Ne
import ./says_blocks.bend as Bs
import ./says_cancel.bend as Sx
import ./says_one.bend as On
import ./says_two.bend as Tw
import ./release_rest.bend as Rr
import ./alike.bend as Al
import ./look.bend as Lk0

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# What each command keeps
# -----------------------

def Roles.main(q: Sl.Roles) -> Bool:
  match q:
    case Sl.Roles{m, _, _, _, _, _}:
      m

def Roles.asks(q: Sl.Roles) -> Bool:
  match q:
    case Sl.Roles{_, _, _, Tc.CalmSide{_, _, w, _, _, _, r, _}, _, _}:
      I.is_user(w) && Bool.not(r)

def asks(l: L.Link) -> Bool:
  Roles.asks(Sl.roles(l))

def asks.is(l: L.Link) -> {asks(l) == I.is_user(L.Side.wait(L.Link.side(l, L.Who.one{}))) && Bool.not(L.Side.runs(L.Link.side(l, L.Who.one{}))) : Bool}:
  match l:
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _, _}:
      {==}

# whether the pair is main, and what main waits for
def Held(+l: L.Link, +main: Bool, +a: Ro.Talk) -> Data:
  K.P2({main == L.Link.main(l) : Bool}, Mn.Asks(l, a))

def held.then(+l: L.Link, +m: L.Link, +main: Bool, +a: Ro.Talk, +e: {Sl.roles(m) == Sl.roles(l) : Sl.Roles}, h: Held(l, main, a)) -> Held(m, main, a):
  match h:
    case Tuple{x, y}:
      Tuple{Equal.trans(Bool, main, L.Link.main(l), L.Link.main(m), x, Equal.sym(Bool, L.Link.main(m), L.Link.main(l), Equal.cong(Sl.Roles, Bool, z => Roles.main(z), Sl.roles(m), Sl.roles(l), e))),
        (%asks.is(m) : So(Tt.so(_, I.Wait.is_asking(W.wait(a)))); %Equal.sym(Sl.Roles, Sl.roles(m), Sl.roles(l), e) : So(Tt.so(Roles.asks(_), I.Wait.is_asking(W.wait(a))));
          %Equal.sym(Bool, asks(l), I.is_user(L.Side.wait(L.Link.side(l, L.Who.one{}))) && Bool.not(L.Side.runs(L.Link.side(l, L.Who.one{}))), asks.is(l)) : So(Tt.so(_, I.Wait.is_asking(W.wait(a)))); y)}

def beside.roles(-d: I.Items(), -l: L.Link, -e: I.Items(), -m: L.Link, h: Sl.Beside(d, l, e, m)) -> {Sl.roles(m) == Sl.roles(l) : Sl.Roles}:
  match h:
    case Tuple{x, _}:
      x

# The row so far
# --------------

def Puts() -> Data:
  List<&2, Ro.Say<L.Body>>

# u: the talk after the row. l0: the link before it
def SaysTo(+y: R.Fix, +a: Ro.Talk, +u: Ro.Talk, +l0: L.Link, x: On.Said()) -> Type:
  match x:
    case Ne.Says{Ne.Heap{+names, +b}, +ss}:
      Sp.To(y, a, u, L.Link.says(ss, l0), names, b)

def says.beside(x: On.Said(), +y: R.Fix, +a: Ro.Talk, +u1: Ro.Talk, +l1: L.Link, +n1: L.Supply, +b1: L.Dict(T.Bytes()), +d1: I.Items(), +h1: I.Ranks(), +o1: I.Ranks(), +u: Ro.Talk, +l0: L.Link, +w: Sl.Beside(R.Fix.d(y), R.Fix.l0(y), d1, l1),
  z: SaysTo(Sp.moved(y, u1, l1, n1, b1, d1, h1, o1), a, u, l0, x)) -> SaysTo(y, a, u, l0, x):
  match x:
    case Ne.Says{Ne.Heap{+names, +b}, +ss}:
      Bs.to.beside(y, a, u1, l1, n1, b1, d1, h1, o1, u, L.Link.says(ss, l0), names, b, w, z)

# a command after those of rev
def tail(x: On.Said(), rev: Puts()) -> On.Said():
  match x:
    case Ne.Says{h, ss}:
      Ne.Says{h, List.append(&2, Ro.Say<L.Body>, ss, rev)}

def by.tail(x: Ne.Slices<T.Bytes()>, -rev: Puts(), -f: List<&2, Ro.Slice<L.Body>> -> Ro.Say<L.Body>) -> {Ne.Says.by(T.Bytes(), x, rev, f) == tail(Ne.Says.by(T.Bytes(), x, Nil{}, f), rev) : On.Said()}:
  match x:
    case Ne.Slices{_, _}:
      {==}

def name.tail(s: Ro.Say<T.Bytes()>, +names: L.Supply, +b: L.Dict(T.Bytes()), +rev: Puts()) -> {Ne.Say.name(~T.Bytes(), ~Ro.size, s, Ne.Says{Ne.Heap{names, b}, rev}) == tail(On.named(s, names, b), rev) : On.Said()}:
  match s:
    case Ro.Say.begin{_}:
      {==}
    case Ro.Say.response{_}:
      {==}
    case Ro.Say.submit{+c, Ro.Handle{+root, +ss}}:
      by.tail(Tw.named(ss, names, b), rev, xs => Ro.Say.submit{c, Ro.Handle{root, xs}})
    case Ro.Say.value{+c, Ro.Handle{+root, +ss}}:
      by.tail(Tw.named(ss, names, b), rev, xs => Ro.Say.value{c, Ro.Handle{root, xs}})
    case Ro.Say.cancel{_}:
      {==}
    case Ro.Say.local{_}:
      {==}
    case Ro.Say.evict{_}:
      {==}
    case Ro.Say.welcome{_}:
      {==}

def says.last(ss: Puts(), +l: L.Link, +s: Ro.Say<L.Body>) -> {L.Link.says(List.append(&2, Ro.Say<L.Body>, ss, [s]), l) == L.Link.say(s, L.Link.says(ss, l)) : L.Link}:
  match ss:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      says.last(r, L.Link.say(x, l), s)

def reverse.more(+s: Ro.Say<L.Body>, +rev: Puts()) -> {List.reverse(&2, Ro.Say<L.Body>, Con{s, rev}) == List.append(&2, Ro.Say<L.Body>, List.reverse(&2, Ro.Say<L.Body>, rev), [s]) : Puts()}:
  Equal.sym(Puts(), List.append(&2, Ro.Say<L.Body>, List.reverse(&2, Ro.Say<L.Body>, rev), [s]), List.reverse(&2, Ro.Say<L.Body>, Con{s, rev}), K.rev.app(Ro.Say<L.Body>, rev, Nil{}, [s]))

def So.far(rev: Puts(), +l0: L.Link, -l: L.Link) -> Data:
  {L.Link.says(List.reverse(&2, Ro.Say<L.Body>, rev), l0) == l : L.Link}

def far.next(+rev: Puts(), +s: Ro.Say<L.Body>, +l0: L.Link, +l: L.Link, e: So.far(rev, l0, l)) -> So.far(Con{s, rev}, l0, L.Link.say(s, l)):
  %Equal.sym(Puts(), List.reverse(&2, Ro.Say<L.Body>, Con{s, rev}), List.append(&2, Ro.Say<L.Body>, List.reverse(&2, Ro.Say<L.Body>, rev), [s]), reverse.more(s, rev)) : {L.Link.says(_, l0) == L.Link.say(s, l) : L.Link}
  Equal.trans(L.Link, L.Link.says(List.append(&2, Ro.Say<L.Body>, List.reverse(&2, Ro.Say<L.Body>, rev), [s]), l0), L.Link.say(s, L.Link.says(List.reverse(&2, Ro.Say<L.Body>, rev), l0)), L.Link.say(s, l), says.last(List.reverse(&2, Ro.Say<L.Body>, rev), l0, s),
    Equal.cong(L.Link, L.Link, z => L.Link.say(s, z), L.Link.says(List.reverse(&2, Ro.Say<L.Body>, rev), l0), l, e))

# The end of the row
# ------------------

def Quieted(m: Maybe<&2, Ro.Heard>, +y: R.Fix, +a: Ro.Talk) -> Type:
  match m:
    case Some{Ro.Heard{+u, _}}:
      Sp.To(y, a, u, R.Fix.l0(y), R.Fix.names(y), R.Fix.b(y))
    case None{}:
      Unit

def ready.any(z: Bool, +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +ts: List<&2, U32>, +open: Ro.Table(Ro.Open), +work: Ro.Table(Pa.Offer), +rest: List<&2, T.Bytes()>, +asked: List<&2, T.Bytes()>, +r: Ro.Run, +main: Bool, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk,
  y: Sp.Here(As.at(r, main, Ro.Talk{got, sent, lent, Ro.Wait.any{ts}, open, work, rest, asked}, l, d, g, h, o, ns, names, b), a)) ->
  Quieted(Bool.pick(Maybe<&2, Ro.Heard>, z, Some{Ro.Heard{Ro.Talk{got, sent, lent, Ro.Wait.none{}, open, work, rest, asked}, Nil{}}}, None{}), As.at(r, main, Ro.Talk{got, sent, lent, Ro.Wait.any{ts}, open, work, rest, asked}, l, d, g, h, o, ns, names, b), a):
  match z y:
    case True{} Tuple{tk, Tuple{Tuple{+f, Tuple{+hb, Tuple{+hp, Tuple{Tuple{+ht, +hu}, +ha}}}}, Tuple{Tuple{w1, w2}, ws}}}:
      Tuple{d, Tuple{h, Tuple{o, Tuple{Tuple{tk, Tuple{Tuple{f, Tuple{hb, Tuple{hp, Tuple{Tuple{ht, hu}, ha}}}}, Tuple{Tuple{w1, w2}, ws}}}, As.beside.self(d, l)}}}}
    case False{} _:
      Unit{}

def ready(t: Ro.Talk, +r: Ro.Run, +main: Bool, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, y: Sp.Here(As.at(r, main, t, l, d, g, h, o, ns, names, b), a)) -> Quieted(Ro.Talk.ready(t), As.at(r, main, t, l, d, g, h, o, ns, names, b), a):
  match t:
    case Ro.Talk{+got, +sent, +lent, Ro.Wait.none{}, +open, +work, +rest, +asked}:
      Bs.to.self(As.at(r, main, Ro.Talk{got, sent, lent, Ro.Wait.none{}, open, work, rest, asked}, l, d, g, h, o, ns, names, b), a, y)
    case Ro.Talk{+got, +sent, +lent, Ro.Wait.any{+ts}, +open, +work, +rest, +asked}:
      ready.any(Bool.not(Ro.Opens.have_all(ts, open)), got, sent, lent, ts, open, work, rest, asked, r, main, l, d, g, h, o, ns, names, b, a, y)
    case Ro.Talk{+got, +sent, +lent, Ro.Wait.begin{}, +open, +work, +rest, +asked}:
      Unit{}
    case Ro.Talk{+got, +sent, +lent, Ro.Wait.response{}, +open, +work, +rest, +asked}:
      Unit{}

# The induction
# -------------

def Rest(+rest: Sl.Row(), +r: Ro.Run, +main: Bool, +g: I.Ranks(), +ns: Bo.Names, +a: Ro.Talk, +l0: L.Link) -> Type:
  @+rev: Puts() -> @+t: Ro.Talk -> @+l: L.Link -> @+d: I.Items() -> @+h: I.Ranks() -> @+o: I.Ranks() -> @+names: L.Supply -> @+b: L.Dict(T.Bytes()) -> @+u: Ro.Talk -> @+cs: Ln.Claims() ->
    So.far(rev, l0, l) -> Held(l, main, a) -> Sl.Room(rest, Ne.Heap{names, b}, l) -> {Ro.Says.hear(rest, main, ns, t) == Some{Ro.Heard{u, cs}} : Maybe<&2, Ro.Heard>} -> Ro.Claims.hold(r, cs) -> Sp.Here(As.at(r, main, t, l, d, g, h, o, ns, names, b), a) ->
    SaysTo(As.at(r, main, t, l, d, g, h, o, ns, names, b), a, u, l0, Ne.Says.name(~T.Bytes(), ~Ro.size, rest, Ne.Says{Ne.Heap{names, b}, rev}))

def next.to(+x: On.Said(), +y: R.Fix, +a: Ro.Talk, +u1: Ro.Talk, +l1: L.Link, +n1: L.Supply, +b1: L.Dict(T.Bytes()), +u: Ro.Talk, +l0: L.Link, s: Sp.To(y, a, u1, l1, n1, b1),
  f: @+d1: I.Items() -> @+h1: I.Ranks() -> @+o1: I.Ranks() -> {Sl.roles(l1) == Sl.roles(R.Fix.l0(y)) : Sl.Roles} -> Sp.Here(Sp.moved(y, u1, l1, n1, b1, d1, h1, o1), a) -> SaysTo(Sp.moved(y, u1, l1, n1, b1, d1, h1, o1), a, u, l0, x)) -> SaysTo(y, a, u, l0, x):
  match s:
    case Tuple{+d1, Tuple{+h1, Tuple{+o1, Tuple{z, +w}}}}:
      says.beside(x, y, a, u1, l1, n1, b1, d1, h1, o1, u, l0, w, f(d1)(h1)(o1)(beside.roles(R.Fix.d(y), R.Fix.l0(y), d1, l1, w))(z))

# x: the command with its names
def next(x: On.Said(), +rest: Sl.Row(), +rev: Puts(), +l0: L.Link, +r: Ro.Run, +main: Bool, +t: Ro.Talk, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +u1: Ro.Talk, +u: Ro.Talk, +cs: Ln.Claims(), +el: So.far(rev, l0, l), +hh: Held(l, main, a), room: Sl.Room(rest, Sl.heap.of(x), Sl.said(x, l)), eh: {Ro.Says.hear(rest, main, ns, u1) == Some{Ro.Heard{u, cs}} : Maybe<&2, Ro.Heard>}, hc: Ro.Claims.hold(r, cs),
  ih: Rest(rest, r, main, g, ns, a, l0), s: On.StepTo(As.at(r, main, t, l, d, g, h, o, ns, names, b), a, u1, l, x)) -> SaysTo(As.at(r, main, t, l, d, g, h, o, ns, names, b), a, u, l0, Ne.Says.name(~T.Bytes(), ~Ro.size, rest, tail(x, rev))):
  match x:
    case Ne.Says{Ne.Heap{+n1, +b1}, Con{+s1, Nil{}}}:
      +l1 = {L.Link.say(s1, l) : L.Link}
      next.to(Ne.Says.name(~T.Bytes(), ~Ro.size, rest, Ne.Says{Ne.Heap{n1, b1}, Con{s1, rev}}), As.at(r, main, t, l, d, g, h, o, ns, names, b), a, u1, l1, n1, b1, u, l0, s,
        +d1 => +h1 => +o1 => w => z => ih(Con{s1, rev})(u1)(l1)(d1)(h1)(o1)(n1)(b1)(u)(cs)(far.next(rev, s1, l0, l, el))(held.then(l, l1, main, a, w, hh))(room)(eh)(hc)(z))
    case Ne.Says{+hp, Nil{}}:
      Empty.absurd(SaysTo(As.at(r, main, t, l, d, g, h, o, ns, names, b), a, u, l0, Ne.Says.name(~T.Bytes(), ~Ro.size, rest, tail(Ne.Says{hp, Nil{}}, rev))), s)
    case Ne.Says{+hp, Con{+s1, Con{+s2, +ss}}}:
      Empty.absurd(SaysTo(As.at(r, main, t, l, d, g, h, o, ns, names, b), a, u, l0, Ne.Says.name(~T.Bytes(), ~Ro.size, rest, tail(Ne.Says{hp, Con{s1, Con{s2, ss}}}, rev))), s)

def hold.more(+r: Ro.Run, +c: Ro.Claim, +rest: Ln.Claims(), +ds: Ln.Claims(), x: Ro.Claim.holds(r, c), p: (Ro.Claims.hold(r, rest) & Ro.Claims.hold(r, ds))) -> (Ro.Claims.hold(r, Con{c, rest}) & Ro.Claims.hold(r, ds)):
  match p:
    case Tuple{y, z}:
      Tuple{Tuple{x, y}, z}

def hold.split(+r: Ro.Run, cs: Ln.Claims(), +ds: Ln.Claims(), h: Ro.Claims.hold(r, List.append(&2, Ro.Claim, cs, ds))) -> (Ro.Claims.hold(r, cs) & Ro.Claims.hold(r, ds)):
  match cs h:
    case Nil{} h:
      Tuple{Unit{}, h}
    case Con{+c, +rest} Tuple{x, y}:
      hold.more(r, c, rest, ds, x, hold.split(r, rest, ds, y))

def Heard.t(h: Ro.Heard) -> Ro.Talk:
  match h:
    case Ro.Heard{t, _}:
      t

def Heard.cs(h: Ro.Heard) -> Ln.Claims():
  match h:
    case Ro.Heard{_, cs}:
      cs

def both(-A: Type, -B: Type, -G: Type, p: (A & B), f: A -> B -> G) -> G:
  match p:
    case Tuple{x, y}:
      f(x)(y)

# n: what the talk hears of the others
def others(n: Maybe<&2, Ro.Heard>, +x: On.Said(), +rest: Sl.Row(), +rev: Puts(), +l0: L.Link, +r: Ro.Run, +main: Bool, +t: Ro.Talk, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +u1: Ro.Talk, +c1: Ln.Claims(), +u: Ro.Talk, +cs: Ln.Claims(), +en: {Ro.Says.hear(rest, main, ns, u1) == n : Maybe<&2, Ro.Heard>}, e: {Ro.Heard.also(c1, n) == Some{Ro.Heard{u, cs}} : Maybe<&2, Ro.Heard>},
  +el: So.far(rev, l0, l), +hh: Held(l, main, a), room: Sl.Room(rest, Sl.heap.of(x), Sl.said(x, l)), hc: Ro.Claims.hold(r, cs), ih: Rest(rest, r, main, g, ns, a, l0), s: Ro.Claims.hold(r, c1) -> On.StepTo(As.at(r, main, t, l, d, g, h, o, ns, names, b), a, u1, l, x)) -> SaysTo(As.at(r, main, t, l, d, g, h, o, ns, names, b), a, u, l0, Ne.Says.name(~T.Bytes(), ~Ro.size, rest, tail(x, rev))):
  match n:
    case Some{Ro.Heard{+u2, +c2}}:
      +c3 = {List.append(&2, Ro.Claim, c1, c2) : Ln.Claims()}
      +ei = {K.some.inj(Ro.Heard, Ro.Heard{u2, c3}, Ro.Heard{u, cs}, e) : {Ro.Heard{u2, c3} == Ro.Heard{u, cs} : Ro.Heard}}
      +eu = {Equal.cong(Ro.Heard, Ro.Talk, z => Heard.t(z), Ro.Heard{u2, c3}, Ro.Heard{u, cs}, ei) : {u2 == u : Ro.Talk}}
      +ec = {Equal.cong(Ro.Heard, Ln.Claims(), z => Heard.cs(z), Ro.Heard{u2, c3}, Ro.Heard{u, cs}, ei) : {c3 == cs : Ln.Claims()}}
      both(Ro.Claims.hold(r, c1), Ro.Claims.hold(r, c2), SaysTo(As.at(r, main, t, l, d, g, h, o, ns, names, b), a, u, l0, Ne.Says.name(~T.Bytes(), ~Ro.size, rest, tail(x, rev))), hold.split(r, c1, c2, (%Equal.sym(Ln.Claims(), c3, cs, ec) : Ro.Claims.hold(r, _); hc)),
        k1 => k2 => next(x, rest, rev, l0, r, main, t, l, d, g, h, o, ns, names, b, a, u1, u, c2, el, hh, room, (%eu : {Ro.Says.hear(rest, main, ns, u1) == Some{Ro.Heard{_, c2}} : Maybe<&2, Ro.Heard>}; en), k2, ih, s(k1)))
    case None{}:
      K.none.some(Ro.Heard, SaysTo(As.at(r, main, t, l, d, g, h, o, ns, names, b), a, u, l0, Ne.Says.name(~T.Bytes(), ~Ro.size, rest, tail(x, rev))), Ro.Heard{u, cs}, e)

# m: what the talk hears of the command
def first(m: Maybe<&2, Ro.Heard>, +x: On.Said(), +rest: Sl.Row(), +rev: Puts(), +l0: L.Link, +r: Ro.Run, +main: Bool, +t: Ro.Talk, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +u: Ro.Talk, +cs: Ln.Claims(), e: {Ro.Heard.next(m, v => Ro.Says.hear(rest, main, ns, v)) == Some{Ro.Heard{u, cs}} : Maybe<&2, Ro.Heard>},
  +el: So.far(rev, l0, l), +hh: Held(l, main, a), room: Sl.Room(rest, Sl.heap.of(x), Sl.said(x, l)), hc: Ro.Claims.hold(r, cs), ih: Rest(rest, r, main, g, ns, a, l0), s: On.HeardTo(As.at(r, main, t, l, d, g, h, o, ns, names, b), a, l, x, m)) -> SaysTo(As.at(r, main, t, l, d, g, h, o, ns, names, b), a, u, l0, Ne.Says.name(~T.Bytes(), ~Ro.size, rest, tail(x, rev))):
  match m:
    case Some{Ro.Heard{+u1, +c1}}:
      others(Ro.Says.hear(rest, main, ns, u1), x, rest, rev, l0, r, main, t, l, d, g, h, o, ns, names, b, a, u1, c1, u, cs, {==}, e, el, hh, room, hc, ih, s)
    case None{}:
      K.none.some(Ro.Heard, SaysTo(As.at(r, main, t, l, d, g, h, o, ns, names, b), a, u, l0, Ne.Says.name(~T.Bytes(), ~Ro.size, rest, tail(x, rev))), Ro.Heard{u, cs}, e)

def quieted.at(m: Maybe<&2, Ro.Heard>, +y: R.Fix, +a: Ro.Talk, +u: Ro.Talk, +cs: Ln.Claims(), e: {m == Some{Ro.Heard{u, cs}} : Maybe<&2, Ro.Heard>}, q: Quieted(m, y, a)) -> Sp.To(y, a, u, R.Fix.l0(y), R.Fix.names(y), R.Fix.b(y)):
  match m:
    case Some{Ro.Heard{+v, +c}}:
      %Equal.cong(Ro.Heard, Ro.Talk, z => Heard.t(z), Ro.Heard{v, c}, Ro.Heard{u, cs}, K.some.inj(Ro.Heard, Ro.Heard{v, c}, Ro.Heard{u, cs}, e)) : Sp.To(y, a, _, R.Fix.l0(y), R.Fix.names(y), R.Fix.b(y))
      q
    case None{}:
      K.none.some(Ro.Heard, Sp.To(y, a, u, R.Fix.l0(y), R.Fix.names(y), R.Fix.b(y)), Ro.Heard{u, cs}, e)

# LAW: the row ss after the commands of rev
def says(ss: Sl.Row(), +r: Ro.Run, +main: Bool, +g: I.Ranks(), +ns: Bo.Names, +a: Ro.Talk, +l0: L.Link, +rev: Puts(), +t: Ro.Talk, +l: L.Link, +d: I.Items(), +h: I.Ranks(), +o: I.Ranks(), +names: L.Supply, +b: L.Dict(T.Bytes()), +u: Ro.Talk, +cs: Ln.Claims(),
  +el: So.far(rev, l0, l), +hh: Held(l, main, a), room: Sl.Room(ss, Ne.Heap{names, b}, l), e: {Ro.Says.hear(ss, main, ns, t) == Some{Ro.Heard{u, cs}} : Maybe<&2, Ro.Heard>}, hc: Ro.Claims.hold(r, cs), y: Sp.Here(As.at(r, main, t, l, d, g, h, o, ns, names, b), a)) ->
  SaysTo(As.at(r, main, t, l, d, g, h, o, ns, names, b), a, u, l0, Ne.Says.name(~T.Bytes(), ~Ro.size, ss, Ne.Says{Ne.Heap{names, b}, rev})):
  match ss room:
    case Nil{} _:
      %Equal.sym(L.Link, L.Link.says(List.reverse(&2, Ro.Say<L.Body>, rev), l0), l, el) : Sp.To(As.at(r, main, t, l, d, g, h, o, ns, names, b), a, u, _, names, b)
      quieted.at(Ro.Talk.ready(t), As.at(r, main, t, l, d, g, h, o, ns, names, b), a, u, cs, e, ready(t, r, main, l, d, g, h, o, ns, names, b, a, y))
    case Con{+s, +rest} Tuple{q, room2}:
      +x = {On.named(s, names, b) : On.Said()}
      %Equal.sym(On.Said(), Ne.Say.name(~T.Bytes(), ~Ro.size, s, Ne.Says{Ne.Heap{names, b}, rev}), tail(x, rev), name.tail(s, names, b, rev)) : SaysTo(As.at(r, main, t, l, d, g, h, o, ns, names, b), a, u, l0, Ne.Says.name(~T.Bytes(), ~Ro.size, rest, _))
      first(Ro.Say.hear(s, main, ns, t), x, rest, rev, l0, r, main, t, l, d, g, h, o, ns, names, b, a, u, cs, e, el, hh, room2, hc,
        +rev1 => +t1 => +l1 => +d1 => +h1 => +o1 => +n1 => +b1 => +u1 => +c1 => e1 => e2 => e3 => e4 => e5 => e6 => says(rest, r, main, g, ns, a, l0, rev1, t1, l1, d1, h1, o1, n1, b1, u1, c1, e1, e2, e3, e4, e5, e6),
        Tw.one(s, main, t, r, l, d, g, h, o, ns, names, b, a, q, K.p2.fst({main == L.Link.main(l) : Bool}, Mn.Asks(l, a), hh), K.p2.snd({main == L.Link.main(l) : Bool}, Mn.Asks(l, a), hh), y))
