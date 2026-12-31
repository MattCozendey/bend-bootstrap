# The pair goes on: main runs, or its message says what it waits for
# ==================================================================
#
# Told.goes_on of top_facts.bend for a pair that is known (top_take.bend) and whose outside is only the user (top_home.bend). FACT goes.
# It needs one thing of the state that Good of pair_parts.bend does not say yet: Sight.law.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../shared/target.bend as T
import ../../shared/reach.bend as Rc
import ../Model/host.bend as H
import ../instances.bend as I
import ../body.bend as B
import ../role.bend as Ro
import ../link.bend as L
import ../nest.bend as N
import ./top_text.bend as X
import ./top_facts.bend as Fa
import ./top_fair.bend as Fr
import ./top_goes.bend as Go
import ./top_take.bend as Tk
import ./top_next.bend as Nx
import ./top_start.bend as S
import ./top_home.bend as Hm
import ./link/inv.bend as In
import ./link/solo.bend as So0
import ./link/homes.bend as Ho
import ./link/goes.bend as G
import ./link/rows.bend as R
import ./link/pair_state.bend as Ps
import ./link/pair_law.bend as Pl
import ./link/pair_last.bend as Pt
import ./link/pair_falls.bend as Pf
import ./link/pair_goes.bend as Pg
import ./link/pair_say.bend as Sa
import ./link/pair_parts.bend as Pp
import ./link/pair_step.bend as St

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# What the state owes: what role one sees is right, when the pair is main
# -----------------------------------------------------------------------

def Sight.law() -> Type:
  @+r: Ro.Run -> @+ns: B.Names -> @+cap: Nat -> @+t: Ro.Talk -> @+l: L.Link -> @+h: Pp.Heap() -> @+a: Ro.Talk -> @+b: Ro.Talk -> Pp.Good(Tk.env(r, ns, cap), t, l, h, a, b) -> Pf.Sight(l) & Pp.Good(Tk.env(r, ns, cap), t, l, h, a, b)

# The asked body
# --------------

def look.of(-m: Maybe<&2, T.Bytes()>, r: Ro.Run, t: Ro.Talk, -next: Ro.Talk -> Type, h: Ro.Told.ask(r, True{}, t, m, next)) -> Sigma<T.Bytes(), bs => {m == Some{bs} : Maybe<&2, T.Bytes()>}>:
  match r t h:
    case Ro.Run{_, _, _, _} Ro.Talk{_, _, _, _, _, _, _, _} Tuple{_, Tuple{+q, Tuple{_, Tuple{+e, _}}}}: (q, e)

def first(-A: Type, -P: Type, h: A & P) -> A:
  (a, _) = h
  a

def Read(+h: Pp.Heap(), +a: Nat, +n: Nat) -> Type:
  Sigma<T.Bytes(), bs => {Pp.look(h, a, n) == Some{bs} : Maybe<&2, T.Bytes()>}>

def looked(+h: Pp.Heap(), +a: Nat, +n: Nat, k: Sigma<T.Bytes(), bs => {Ro.Bytes.exact(Pp.look(h, a, n), n) == Some{bs} : Maybe<&2, T.Bytes()>}>) -> Read(h, a, n):
  match k:
    case Tuple{+q, e}: (q, K.p2.fst({Pp.look(h, a, n) == Some{q} : Maybe<&2, T.Bytes()>}, {Ro.size(q) == n : Nat}, Fr.exact.inv(Pp.look(h, a, n), n, q, e)))

def read(+r: Ro.Run, +ns: B.Names, +h: Pp.Heap(), +t: Ro.Talk, +es: List<&2, Ro.Entry>, +nn: List<&2, Ro.Note>, +a: Nat, +n: Nat, h1: Ro.Tell.is_right(~Pp.Heap(), ~Pp.look, Ro.Tell{es, nn, Ro.Last.ask{Ro.Spot{a, n}}}, r, True{}, ns, h, t, _ => Unit)) -> Read(h, a, n):
  match h1:
    case Tuple{+s, Tuple{_, k}}:
      Fr.sent.on(s, t, u => Ro.Notes.are_right(nn, r, True{}, u, v => Ro.Last.is_right(~Pp.Heap(), ~Pp.look, Ro.Last.ask{Ro.Spot{a, n}}, r, True{}, h, v, _ => Unit)), Read(h, a, n),
        +u => k2 => first(Read(h, a, n), Fr.Own(True{}, nn), Fr.notes(nn, r, True{}, u, v => Ro.Last.is_right(~Pp.Heap(), ~Pp.look, Ro.Last.ask{Ro.Spot{a, n}}, r, True{}, h, v, _ => Unit), Read(h, a, n), +v => k3 => looked(h, a, n, look.of(Ro.Bytes.exact(Pp.look(h, a, n), n), r, v, _ => Unit, k3)), k2)), k)

def asks(x: L.Out, +r: Ro.Run, +ns: B.Names, +cap: Nat, +t: Ro.Talk, +l: L.Link, +h: Pp.Heap(), +a: Ro.Talk, +b: Ro.Talk, s: Pp.Sent(Tk.env(r, ns, cap), t, l, h, a, b, x)) -> Go.Asks(x, h):
  match x s:
    case L.Out{+m, Ro.Tell{+es, +nn, Ro.Last.ask{Ro.Spot{+k, +n}}}} Tuple{+v, Tuple{f, _}}: read(r, ns, N.Heap.free(~T.Bytes(), L.Link.gone(m), h), t, es, nn, k, n, f(_ => Unit)(Unit{}))
    case L.Out{_, Ro.Tell{_, _, Ro.Last.go{}}} _: Unit{}
    case L.Out{_, Ro.Tell{_, _, Ro.Last.wait{_}}} _: Unit{}

# Main runs, or all is there
# --------------------------

def rests.with(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +e: {R.Fix.main(f) == True{} : Bool}, h: Pt.Mids(f, a, b) & Ps.Mid(f, a, b)) -> Pg.Rests(R.Fix.l0(f)) & Ps.Mid(f, a, b):
  match h:
    case Tuple{+k, m}: (Pg.rests(f, a, b, e, k), m)

def Kept(-P: Data, +r: Ro.Run, +ns: B.Names, +cap: Nat, +t: Ro.Talk, +l: L.Link, +h: Pp.Heap(), +a: Ro.Talk, +b: Ro.Talk) -> Type:
  P & Pp.Good(Tk.env(r, ns, cap), t, l, h, a, b)

def fix(+r: Ro.Run, +ns: B.Names, +cap: Nat, +t: Ro.Talk, +l: L.Link, +names: L.Supply, +bs: L.Dict(T.Bytes()), +d: In.Items(), +g: In.Ranks(), +z: In.Ranks(), +o: In.Ranks()) -> R.Fix:
  R.Fix{r, True{}, t, l, L.Who.out{}, d, g, z, o, ns, names, bs}

def again(-P: Data, +r: Ro.Run, +ns: B.Names, +cap: Nat, +t: Ro.Talk, +l: L.Link, +names: L.Supply, +bs: L.Dict(T.Bytes()), +d: In.Items(), +g: In.Ranks(), +z: In.Ranks(), +o: In.Ranks(), +a: Ro.Talk, +b: Ro.Talk,
  h: P & Ps.Mid(fix(r, ns, cap, t, l, names, bs, d, g, z, o), a, b), y: Ps.Sized(Pl.free.all(cap), N.Heap{names, bs}, l)) -> Kept(P, r, ns, cap, t, l, N.Heap{names, bs}, a, b):
  match h:
    case Tuple{p, m}: (p, (d, (g, (z, (o, (m, y))))))

def rests(+r: Ro.Run, +ns: B.Names, +cap: Nat, +t: Ro.Talk, +l: L.Link, h: Pp.Heap(), +a: Ro.Talk, +b: Ro.Talk, k: Pp.Good(Tk.env(r, ns, cap), t, l, h, a, b)) -> Kept(Pg.Rests(l), r, ns, cap, t, l, h, a, b):
  match h k:
    case N.Heap{+names, +bs} Tuple{+d, Tuple{+g, Tuple{+z, Tuple{+o, Tuple{m, y}}}}}:
      +f = {fix(r, ns, cap, t, l, names, bs, d, g, z, o) : R.Fix}
      again(Pg.Rests(l), r, ns, cap, t, l, names, bs, d, g, z, o, a, b, rests.with(f, a, b, {==}, Pg.mids(f, a, b, m)), y)

# main is main, and it runs or all is there
def Ends(+l: L.Link) -> Data:
  K.P2(So(L.Link.main(l)), Pg.After(l))

def main.of(f: R.Fix, -a: Ro.Talk, -b: Ro.Talk, +e: {R.Fix.main(f) == True{} : Bool}, h: Pt.Mids(f, a, b)) -> So(L.Link.main(R.Fix.l0(f))):
  match f h:
    case R.Fix{_, +main, _, +l, _, _, _, _, _, _, _, _} Tuple{Tuple{_, Tuple{+m, _}}, _}: Equal.trans(Bool, L.Link.main(l), main, True{}, Equal.sym(Bool, main, L.Link.main(l), m), e)

def ends.with(+y: L.Link, +f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +e: {R.Fix.main(f) == True{} : Bool}, r: Pg.Rests(y), o: So0.Homes(L.Link.calls(R.Fix.l0(f))), s: Pf.Sight(R.Fix.l0(f)), +el: {Pp.Launch.link(L.Link.launch(y, L.Who.one{})) == R.Fix.l0(f) : L.Link}, h: Pt.Mids(f, a, b) & Ps.Mid(f, a, b)) -> Ends(R.Fix.l0(f)) & Ps.Mid(f, a, b):
  match h:
    case Tuple{+k, m}: ((main.of(f, a, b, e, k), Pg.after(y, f, a, b, e, r, k, o, s, el)), m)

def ends(+y: L.Link, +r: Ro.Run, +ns: B.Names, +cap: Nat, +t: Ro.Talk, +l: L.Link, h: Pp.Heap(), +a: Ro.Talk, +b: Ro.Talk, q: Pg.Rests(y), o: So0.Homes(L.Link.calls(l)), +el: {Pp.Launch.link(L.Link.launch(y, L.Who.one{})) == l : L.Link}, k: Kept(Pf.Sight(l), r, ns, cap, t, l, h, a, b)) ->
  Kept(Ends(l), r, ns, cap, t, l, h, a, b):
  match h k:
    case N.Heap{+names, +bs} Tuple{s, Tuple{+d, Tuple{+g, Tuple{+z, Tuple{+o1, Tuple{m, w}}}}}}:
      +f = {fix(r, ns, cap, t, l, names, bs, d, g, z, o1) : R.Fix}
      again(Ends(l), r, ns, cap, t, l, names, bs, d, g, z, o1, a, b, ends.with(y, f, a, b, {==}, q, o, s, el, Pg.mids(f, a, b, m)), w)

# The pair while its roles start
# ------------------------------

def Rested(+r: Ro.Run, +ns: B.Names, +cap: Nat, +t: Ro.Talk, +a: I.X, +b: I.X, +l: L.Link, +h: S.Heap(), +ha: N.Held, +hb: N.Held) -> Type:
  Pg.Rests(l) & S.Stage(r, ns, cap, t, a, b, l, h, ha, hb)

def put(-P: Data, +r: Ro.Run, +ns: B.Names, +cap: Nat, +t: Ro.Talk, +a: I.X, +b: I.X, +l: L.Link, +h: S.Heap(), +ha: N.Held, +hb: N.Held, +ta: Ro.Talk, +tb: Ro.Talk, k: Kept(P, r, ns, cap, t, l, h, ta, tb),
  back: Pp.Good(Tk.env(r, ns, cap), t, l, h, ta, tb) -> S.Stage(r, ns, cap, t, a, b, l, h, ha, hb)) -> P & S.Stage(r, ns, cap, t, a, b, l, h, ha, hb):
  match k:
    case Tuple{p, g}: (p, back(g))

def rested(+r: Ro.Run, +ns: B.Names, +cap: Nat, +t: Ro.Talk, +a: I.X, +b: I.X, +l: L.Link, +h: S.Heap(), +ha: N.Held, +hb: N.Held, s: S.Stage(r, ns, cap, t, a, b, l, h, ha, hb)) -> Rested(r, ns, cap, t, a, b, l, h, ha, hb):
  match s:
    case Tuple{+ta, Tuple{+tb, Tuple{g, z}}}: put(Pg.Rests(l), r, ns, cap, t, a, b, l, h, ha, hb, ta, tb, rests(r, ns, cap, t, l, h, ta, tb, g), g1 => (ta, (tb, (g1, z))))

# what the message needs
def Needs(+l: L.Link, +h: S.Heap(), +il: Bool) -> Type:
  Ends(l) & Go.Asks(L.Link.out_of(l, il), h)

def said(+r: Ro.Run, +ns: B.Names, +cap: Nat, +t: Ro.Talk, +l: L.Link, +h: S.Heap(), +a: Ro.Talk, +b: Ro.Talk, +il: Bool, +w: {In.s.word(l, L.Who.one{}) == False{} : Bool}, k: Kept(Ends(l), r, ns, cap, t, l, h, a, b)) -> Needs(l, h, il):
  match k:
    case Tuple{p, g}: (p, asks(L.Link.out_of(l, il), r, ns, cap, t, l, h, a, b, Sa.Say(Unit{})(Tk.env(r, ns, cap))(S.covers())(t)(l)(h)(a)(b)(il)(g)(w)))

def needs.at(~si: Sight.law(), +y: L.Link, +r: Ro.Run, +ns: B.Names, +cap: Nat, +t: Ro.Talk, +a: I.X, +b: I.X, +l: L.Link, +h: S.Heap(), +ha: N.Held, +hb: N.Held, +il: Bool, q: Pg.Rests(y), o: So0.Homes(L.Link.calls(l)), +el: {Pp.Launch.link(L.Link.launch(y, L.Who.one{})) == l : L.Link},
  s: S.Stage(r, ns, cap, t, a, b, l, h, ha, hb) & St.No.word(l, L.Who.one{})) -> Needs(l, h, il):
  match s:
    case Tuple{Tuple{+ta, Tuple{+tb, Tuple{g, _}}}, +w}: said(r, ns, cap, t, l, h, ta, tb, il, w, ends(y, r, ns, cap, t, l, h, ta, tb, q, o, el, si(r)(ns)(cap)(t)(l)(h)(ta)(tb)(g)))

def one.start(~ps: Tk.Parts(), +r: Ro.Run, +ns: B.Names, +cap: Nat, +t: Ro.Talk, +a: I.X, +b: I.X, +l: L.Link, +h: S.Heap(), +ha: N.Held, +hb: N.Held, s: S.Stage(r, ns, cap, t, a, b, S.l2(l), h, ha, S.h2(l, hb, h))) ->
  S.Stage(r, ns, cap, t, a, b, S.l1(l), h, S.h1(l, ha, h), S.h2(l, hb, h)) & St.No.word(S.l1(l), L.Who.one{}):
  St.launch.one(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~Rc.Reach.never{}, ~Rc.Reach.never{}, ~Rc.Reach.never{}, ~Rc.Reach.never{}, ~ps, 1n, None{}, Tk.env(r, ns, cap), t, a, b, S.l2(l), h, ha, S.h2(l, hb, h), S.covers(), s)

def needs(~ps: Tk.Parts(), ~si: Sight.law(), +r: Ro.Run, +ns: B.Names, +cap: Nat, +t: Ro.Talk, +a: I.X, +b: I.X, +l: L.Link, +h: S.Heap(), +ha: N.Held, +hb: N.Held, +il: Bool, o: So0.Homes(L.Link.calls(S.l1(l))), s: Rested(r, ns, cap, t, a, b, S.l2(l), h, ha, S.h2(l, hb, h))) -> Needs(S.l1(l), h, il):
  match s:
    case Tuple{q, s1}: needs.at(~si, S.l2(l), r, ns, cap, t, a, b, S.l1(l), h, S.h1(l, ha, h), S.h2(l, hb, h), il, q, o, {==}, one.start(~ps, r, ns, cap, t, a, b, l, h, ha, hb, s1))

# The pair
# --------

def same(m: Tk.Pulses(), h: Go.Said(m)) -> Nx.Goes(m):
  match m h:
    case Some{H.Pulse.reply{+y, +bs}} h1: h1
    case Some{H.Pulse.end{_, _}} _: Unit{}
    case None{} no: no

def told(+x: X.P(), +il: Bool, +y: X.P(), +e: {Fa.started(x) == y : X.P()}, +h: Hm.Homed(y), n: Needs(Fa.link(y), N.Both.heap(~I.X, ~I.X, y), il)) -> Go.Said(N.Both.say(~I.X, ~I.X, x, Nil{}, il)):
  match n:
    case Tuple{Tuple{m, k}, q}:
      +j = {Equal.sym(X.P(), Fa.started(x), y, e) : {y == Fa.started(x) : X.P()}}
      Go.said(x, il)((%j : So0.Solo(Fa.link(_)); Ho.solo(L.Who.one{}, Fa.link(y), h)))((%j : So(L.Link.main(Fa.link(_))); m))((%j : Pg.After(Fa.link(_)); k))((%j : Go.Asks(L.Link.out_of(Fa.link(_), il), N.Both.heap(~I.X, ~I.X, _)); q))

# FACT
def goes(~ps: Tk.Parts(), ~si: Sight.law(), +r: Ro.Run, +ns: B.Names, +cap: Nat, +cs: List<&2, N.Choice>, +t: Ro.Talk, x: X.P(), +il: Bool, hf: S.Has.room(x), +o: Hm.Homed(x), s: Tk.Known(1n, r, ns, cap, cs, t, x)) -> Nx.Goes(N.Both.say(~I.X, ~I.X, x, Nil{}, il)):
  match x hf o s:
    case N.Both{+a, +b, +l, +h, +ha, +hb, +cz} hf1 +o1 s1:
      +x1 = {N.Both{a, b, l, h, ha, hb, cz} : X.P()}
      +y = {N.Both{a, b, S.l1(l), h, S.h1(l, ha, h), S.h2(l, hb, h), cz} : X.P()}
      +e = {S.started.is(a, b, l, h, ha, hb, cz) : {Fa.started(x1) == y : X.P()}}
      +ho = {(%e : Hm.Homed(_); Hm.started(x1, o1)) : Hm.Homed(y)}
      same(N.Both.say(~I.X, ~I.X, x1, Nil{}, il), told(x1, il, y, e, ho, needs(~ps, ~si, r, ns, cap, t, a, b, l, h, ha, hb, il, Ho.homes(L.Who.one{}, S.l1(l), ho), rested(r, ns, cap, t, a, b, S.l2(l), h, ha, S.h2(l, hb, h), S.stage.two(~ps, r, ns, cap, t, a, b, l, h, ha, hb, S.stage.none(~ps, r, ns, cap, cs, t, a, b, l, h, ha, hb, cz, hf1, s1))))))
