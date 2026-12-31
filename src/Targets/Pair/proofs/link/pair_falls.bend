# A step without a choice brings main on, or a number falls
# =========================================================
#
# The proof of what P5 of a pair that is main needs of the link (pair_last.bend). The number: first the calls that the outside has (outs.bend), then its blocks (held.bend), and then one more
# while the pair does not wait and main has nothing that a take would wake. When main does not run at the end of a step, then the outside answered, or got a call or a cancel, or lost a block, or
# the pair waits now, or the next take wakes main. The last two are new, as the row brings an answer when the pair waits, and the take wakes main when it can.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../shared/target.bend as T
import ../../role.bend as Ro
import ../../link.bend as L
import ../../nest.bend as Ne
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./rows.bend as R
import ./stops.bend as St
import ./says_law.bend as Sl
import ./gets.bend as Gs
import ./marks.bend as Ma
import ./marks_step.bend as Ms
import ./looks.bend as Lk
import ./goes.bend as G
import ./goes_end.bend as Ge
import ./goes_main.bend as Gm
import ./solo_goes.bend as Sg
import ./solo_owns.bend as Sw
import ./solo_ready.bend as Sr
import ./finds.bend as Fi
import ./outs.bend as Tu
import ./outs_keep.bend as O
import ./outs_keep_row.bend as Or
import ./outs_keep_step.bend as Os
import ./outs_hear.bend as Oh
import ./outs_msg.bend as Om
import ./held.bend as H
import ./pair_parts.bend as Pp
import ./pair_last.bend as Pt

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# w: the pair waits
def rank(w: Bool, +l: L.Link) -> Nat:
  H.order(H.top(), Tu.of(l), H.of(l), I.one_if(Bool.not(w || Fi.Finds(l))))

# What main sees. It holds in the first link, and each step keeps it
def Sight(+l: L.Link) -> Data:
  K.P2(Ma.Marks(L.Who.one{}, l), Lk.Looks(L.Who.one{}, l))

def Tell.waits(w: Ro.Tell) -> Bool:
  match w:
    case Ro.Tell{_, _, last}:
      G.Last.waits(last)

def Out.waits(x: L.Out) -> Bool:
  match x:
    case L.Out{_, w}:
      Tell.waits(w)

def out(+l: L.Link) -> L.Link:
  L.Link.with_gone(Pp.Out.link(L.Link.out_of(l, True{})), Nil{})

def l0(f: R.Fix) -> L.Link:
  R.Fix.l0(f)

# f: the start of the step, p: after the row, x: after the acts, y: before the start of main, z: after it, when it did not start
def Falls.law(-u: Unit) -> Type:
  @+f: R.Fix -> @+p: R.Fix -> @+x: L.Link -> @+y: R.Fix -> @+z: R.Fix -> @+a: Ro.Talk -> @+b: Ro.Talk -> @+a1: Ro.Talk -> @+b1: Ro.Talk -> @+a2: Ro.Talk -> @+b2: Ro.Talk -> @+a3: Ro.Talk -> @+b3: Ro.Talk -> @+ss: List<&2, Ro.Say<T.Bytes()>> ->
    Pt.Starts(f, a, b) -> {Maybe.is_some(&2, Ro.Heard, Ro.Says.hear(ss, True{}, R.Fix.ns(f), R.Fix.t(f))) == True{} : Bool} -> {Ne.Says.has_user(T.Bytes(), ss) == False{} : Bool} ->
    {Sl.said(Pt.named(ss, Sl.heap(f)), L.Link.next(l0(f), Nil{})) == l0(p) : L.Link} -> {R.Fix.main(p) == True{} : Bool} -> Pt.Mids(p, a1, b1) -> Sight(l0(p)) ->
    Pt.Did.act(L.Link.act(l0(p), L.Who.one{}), x) ->
    {Pp.Launch.link(L.Link.launch(L.Link.clean(x), L.Who.two{})) == l0(y) : L.Link} -> {R.Fix.main(y) == True{} : Bool} -> Pt.Mids(y, a2, b2) -> {I.s.runs(l0(y), L.Who.one{}) == False{} : Bool} ->
    {Pp.Launch.link(L.Link.launch(l0(y), L.Who.one{})) == l0(z) : L.Link} -> {R.Fix.main(z) == True{} : Bool} -> Pt.Mids(z, a3, b3) -> {I.s.runs(l0(z), L.Who.one{}) == False{} : Bool} ->
    {Nat.is_lt(rank(Out.waits(L.Link.out_of(l0(z), True{})), out(l0(z))), rank(Oh.waits(R.Fix.t(f)), l0(f))) == True{} : Bool}

# What is known of a link in a step
# ---------------------------------

# d, g: the items and the ranks
def Knows(+l: L.Link, +d: I.Items(), +g: I.Ranks()) -> Data:
  K.P2(W.Spots(y => I.Local(l, d, g, I.X.none(), y)), K.P2(So(L.Link.main(l)), K.P2(So(Bool.not(I.s.dead(l, L.Who.one{}))), K.P2(Ev.Every(c => W.Fits.call(I.call(l, c))), W.Fits.side(L.Link.side(l, L.Who.two{}))))))

def not.dead(m: Bool, d: Bool, e: {m == True{} : Bool}, h: {m && d == False{} : Bool}) -> So(Bool.not(d)):
  match m d:
    case True{} True{}:
      K.ft(So(False{}), h)
    case True{} False{}:
      {==}
    case False{} True{}:
      K.ff(So(False{}), e)
    case False{} False{}:
      {==}

def known(f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +m: {R.Fix.main(f) == True{} : Bool}, h: Pt.Mids(f, a, b)) -> Knows(l0(f), R.Fix.d(f), R.Fix.g(f)):
  match f h:
    case R.Fix{+r, +main, +t, +l, +w, +d, +g, +hh, +o, +ns, +names, +bs} Tuple{Tuple{Tuple{Tuple{s, Tuple{Tuple{fc, _}, W.Three{_, f2, _}}}, _}, Tuple{+e, Tuple{dd, _}}}, _}:
      Tuple{s, Tuple{Equal.trans(Bool, L.Link.main(l), main, True{}, Equal.sym(Bool, main, L.Link.main(l), e), m), Tuple{not.dead(main, I.s.dead(l, L.Who.one{}), m, dd), Tuple{fc, f2}}}}

def main.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), h: Knows(l, d, g)) -> So(L.Link.main(l)):
  match h:
    case Tuple{_, Tuple{m, _}}:
      m

def spots.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), h: Knows(l, d, g)) -> W.Spots(y => I.Local(l, d, g, I.X.none(), y)):
  match h:
    case Tuple{s, _}:
      s

def idle.is(s: L.Side, h: {L.Side.runs(s) == False{} : Bool}, g: So(Bool.not(L.Side.is_dead(s)))) -> So(L.Side.is_idle(s)):
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, False{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, _}:
      K.ft(So(False{}), h)
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, True{}}:
      g

# main waits
def idle(+l: L.Link, -d: I.Items(), -g: I.Ranks(), h: Knows(l, d, g), r: {I.s.runs(l, L.Who.one{}) == False{} : Bool}) -> So(L.Side.is_idle(G.one(l))):
  match h:
    case Tuple{_, Tuple{_, Tuple{n, _}}}:
      idle.is(G.one(l), r, n)

def mine(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: Knows(l, d, g)) -> G.Mine(l):
  Sr.mine(l, d, g, spots.of(l, d, g, h), main.of(l, d, g, h))

def owns(+l: L.Link, +d: I.Items(), +g: I.Ranks(), h: Knows(l, d, g)) -> Ev.Every(c => Sg.Owns(L.Link.calls(l), L.Side.open(L.Link.side(l, L.Who.two{})), c)):
  match h:
    case Tuple{s, Tuple{m, Tuple{_, Tuple{fc, fs}}}}:
      Sw.owns(l, d, g)(s)(m)(fc)(fs)

def ready(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: Knows(l, d, g), +r: {I.s.runs(l, L.Who.one{}) == False{} : Bool}) -> Sg.Rest(l):
  Tuple{mine(l, d, g, h), Tuple{idle(l, d, g, h, r), owns(l, d, g, h)}}

def no.main(b: Bool, -c: Bool, -Z: Type, h: So(b && (False{} && c))) -> Z:
  match b:
    case True{}:
      K.ff(Z, h)
    case False{}:
      K.ff(Z, h)

def silent(m: Maybe<&2, Ro.Say<L.Body>>, -a: Bool, b: Bool, -c: Bool, h: So(Tt.so(Maybe.is_some(&2, Ro.Say<L.Body>, m) || a, b && (False{} && c)))) -> {m == None{} : Maybe<&2, Ro.Say<L.Body>>}:
  match m:
    case None{}:
      {==}
    case Some{+w}:
      no.main(b, c, {Some{w} == None{} : Maybe<&2, Ro.Say<L.Body>>}, h)

# the outside has no word of the user
def no.word(+l: L.Link, +d: I.Items(), +g: I.Ranks(), h: Knows(l, d, g)) -> {L.Side.user(L.Link.side(l, L.Who.out{})) == None{} : Maybe<&2, Ro.Say<L.Body>>}:
  silent(L.Side.user(L.Link.side(l, L.Who.out{})), I.s.waits_user(l, L.Who.out{}) && Bool.not(I.s.runs(l, L.Who.out{})), L.Link.main(l), I.s.waits_user(l, L.Who.out{}), Gs.word(l, d, g, I.X.none(), spots.of(l, d, g, h), L.Who.out{}, 0, 0, 0))

# The take that wakes main
# ------------------------

def launched(x: L.Launch) -> {G.Launch.link(x) == Pp.Launch.link(x) : L.Link}:
  match x:
    case L.Launch{_, _}:
      {==}

def not.runs(-Z: Type, -s: L.Side, h: So(L.Side.runs(s)), r: {L.Side.runs(s) == False{} : Bool}) -> Z:
  K.ff(Z, Equal.trans(Bool, False{}, L.Side.runs(s), True{}, Equal.sym(Bool, L.Side.runs(s), False{}, r), h))

# w: the link after the wake
def woke(-Z: Type, +w: L.Link, +x: L.Link, -y: L.Link, -z: L.Link, h: Sg.Starts(w), e: {w == x : L.Link}, ey: {Pp.Launch.link(L.Link.launch(L.Link.clean(x), L.Who.two{})) == y : L.Link}, ez: {Pp.Launch.link(L.Link.launch(y, L.Who.one{})) == z : L.Link}, r: {I.s.runs(z, L.Who.one{}) == False{} : Bool}) -> Z:
  +k = {L.Link.launch(L.Link.clean(x), L.Who.two{}) : L.Launch}
  not.runs(Z, G.one(z), (%ez : So(L.Side.runs(G.one(_))); %ey : So(L.Side.runs(G.one(Pp.Launch.link(L.Link.launch(_, L.Who.one{}))))); %launched(L.Link.launch(Pp.Launch.link(k), L.Who.one{})) : So(L.Side.runs(G.one(_)));
    %launched(k) : So(L.Side.runs(G.one(G.Launch.link(L.Link.launch(_, L.Who.one{}))))); %e : So(L.Side.runs(G.one(G.Launch.link(L.Link.launch(G.Launch.link(L.Link.launch(L.Link.clean(_), L.Who.two{})), L.Who.one{}))))); h), r)

def wakes(-Z: Type, a: L.Acting, +x: L.Link, -y: L.Link, -z: L.Link, h: Sg.Goes.act(a), e: Pt.Did.act(a, x), ey: {Pp.Launch.link(L.Link.launch(L.Link.clean(x), L.Who.two{})) == y : L.Link}, ez: {Pp.Launch.link(L.Link.launch(y, L.Who.one{})) == z : L.Link}, r: {I.s.runs(z, L.Who.one{}) == False{} : Bool}) -> Z:
  match a:
    case L.Acting{+l, L.Act.wake{+c}}:
      woke(Z, L.Link.wake(l, c), x, y, z, h, e, ey, ez, r)
    case L.Acting{_, L.Act.take{L.Who.one{}}}:
      Empty.absurd(Z, e)
    case L.Acting{_, L.Act.take{L.Who.two{}}}:
      Empty.absurd(Z, h)
    case L.Acting{_, L.Act.take{L.Who.out{}}}:
      Empty.absurd(Z, h)
    case L.Acting{_, L.Act.idle{}}:
      Empty.absurd(Z, h)

# p: the link after the row
def found(+l: L.Link, h: So(Fi.Finds(l))) -> So(Ge.waiting(G.one(l))):
  K.and.l(Ge.waiting(G.one(l)), Fi.wait.finds(L.Side.wait(G.one(l)), L.Side.near(G.one(l)), L.Link.calls(l)), h)

def no.find(-Z: Type, +p: L.Link, +d: I.Items(), +g: I.Ranks(), +x: L.Link, -y: L.Link, -z: L.Link, +k: Knows(p, d, g), s: Sight(p), +f: So(Fi.Finds(p)), e: Pt.Did.act(L.Link.act(p, L.Who.one{}), x), ey: {Pp.Launch.link(L.Link.launch(L.Link.clean(x), L.Who.two{})) == y : L.Link}, ez: {Pp.Launch.link(L.Link.launch(y, L.Who.one{})) == z : L.Link}, r: {I.s.runs(z, L.Who.one{}) == False{} : Bool}) -> Z:
  match s:
    case Tuple{ma, lo}:
      +w = {found(p, f) : So(Ge.waiting(G.one(p)))}
      +t = {G.one(p) : L.Side}
      wakes(Z, L.Link.act(p, L.Who.one{}), x, y, z,
        Sg.acts(p, ready(p, d, g, k, Ge.idle.rests(t, K.and.l(L.Side.is_idle(t), Bool.not(L.Side.hears(t)), w))), ma, lo, w, Fi.near.some(L.Side.wait(t), p, K.and.r(Ge.waiting(t), Fi.wait.finds(L.Side.wait(t), L.Side.near(t), L.Link.calls(p)), f))), e, ey, ez, r)

# What the outside has at the end
# -------------------------------

def two.at(y: Pt.Two, +b: O.Base, +l: L.Link, h: O.Home(b, L.Who.two{}, l)) -> O.Home(b, L.Who.two{}, Pt.two.at(l, y)):
  match y:
    case Pt.Two.told{+ps, +ns, +x, +q}:
      O.told(b, L.Who.two{}, l, ps, ns, x, q, h)
    case Pt.Two.died{}:
      Os.died(b, L.Who.two{}, l, h)

def acted(a: L.Acting, +b: O.Base, +x: L.Link, h: O.Home(b, L.Who.one{}, Ms.Acting.link(a)), e: Pt.Did.act(a, x)) -> O.Home(b, L.Who.one{}, x):
  match a e:
    case L.Acting{+l, L.Act.take{L.Who.two{}}} Tuple{+y, q}:
      %q : O.Home(b, L.Who.one{}, _)
      O.by_role(b, L.Who.two{}, Pt.two(l, y), L.Who.one{}, {==}, two.at(y, b, L.Link.taken(l, L.Who.two{}), O.taken(b, L.Who.two{}, l, L.Who.two{}, O.by_role(b, L.Who.one{}, l, L.Who.two{}, {==}, h))))
    case L.Acting{+l, L.Act.wake{+c}} q:
      %q : O.Home(b, L.Who.one{}, _)
      Os.wake(b, L.Who.one{}, l, c, h)
    case L.Acting{+l, L.Act.idle{}} q:
      %q : O.Home(b, L.Who.one{}, _)
      h
    case L.Acting{+l, L.Act.take{L.Who.one{}}} q:
      Empty.absurd(O.Home(b, L.Who.one{}, x), q)
    case L.Acting{+l, L.Act.take{L.Who.out{}}} q:
      Empty.absurd(O.Home(b, L.Who.one{}, x), q)

def row.link(x: L.Launch) -> {Or.Launch.link(x) == Pp.Launch.link(x) : L.Link}:
  match x:
    case L.Launch{_, _}:
      {==}

def starts(+b: O.Base, +v: L.Who, +l: L.Link, h: O.Home(b, v, l)) -> O.Home(b, v, Pp.Launch.link(L.Link.launch(l, v))):
  %row.link(L.Link.launch(l, v)) : O.Home(b, v, _)
  Or.launch(b, v, l, h)

# from the row to the start of main
def through(+p: L.Link, +x: L.Link, -y: L.Link, -z: L.Link, g: O.NoOut(O.places(p)), e: Pt.Did.act(L.Link.act(p, L.Who.one{}), x), ey: {Pp.Launch.link(L.Link.launch(L.Link.clean(x), L.Who.two{})) == y : L.Link}, ez: {Pp.Launch.link(L.Link.launch(y, L.Who.one{})) == z : L.Link}) -> O.Home(O.was(p), L.Who.one{}, z):
  +b = {O.was(p) : O.Base}
  +k = {L.Link.clean(x) : L.Link}
  +m = {Pp.Launch.link(L.Link.launch(k, L.Who.two{})) : L.Link}
  %ez : O.Home(b, L.Who.one{}, _)
  %ey : O.Home(b, L.Who.one{}, Pp.Launch.link(L.Link.launch(_, L.Who.one{})))
  starts(b, L.Who.one{}, m, O.by_role(b, L.Who.two{}, m, L.Who.one{}, {==}, starts(b, L.Who.two{}, k, O.by_role(b, L.Who.one{}, k, L.Who.two{}, {==}, Os.clean(b, L.Who.one{}, x, acted(L.Link.act(p, L.Who.one{}), b, x, Os.act(b, L.Who.one{}, p, L.Who.one{}, Oh.begin(p, g)), e))))))

def was.has(l: L.Link) -> {O.Base.has(O.was(l)) == H.has(l) : L.Dict(U32)}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _}:
      {==}

def still(+p: L.Link, +z: L.Link, h: O.Home(O.was(p), L.Who.one{}, z)) -> {H.of(z) == H.of(p) : Nat}:
  Om.has.of(z, p, Equal.trans(L.Dict(U32), H.has(z), O.Base.has(O.was(p)), H.has(p), O.says.has(O.was(p), L.Who.one{}, z, h), was.has(p)))

# The message
# -----------

def gone.eye(l: L.Link, -x: L.Us()) -> Oh.Same(l, L.Link.with_gone(l, x)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _}:
      {==}

def next.eye(l: L.Link) -> {Oh.eye(L.Link.next(l, Nil{})) == Oh.Eye{L.Link.calls(l), G.one(l), H.has(l), Nil{}} : Oh.Eye}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _}:
      {==}

def finds.eye(-l: L.Link, -m: L.Link, a: {G.one(m) == G.one(l) : L.Side}, b: {L.Link.calls(m) == L.Link.calls(l) : Tu.Calls()}) -> {Fi.Finds(m) == Fi.Finds(l) : Bool}:
  %Equal.sym(L.Side, G.one(m), G.one(l), a) : {Fi.finds(_, L.Link.calls(m)) == Fi.Finds(l) : Bool}
  %Equal.sym(Tu.Calls(), L.Link.calls(m), L.Link.calls(l), b) : {Fi.finds(G.one(l), _) == Fi.Finds(l) : Bool}
  {==}

def Same3(-l: L.Link, -m: L.Link) -> Data:
  K.P2({Tu.of(m) == Tu.of(l) : Nat}, K.P2({H.of(m) == H.of(l) : Nat}, {Fi.Finds(m) == Fi.Finds(l) : Bool}))

def same.all(+l: L.Link, +m: L.Link, +e: Oh.Same(l, m)) -> Same3(l, m):
  +c = {Oh.same.calls(l, m, e) : {L.Link.calls(m) == L.Link.calls(l) : Tu.Calls()}}
  Tuple{Om.calls.of(m, l, c), Tuple{Om.has.of(m, l, Oh.same.has(l, m, e)), finds.eye(l, m, Oh.same.one(l, m, e), c)}}

def out.links(x: L.Out) -> {Om.Out.link(x) == Pp.Out.link(x) : L.Link}:
  match x:
    case L.Out{_, _}:
      {==}

def rests.is(x: L.Out, h: So(Fi.Rests(x))) -> So(Out.waits(x) || Fi.Finds(Pp.Out.link(x))):
  match x:
    case L.Out{_, Ro.Tell{_, _, _}}:
      h

def bit(b: Bool) -> Nat:
  I.one_if(Bool.not(b))

def bit.most(b: Bool) -> Tu.Le(bit(b), 1n):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def bit.less(a: Bool, b: Bool, h: So(a), g: {b == False{} : Bool}) -> Tu.Le(1n+bit(a), bit(b)):
  match a b:
    case True{} False{}:
      {==}
    case True{} True{}:
      K.ft(Tu.Le(1n, 0n), g)
    case False{} +b0:
      K.ff(Tu.Le(2n, bit(b0)), h)

def Lt(-a: Nat, -b: Nat) -> Data:
  {Nat.is_lt(a, b) == True{} : Bool}

def order(+w: Bool, +l: L.Link) -> Nat:
  H.order(H.top(), Tu.of(l), H.of(l), bit(w))

def all(+l: L.Link) -> Tu.Le(H.of(l), H.top()):
  H.num.most(H.top(), H.has(l))

# n: after the message, z: before it. v: the pair waited, or main had something to wake
def less.calls(+n: L.Link, +l: L.Link, +w: Bool, +v: Bool, h: Tu.Le(1n+Tu.of(n), Tu.of(l))) -> Lt(order(w, n), order(v, l)):
  H.order.first(H.top(), Tu.of(n), Tu.of(l), H.of(n), H.of(l), bit(w), bit(v), h, all(n), bit.most(w))

def ends(+n: L.Link, +z: L.Link, +l: L.Link, +w: Bool, +v: Bool, +hw: Tu.Le(Tu.of(z), Tu.of(l)), +hb: {H.of(z) == H.of(l) : Nat}, hv: {v == False{} : Bool},
  h: G.Alt<Tu.Le(1n+Tu.of(n), Tu.of(z)), K.P2(Tu.Le(Tu.of(n), Tu.of(z)), G.Alt<Tu.Le(1n+H.of(n), H.of(z)), K.P2(Tu.Le(H.of(n), H.of(z)), So(w))>)>) -> Lt(order(w, n), order(v, l)):
  match h:
    case G.Alt.l{i}:
      less.calls(n, l, w, v, K.le.trans(1n+Tu.of(n), Tu.of(z), Tu.of(l), i, hw))
    case G.Alt.r{Tuple{i, G.Alt.l{j}}}:
      H.order.next(H.top(), Tu.of(n), Tu.of(l), H.of(n), H.of(l), bit(w), bit(v), K.le.trans(Tu.of(n), Tu.of(z), Tu.of(l), i, hw), (%hb : Tu.Le(1n+H.of(n), _); j), bit.most(w))
    case G.Alt.r{Tuple{i, G.Alt.r{Tuple{j, k}}}}:
      H.order.last(H.top(), Tu.of(n), Tu.of(l), H.of(n), H.of(l), bit(w), bit(v), K.le.trans(Tu.of(n), Tu.of(z), Tu.of(l), i, hw), (%hb : Tu.Le(H.of(n), _); j), bit.less(w, v, k, hv))

def le.of(-b: Nat, -c: Nat, -w: Bool, +nn: Nat, +zz: Nat, h: G.Alt<Tu.Le(1n+nn, zz), K.P2(Tu.Le(nn, zz), G.Alt<Tu.Le(1n+b, c), K.P2(Tu.Le(b, c), So(w))>)>) -> Tu.Le(nn, zz):
  match h:
    case G.Alt.l{i}:
      K.le.trans(nn, 1n+nn, zz, K.le.succ(nn, nn, K.le.refl(nn)), i)
    case G.Alt.r{Tuple{i, _}}:
      i

# a, c: the calls after and before, b, d: the blocks. w: the pair waits, or main is woken next
def Left(-a: Nat, -b: Nat, -c: Nat, -d: Nat, -w: Bool) -> Data:
  G.Alt<Tu.Le(1n+a, c), K.P2(Tu.Le(a, c), G.Alt<Tu.Le(1n+b, d), K.P2(Tu.Le(b, d), So(w))>)>

def left.or(a: Nat, b: Nat, c: Nat, d: Nat, -w: Bool, -v: Bool, h: Left(a, b, c, d, w), f: So(w) -> So(v)) -> Left(a, b, c, d, v):
  match h:
    case G.Alt.l{i}:
      G.Alt.l{i}
    case G.Alt.r{Tuple{i, G.Alt.l{j}}}:
      G.Alt.r{Tuple{i, G.Alt.l{j}}}
    case G.Alt.r{Tuple{i, G.Alt.r{Tuple{j, k}}}}:
      G.Alt.r{Tuple{i, G.Alt.r{Tuple{j, f(k)}}}}

def leaves.same(-o: L.Out, +m: L.Link, +z: L.Link, s: Same3(m, L.Link.with_gone(m, Nil{})), -q: {0n == 0n : Nat}, h: Left(Tu.of(m), H.of(m), Tu.of(z), H.of(z), Out.waits(o) || Fi.Finds(m))) ->
  Left(Tu.of(L.Link.with_gone(m, Nil{})), H.of(L.Link.with_gone(m, Nil{})), Tu.of(z), H.of(z), Out.waits(o) || Fi.Finds(L.Link.with_gone(m, Nil{}))):
  match s:
    case Tuple{x, Tuple{y, w}}:
      +n = {L.Link.with_gone(m, Nil{}) : L.Link}
      %Equal.sym(Nat, Tu.of(n), Tu.of(m), x) : Left(_, H.of(n), Tu.of(z), H.of(z), Out.waits(o) || Fi.Finds(n))
      %Equal.sym(Nat, H.of(n), H.of(m), y) : Left(Tu.of(m), _, Tu.of(z), H.of(z), Out.waits(o) || Fi.Finds(n))
      %Equal.sym(Bool, Fi.Finds(n), Fi.Finds(m), w) : Left(Tu.of(m), H.of(m), Tu.of(z), H.of(z), Out.waits(o) || _)
      h

def out.is(+z: L.Link) -> {L.Link.with_gone(Pp.Out.link(L.Link.out_of(z, True{})), Nil{}) == out(z) : L.Link}:
  {==}

def leaves(+z: L.Link, hm: {L.Link.main(z) == True{} : Bool}, st: G.Stuck(z), a: G.Asks(z)) -> Left(Tu.of(out(z)), H.of(out(z)), Tu.of(z), H.of(z), Out.waits(L.Link.out_of(z, True{})) || Fi.Finds(out(z))):
  +o = {L.Link.out_of(z, True{}) : L.Out}
  +m = {Pp.Out.link(o) : L.Link}
  %out.is(z) : Left(Tu.of(_), H.of(_), Tu.of(z), H.of(z), Out.waits(L.Link.out_of(z, True{})) || Fi.Finds(_))
  leaves.same(o, m, z, same.all(m, L.Link.with_gone(m, Nil{}), gone.eye(m, Nil{})), {==},
    left.or(Tu.of(m), H.of(m), Tu.of(z), H.of(z), Fi.Rests(o), Out.waits(o) || Fi.Finds(m), (%out.links(o) : Left(Tu.of(_), H.of(_), Tu.of(z), H.of(z), Fi.Rests(o)); Om.last(z)(hm)(st)(a)), h => rests.is(o, h)))

# The start of main
# -----------------

def hush.of(w: Bool, r: Bool, -q0: Bool, h: So(Bool.not(w)), e: {r == False{} : Bool}, q: So(Tt.same(True{} && Bool.not(r) && Bool.not(w), False{}) && q0)) -> So(False{}):
  match w r:
    case True{} _:
      h
    case False{} True{}:
      K.ft(So(False{}), e)
    case False{} False{}:
      q

def so.true(a: Bool) -> So(Tt.so(a, True{})):
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def hush(x: L.Wait, +s: L.Side, +r: Bool, +ta: Ro.Wait, h: So(Bool.not(L.Side.hears.of(x, s))), e: {r == False{} : Bool}, q: So(Tt.same(I.is_user(x) && Bool.not(r) && Bool.not(Maybe.is_some(&2, Ro.Say<L.Body>, L.Side.user(s))), False{}) && Tt.so(False{}, Tt.same(I.Wait.is_begin(ta), False{})))) -> So(Bool.not(I.is_user(x))):
  match x:
    case L.Wait.none{}:
      {==}
    case L.Wait.any{}:
      {==}
    case L.Wait.named{_, _}:
      {==}
    case L.Wait.user{}:
      hush.of(Maybe.is_some(&2, Ro.Say<L.Body>, L.Side.user(s)), r, Tt.so(False{}, Tt.same(I.Wait.is_begin(ta), False{})), h, e, q)

def not.so(a: Bool, -b: Bool, h: So(Bool.not(a))) -> So(Tt.so(a, b)):
  match a:
    case True{}:
      K.ff(So(Tt.so(True{}, b)), h)
    case False{}:
      {==}

def asks.of(ask: Maybe<&2, L.Body>, +f: R.Fix, +a: Ro.Talk, +e: {I.s.runs(l0(f), L.Who.one{}) == False{} : Bool}, +w: {W.wait(R.Fix.t(f)) == Ro.Wait.none{} : Ro.Wait}, +h: So(Bool.not(L.Side.hears(G.one(l0(f))))), o: Pt.Owed(f, a, ask)) -> So(Tt.so(I.is_user(L.Side.wait(G.one(l0(f)))), Maybe.is_some(&2, L.Body, ask))):
  match ask o:
    case Some{+q} _:
      so.true(I.is_user(L.Side.wait(G.one(l0(f)))))
    case None{} Tuple{i, _}:
      not.so(I.is_user(L.Side.wait(G.one(l0(f)))), False{}, hush(L.Side.wait(G.one(l0(f))), G.one(l0(f)), I.s.runs(l0(f), L.Who.one{}), W.wait(a), h, e, (%w : So(I.is.asked(l0(f), W.wait(a), _)); i)))

def asks(z: R.Fix, +a: Ro.Talk, +b: Ro.Talk, h: Pt.Mids(z, a, b), +r: {I.s.runs(l0(z), L.Who.one{}) == False{} : Bool}, +n: So(Bool.not(L.Side.hears(G.one(l0(z))))), u: {L.Side.user(L.Link.side(l0(z), L.Who.out{})) == None{} : Maybe<&2, Ro.Say<L.Body>>}) -> G.Asks(l0(z)):
  match z h:
    case R.Fix{+q, +main, +t, +l, +w, +d, +g, +hh, +o, +ns, +names, +bs} Tuple{_, Tuple{+e, Tuple{_, Tuple{_, ow}}}}:
      Tuple{asks.of(L.Link.ask(l), R.Fix{q, main, t, l, w, d, g, hh, o, ns, names, bs}, a, r, e, n, ow), u}

def stuck.of(+y: L.Link, +z: L.Link, ez: {Pp.Launch.link(L.Link.launch(y, L.Who.one{})) == z : L.Link}, r: {I.s.runs(z, L.Who.one{}) == False{} : Bool}, h: G.Alt<So(L.Side.runs(G.one(G.Launch.link(L.Link.launch(y, L.Who.one{}))))), G.Stuck(G.Launch.link(L.Link.launch(y, L.Who.one{})))>) -> G.Stuck(z):
  match h:
    case G.Alt.l{i}:
      +e = {Equal.trans(L.Link, G.Launch.link(L.Link.launch(y, L.Who.one{})), Pp.Launch.link(L.Link.launch(y, L.Who.one{})), z, launched(L.Link.launch(y, L.Who.one{})), ez) : {G.Launch.link(L.Link.launch(y, L.Who.one{})) == z : L.Link}}
      not.runs(G.Stuck(z), G.one(z), (%e : So(L.Side.runs(G.one(_))); i), r)
    case G.Alt.r{i}:
      +e = {Equal.trans(L.Link, G.Launch.link(L.Link.launch(y, L.Who.one{})), Pp.Launch.link(L.Link.launch(y, L.Who.one{})), z, launched(L.Link.launch(y, L.Who.one{})), ez) : {G.Launch.link(L.Link.launch(y, L.Who.one{})) == z : L.Link}}
      %e : G.Stuck(_)
      i

def hears.of(-l: L.Link, h: G.Stuck(l)) -> So(Bool.not(L.Side.hears(G.one(l)))):
  match h:
    case Tuple{_, Tuple{n, _}}:
      n

# The whole step
# --------------

def next.talks(l: L.Link, +d: I.Items(), +t: Ro.Talk, h: Sl.Talks(l, d, t)) -> Sl.Talks(L.Link.next(l, Nil{}), d, t):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      h

def next.places(l: L.Link) -> O.NoOut(O.places(L.Link.next(l, Nil{}))):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Unit{}

def same.next.of(-l: L.Link, -m: L.Link, h: K.P2({L.Link.calls(m) == L.Link.calls(l) : Tu.Calls()}, K.P2({G.one(m) == G.one(l) : L.Side}, {H.has(m) == H.has(l) : L.Dict(U32)}))) -> Same3(l, m):
  match h:
    case Tuple{+c, Tuple{o, k}}:
      Tuple{Om.calls.of(m, l, c), Tuple{Om.has.of(m, l, k), finds.eye(l, m, o, c)}}

def next.sides(l: L.Link) -> K.P2({L.Link.calls(L.Link.next(l, Nil{})) == L.Link.calls(l) : Tu.Calls()}, K.P2({G.one(L.Link.next(l, Nil{})) == G.one(l) : L.Side}, {H.has(L.Link.next(l, Nil{})) == H.has(l) : L.Dict(U32)})):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Tuple{{==}, Tuple{{==}, {==}}}

def same.next(+l: L.Link) -> Same3(l, L.Link.next(l, Nil{})):
  same.next.of(l, L.Link.next(l, Nil{}), next.sides(l))

def rowed(f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +ss: List<&2, Ro.Say<T.Bytes()>>, h: Pt.Starts(f, a, b), e: {Maybe.is_some(&2, Ro.Heard, Ro.Says.hear(ss, True{}, R.Fix.ns(f), R.Fix.t(f))) == True{} : Bool}, u: {Ne.Says.has_user(T.Bytes(), ss) == False{} : Bool}) ->
  Oh.Done(L.Link.next(l0(f), Nil{}), R.Fix.t(f), Sl.said(Pt.named(ss, Sl.heap(f)), L.Link.next(l0(f), Nil{}))):
  match f h:
    case R.Fix{+q, +main, +t, +l, +w, +d, +g, +hh, +o, +ns, +names, +bs} Tuple{Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{+tk, _}}}}, _}, _}:
      +n = {L.Link.next(l, Nil{}) : L.Link}
      Oh.all(ss, t, Ne.Heap{names, bs}, Nil{}, n, d, t, next.talks(l, d, t, tk), ns, n, Tuple{next.places(l), G.Alt.r{Tuple{{==}, Tuple{{==}, {==}}}}}, {==}, u, e)

def finds.no(b: Bool, +p: L.Link, +d: I.Items(), +g: I.Ranks(), +x: L.Link, -y: L.Link, -z: L.Link, +kp: Knows(p, d, g), sp: Sight(p), +q: {Fi.Finds(p) == b : Bool}, e: Pt.Did.act(L.Link.act(p, L.Who.one{}), x), ey: {Pp.Launch.link(L.Link.launch(L.Link.clean(x), L.Who.two{})) == y : L.Link}, ez: {Pp.Launch.link(L.Link.launch(y, L.Who.one{})) == z : L.Link}, r: {I.s.runs(z, L.Who.one{}) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      no.find({True{} == False{} : Bool}, p, d, g, x, y, z, kp, sp, q, e, ey, ez, r)

# the row left the calls and the blocks. l1: l with other places
def quiet(-l1: L.Link, +p: L.Link, s: Same3(l1, p), +l: L.Link, +t: Ro.Talk, +x: L.Link, -y: L.Link, +z: L.Link, +d: I.Items(), +g: I.Ranks(), +kp: Knows(p, d, g), sp: Sight(p), +e1: {Tu.of(l1) == Tu.of(l) : Nat}, +e2: {H.of(l1) == H.of(l) : Nat}, +e3: {Fi.Finds(l1) == Fi.Finds(l) : Bool}, +j: {Oh.waits(t) == False{} : Bool}, +th: O.Home(O.was(p), L.Who.one{}, z),
  +e: Pt.Did.act(L.Link.act(p, L.Who.one{}), x), +ey: {Pp.Launch.link(L.Link.launch(L.Link.clean(x), L.Who.two{})) == y : L.Link}, +ez: {Pp.Launch.link(L.Link.launch(y, L.Who.one{})) == z : L.Link}, +r: {I.s.runs(z, L.Who.one{}) == False{} : Bool},
  +w: Bool, +lv: Left(Tu.of(out(z)), H.of(out(z)), Tu.of(z), H.of(z), w || Fi.Finds(out(z)))) -> Lt(rank(w, out(z)), rank(Oh.waits(t), l)):
  match s:
    case Tuple{s1, Tuple{s2, s3}}:
      +q1 = {Equal.trans(Nat, Tu.of(p), Tu.of(l1), Tu.of(l), s1, e1) : {Tu.of(p) == Tu.of(l) : Nat}}
      +q2 = {Equal.trans(Nat, H.of(p), H.of(l1), H.of(l), s2, e2) : {H.of(p) == H.of(l) : Nat}}
      +q3 = {Equal.trans(Bool, Fi.Finds(p), Fi.Finds(l1), Fi.Finds(l), s3, e3) : {Fi.Finds(p) == Fi.Finds(l) : Bool}}
      ends(out(z), z, l, w || Fi.Finds(out(z)), Oh.waits(t) || Fi.Finds(l), (%q1 : Tu.Le(Tu.of(z), _); Oh.fewer(p, z, th)), Equal.trans(Nat, H.of(z), H.of(p), H.of(l), still(p, z, th), q2),
        (%Equal.sym(Bool, Oh.waits(t), False{}, j) : {_ || Fi.Finds(l) == False{} : Bool}; %q3 : {False{} || _ == False{} : Bool}; finds.no(Fi.Finds(p), p, d, g, x, y, z, kp, sp, {==}, e, ey, ez, r)), lv)

# l: the link before the step
def falls.of(+l: L.Link, +l1: L.Link, +t: Ro.Talk, +p: L.Link, +x: L.Link, +y: L.Link, +z: L.Link, +d: I.Items(), +g: I.Ranks(), +kp: Knows(p, d, g), +sp: Sight(p), +e1: {Tu.of(l1) == Tu.of(l) : Nat}, +e2: {H.of(l1) == H.of(l) : Nat}, +e3: {Fi.Finds(l1) == Fi.Finds(l) : Bool}, dn: Oh.Done(l1, t, p),
  +e: Pt.Did.act(L.Link.act(p, L.Who.one{}), x), +ey: {Pp.Launch.link(L.Link.launch(L.Link.clean(x), L.Who.two{})) == y : L.Link}, +ez: {Pp.Launch.link(L.Link.launch(y, L.Who.one{})) == z : L.Link}, +r: {I.s.runs(z, L.Who.one{}) == False{} : Bool},
  +w: Bool, +lv: Left(Tu.of(out(z)), H.of(out(z)), Tu.of(z), H.of(z), w || Fi.Finds(out(z)))) -> Lt(rank(w, out(z)), rank(Oh.waits(t), l)):
  match dn:
    case Tuple{+gp, G.Alt.l{i}}:
      +th = {through(p, x, y, z, gp, e, ey, ez) : O.Home(O.was(p), L.Who.one{}, z)}
      less.calls(out(z), l, w || Fi.Finds(out(z)), Oh.waits(t) || Fi.Finds(l), K.le.trans(1n+Tu.of(out(z)), 1n+Tu.of(p), Tu.of(l), K.le.trans(Tu.of(out(z)), Tu.of(z), Tu.of(p), le.of(H.of(out(z)), H.of(z), w || Fi.Finds(out(z)), Tu.of(out(z)), Tu.of(z), lv), Oh.fewer(p, z, th)), (%e1 : Tu.Le(1n+Tu.of(p), _); i)))
    case Tuple{+gp, G.Alt.r{Tuple{+i, +j}}}:
      +th = {through(p, x, y, z, gp, e, ey, ez) : O.Home(O.was(p), L.Who.one{}, z)}
      quiet(l1, p, same.all(l1, p, i), l, t, x, y, z, d, g, kp, sp, e1, e2, e3, j, th, e, ey, ez, r, w, lv)

def start(+l: L.Link, +l1: L.Link, +t: Ro.Talk, +p: L.Link, +x: L.Link, +y: L.Link, +z: L.Link, +d: I.Items(), +g: I.Ranks(), +kp: Knows(p, d, g), +sp: Sight(p), s: Same3(l, l1), dn: Oh.Done(l1, t, p),
  +e: Pt.Did.act(L.Link.act(p, L.Who.one{}), x), +ey: {Pp.Launch.link(L.Link.launch(L.Link.clean(x), L.Who.two{})) == y : L.Link}, +ez: {Pp.Launch.link(L.Link.launch(y, L.Who.one{})) == z : L.Link}, +r: {I.s.runs(z, L.Who.one{}) == False{} : Bool},
  +w: Bool, +lv: Left(Tu.of(out(z)), H.of(out(z)), Tu.of(z), H.of(z), w || Fi.Finds(out(z)))) -> Lt(rank(w, out(z)), rank(Oh.waits(t), l)):
  match s:
    case Tuple{+a, Tuple{+b, +c}}:
      falls.of(l, l1, t, p, x, y, z, d, g, kp, sp, a, b, c, dn, e, ey, ez, r, w, lv)

# LAW
def falls(-u: Unit) -> Falls.law(Unit{}):
  +f => +p => +x => +y => +z => +a => +b => +a1 => +b1 => +a2 => +b2 => +a3 => +b3 => +ss => st => he => hu => +ep => mp => kp => sp => +e => +ey => my => ky => ry => +ez => mz => +kz => +rz =>
    +sy = {known(y, a2, b2, my, ky) : Knows(l0(y), R.Fix.d(y), R.Fix.g(y))}
    +sz = {known(z, a3, b3, mz, kz) : Knows(l0(z), R.Fix.d(z), R.Fix.g(z))}
    +sk = {stuck.of(l0(y), l0(z), ez, rz, Gm.start(l0(y))(mine(l0(y), R.Fix.d(y), R.Fix.g(y), sy))(idle(l0(y), R.Fix.d(y), R.Fix.g(y), sy, ry))) : G.Stuck(l0(z))}
    +n = {L.Link.next(l0(f), Nil{}) : L.Link}
    start(l0(f), n, R.Fix.t(f), l0(p), x, l0(y), l0(z), R.Fix.d(p), R.Fix.g(p), known(p, a1, b1, mp, kp), sp, same.next(l0(f)), (%ep : Oh.Done(n, R.Fix.t(f), _); rowed(f, a, b, ss, st, he, hu)), e, ey, ez, rz, Out.waits(L.Link.out_of(l0(z), True{})),
      leaves(l0(z), main.of(l0(z), R.Fix.d(z), R.Fix.g(z), sz), sk, asks(z, a3, b3, kz, rz, hears.of(l0(z), sk), no.word(l0(z), R.Fix.d(z), R.Fix.g(z), sz))))
