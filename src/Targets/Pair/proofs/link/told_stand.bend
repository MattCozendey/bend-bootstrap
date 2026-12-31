# The state of a pair and the state of one role
# =============================================
#
# Mid of pair_state.bend speaks of the whole pair, and told_law.bend of the one role that spoke. Here is the way between them.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../shared/target.bend as T
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ../../nest.bend as Ne
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./gets.bend as Ge
import ./atoms.bend as At
import ./traces.bend as Tc
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./stops.bend as St
import ./free.bend as Fr
import ./tokens.bend as Tk
import ./talks.bend as Ta
import ./rows.bend as R
import ./line.bend as Ln
import ./row_start.bend as Rw
import ./row_cancel.bend as Rc
import ./supply.bend as Su
import ./notes.bend as Nn
import ./room.bend as Rm
import ./aside.bend as As
import ./roles.bend as Rk
import ./says_law.bend as Sl
import ./told_law.bend as Tl
import ./told_last.bend as La
import ./told_ends.bend as Te
import ./told_seat.bend as Se
import ./told.bend as To
import ./told_any.bend as An
import ./pair_state.bend as Ps

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def Say() -> Data:
  Maybe<&2, Ro.Say<L.Body>>

# the role w of f, with the talk u. b: whether it is main
def seen(+f: R.Fix, +w: L.Who, +b: Bool, +u: Ro.Talk) -> R.Fix:
  R.Fix{R.Fix.r(f), b, u, R.Fix.l0(f), w, R.Fix.d(f), R.Fix.g(f), R.Fix.h(f), R.Fix.a(f), R.Fix.ns(f), R.Fix.names(f), R.Fix.b(f)}

# Truths
# ------

def not.no(b: Bool, h: So(Bool.not(b))) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      K.ff({True{} == False{} : Bool}, h)

def no.not(b: Bool, h: {b == False{} : Bool}) -> So(Bool.not(b)):
  %Equal.sym(Bool, b, False{}, h) : So(Bool.not(_))
  {==}

def or.no(a: Bool, -b: Bool, h: {a || b == False{} : Bool}) -> K.P2({a == False{} : Bool}, {b == False{} : Bool}):
  match a:
    case False{}:
      Tuple{{==}, h}
    case True{}:
      K.ft(K.P2({True{} == False{} : Bool}, {b == False{} : Bool}), h)

def eq.refl(+n: U32) -> {U32.is_eq(n, n) == True{} : Bool}:
  At.eq.refl(n)

# a wait is not none and x
def wait.not(+a: Ro.Wait, +x: Ro.Wait, -G: Type, e: {a == Ro.Wait.none{} : Ro.Wait}, h: {a == x : Ro.Wait}, n: {I.Wait.is_asking(x) == True{} : Bool}) -> G:
  K.ff(G, Equal.trans(Bool, False{}, I.Wait.is_asking(x), True{}, Equal.cong(Ro.Wait, Bool, z => I.Wait.is_asking(z), Ro.Wait.none{}, x, Equal.trans(Ro.Wait, Ro.Wait.none{}, a, x, Equal.sym(Ro.Wait, a, Ro.Wait.none{}, e), h)), n))

def role.not(w: L.Who, r: Rk.is.role(w)) -> So(Bool.not(L.Who.is_same(w, L.Who.out{}))):
  match w r:
    case L.Who.one{} _:
      {==}
    case L.Who.two{} _:
      {==}
    case L.Who.out{} x:
      Empty.absurd(So(False{}), x)

def idle.of(s: L.Side, a: {L.Side.runs(s) == False{} : Bool}, b: {L.Side.is_dead(s) == False{} : Bool}) -> So(L.Side.is_idle(s)):
  match s a b:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, False{}} _ _:
      {==}
    case L.Side{+a1, +a2, +a3, +a4, +a5, +a6, +a7, +a8, +a9, +a10, +a11, +a12, True{}, +y} e _:
      K.ft(So(L.Side.is_idle(L.Side{a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, True{}, y})), e)
    case L.Side{+a1, +a2, +a3, +a4, +a5, +a6, +a7, +a8, +a9, +a10, +a11, +a12, False{}, True{}} _ e:
      K.ft(So(L.Side.is_idle(L.Side{a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, False{}, True{}})), e)

def awake.runs(+l: L.Link, +w: L.Who, h: R.Awake(l, w)) -> {I.s.runs(l, w) == False{} : Bool}:
  not.no(I.s.runs(l, w), K.p2.snd(So(Bool.not(I.s.dead(l, w))), So(Bool.not(I.s.runs(l, w))), R.lives.is(L.Link.side(l, w), h)))

def awake.dead(+l: L.Link, +w: L.Who, h: R.Awake(l, w)) -> {I.s.dead(l, w) == False{} : Bool}:
  not.no(I.s.dead(l, w), K.p2.fst(So(Bool.not(I.s.dead(l, w))), So(Bool.not(I.s.runs(l, w))), R.lives.is(L.Link.side(l, w), h)))

# The sizes of the bodies
# -----------------------

type Hq is Data:
  Hq{h: I.Ranks(), b: L.Dict(T.Bytes())}

def size.is(m: Maybe<&2, T.Bytes()>) -> {Maybe.map(&2, T.Bytes(), Nat, bs => Ro.size(bs), m) == Sl.size(m) : Maybe<&2, Nat>}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      {==}

def s.goal(q: Hq, +n: U32) -> Data:
  match q:
    case Hq{+h, +b}:
      {Tr.Tree.get(~Nat, h, n) == Sl.size(Tr.Tree.get(~T.Bytes(), b, n)) : Maybe<&2, Nat>}

def m.goal(q: Hq, +n: U32) -> Data:
  match q:
    case Hq{+h, +b}:
      {Tr.Tree.get(~Nat, h, n) == Maybe.map(&2, T.Bytes(), Nat, bs => Ro.size(bs), Tr.Tree.get(~T.Bytes(), b, n)) : Maybe<&2, Nat>}

def s.know(q: Hq) -> Data:
  Ev.Every(s.goal(q))

def m.know(q: Hq) -> Data:
  Ev.Every(m.goal(q))

def s.each(+q: Hq, +k: m.know(q), +n: U32) -> s.goal(q, n):
  match q k:
    case Hq{+h, +b} +k1:
      Equal.trans(Maybe<&2, Nat>, Tr.Tree.get(~Nat, h, n), Maybe.map(&2, T.Bytes(), Nat, bs => Ro.size(bs), Tr.Tree.get(~T.Bytes(), b, n)), Sl.size(Tr.Tree.get(~T.Bytes(), b, n)), Ev.out(m.goal(Hq{h, b}), k1, n), size.is(Tr.Tree.get(~T.Bytes(), b, n)))

def m.each(+q: Hq, +k: s.know(q), +n: U32) -> m.goal(q, n):
  match q k:
    case Hq{+h, +b} +k1:
      Equal.trans(Maybe<&2, Nat>, Tr.Tree.get(~Nat, h, n), Sl.size(Tr.Tree.get(~T.Bytes(), b, n)), Maybe.map(&2, T.Bytes(), Nat, bs => Ro.size(bs), Tr.Tree.get(~T.Bytes(), b, n)), Ev.out(s.goal(Hq{h, b}), k1, n),
        Equal.sym(Maybe<&2, Nat>, Maybe.map(&2, T.Bytes(), Nat, bs => Ro.size(bs), Tr.Tree.get(~T.Bytes(), b, n)), Sl.size(Tr.Tree.get(~T.Bytes(), b, n)), size.is(Tr.Tree.get(~T.Bytes(), b, n))))

def to.sizes(+h: I.Ranks(), +b: L.Dict(T.Bytes()), +k: m.know(Hq{h, b})) -> s.know(Hq{h, b}):
  Ev.in(~Hq, ~m.know, ~s.goal, ~s.each, Hq{h, b}, k)

def of.sizes(+h: I.Ranks(), +b: L.Dict(T.Bytes()), +k: s.know(Hq{h, b})) -> m.know(Hq{h, b}):
  Ev.in(~Hq, ~s.know, ~m.goal, ~m.each, Hq{h, b}, k)

# Before the message
# ------------------

def stands(+f: R.Fix, +w: L.Who, +b: Bool, +u: Ro.Talk, h: Sl.Stands(f), t: Ta.Talks(R.Fix.l0(f), R.Fix.d(f), w, u)) -> Tl.Stands(seen(f, w, b, u)):
  match h:
    case Tuple{fl, Tuple{bl, Tuple{Tuple{fr, sz}, _}}}:
      Tuple{fl, Tuple{bl, Tuple{Tuple{fr, of.sizes(R.Fix.h(f), R.Fix.b(f), sz)}, t}}}

def awake.out(-f: R.Fix, h: Sl.Stands(f)) -> R.Awake(R.Fix.l0(f), L.Who.out{}):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, a}}}}:
      a

def Sat(+l: L.Link, -d: I.Items(), +v: L.Who, -u: Ro.Talk) -> Data:
  Se.Sat(l, d, v, u)

# w runs. So it is not dead
def Ran(+l: L.Link, +w: L.Who) -> Data:
  K.P2({I.s.runs(l, w) == True{} : Bool}, {I.s.dead(l, w) == False{} : Bool})

def dead.no(a: Bool, +b: Bool, +c: Bool, +e: Bool, +g: Bool, +r: Bool, h: So(Tt.so(a && True{}, Bool.not(b) && (Bool.not(c) && (Bool.not(e) && (Bool.not(g) && Bool.not(r)))))), hr: {r == True{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      K.ff({True{} == False{} : Bool}, (%hr : So(Bool.not(_)); K.and.r(Bool.not(g), Bool.not(r), K.and.r(Bool.not(e), Bool.not(g) && Bool.not(r), K.and.r(Bool.not(c), Bool.not(e) && (Bool.not(g) && Bool.not(r)), K.and.r(Bool.not(b), Bool.not(c) && (Bool.not(e) && (Bool.not(g) && Bool.not(r))), h))))))

def of.runs(+f: R.Fix, +w: L.Who, +hr: {I.s.runs(R.Fix.l0(f), w) == True{} : Bool}, h: Sl.Stands(f)) -> Ran(R.Fix.l0(f), w):
  match h:
    case Tuple{fl, _}:
      +l = {R.Fix.l0(f) : L.Link}
      Tuple{hr, dead.no(I.s.dead(l, w), I.s.cell(l, w, 0, 0), I.s.key(l, w, 0, 0), I.s.open(l, w, 0, 0), I.s.work(l, w, 0), I.s.runs(l, w), Ge.dead(l, R.Fix.d(f), R.Fix.g(f), I.X.none(), Fr.fine.spots(l, Rw.base(f), Nil{}, 0n, 0n, fl), w, 0, 0, 0), hr)}

def sat(+l: L.Link, +d: I.Items(), +w: L.Who, +u: Ro.Talk, h: Ran(l, w), s: Ps.Seat(l, d, w, u)) -> Sat(l, d, w, u):
  match h:
    case Tuple{_, e}:
      Rk.unless.no(I.s.dead(l, w), Sat(l, d, w, u), e, s)

def runs.none(x: L.Wait, y: Ro.Wait, -os: Ro.Table(Ro.Open), -l: L.Link, h: So(I.is.waiting(True{}, x, y, os, l))) -> {y == Ro.Wait.none{} : Ro.Wait}:
  match y:
    case Ro.Wait.none{}:
      {==}
    case Ro.Wait.begin{}:
      K.ff({Ro.Wait.begin{} == Ro.Wait.none{} : Ro.Wait}, h)
    case Ro.Wait.response{}:
      K.ff({Ro.Wait.response{} == Ro.Wait.none{} : Ro.Wait}, h)
    case Ro.Wait.any{+ts}:
      K.ff({Ro.Wait.any{ts} == Ro.Wait.none{} : Ro.Wait}, h)

# the talk of w waits for nothing
def rests(+l: L.Link, +d: I.Items(), +w: L.Who, +u: Ro.Talk, h: Ran(l, w), s: Sat(l, d, w, u)) -> {W.wait(u) == Ro.Wait.none{} : Ro.Wait}:
  match h s:
    case Tuple{+a, _} Tuple{_, +c}:
      runs.none(L.Side.wait(L.Link.side(l, w)), W.wait(u), W.open(u), l, (%a : So(I.is.waiting(_, L.Side.wait(L.Link.side(l, w)), W.wait(u), W.open(u), l)); c))

def ran(+f: R.Fix, +w: L.Who, +b: Bool, +u: Ro.Talk, r: Rk.is.role(w), h: Ran(R.Fix.l0(f), w), hu: Tl.Wordless(R.Fix.l0(f), w), hq: {W.wait(u) == Ro.Wait.none{} : Ro.Wait}, ho: R.Awake(R.Fix.l0(f), L.Who.out{})) -> An.Ran(seen(f, w, b, u)):
  match h:
    case Tuple{_, c}:
      Tuple{hu, Tuple{no.not(I.s.dead(R.Fix.l0(f), w), c), Tuple{role.not(w, r), Tuple{hq, K.p2.fst(So(Bool.not(I.s.dead(R.Fix.l0(f), L.Who.out{}))), So(Bool.not(I.s.runs(R.Fix.l0(f), L.Who.out{}))), R.lives.is(L.Link.side(R.Fix.l0(f), L.Who.out{}), ho))}}}}

# role one has no word when its talk waits for nothing
def word.one(k: Say(), +f: R.Fix, h: Ln.Speaks(f, k), e: {W.wait(R.Fix.t(f)) == Ro.Wait.none{} : Ro.Wait}) -> {k == None{} : Say()}:
  match k h:
    case None{} _:
      {==}
    case Some{Ro.Say.begin{+i}} Tuple{_, Tuple{a, _}}:
      wait.not(W.wait(R.Fix.t(f)), Ro.Wait.begin{}, {Some{Ro.Say.begin{i}} == None{} : Say()}, e, a, {==})
    case Some{Ro.Say.response{+i}} Tuple{_, Tuple{a, _}}:
      wait.not(W.wait(R.Fix.t(f)), Ro.Wait.response{}, {Some{Ro.Say.response{i}} == None{} : Say()}, e, a, {==})
    case Some{Ro.Say.submit{+a, +b}} x:
      Empty.absurd({Some{Ro.Say.submit{a, b}} == None{} : Say()}, x)
    case Some{Ro.Say.cancel{+a}} x:
      Empty.absurd({Some{Ro.Say.cancel{a}} == None{} : Say()}, x)
    case Some{Ro.Say.local{+a}} x:
      Empty.absurd({Some{Ro.Say.local{a}} == None{} : Say()}, x)
    case Some{Ro.Say.value{+a, +b}} x:
      Empty.absurd({Some{Ro.Say.value{a, b}} == None{} : Say()}, x)
    case Some{Ro.Say.evict{+a}} x:
      Empty.absurd({Some{Ro.Say.evict{a}} == None{} : Say()}, x)
    case Some{Ro.Say.welcome{+a}} x:
      Empty.absurd({Some{Ro.Say.welcome{a}} == None{} : Say()}, x)

def none.of(k: Say(), h: {Maybe.is_some(&2, Ro.Say<L.Body>, k) == False{} : Bool}) -> {k == None{} : Say()}:
  match k:
    case None{}:
      {==}
    case Some{+x}:
      K.ft({Some{x} == None{} : Say()}, h)

def word.no(a: Bool, -b: Bool, +m: Bool, -c: Bool, h: So(Tt.so(a || b, m && (False{} && c)))) -> {a == False{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      K.ff({True{} == False{} : Bool}, K.and.r(m, False{}, h))

# role two has never one
def word.two(+f: R.Fix, h: Sl.Stands(f)) -> Tl.Wordless(R.Fix.l0(f), L.Who.two{}):
  match h:
    case Tuple{fl, _}:
      +l = {R.Fix.l0(f) : L.Link}
      none.of(L.Side.user(L.Link.side(l, L.Who.two{})), word.no(I.s.word(l, L.Who.two{}), I.s.waits_user(l, L.Who.two{}) && Bool.not(I.s.runs(l, L.Who.two{})), L.Link.main(l), I.s.waits_user(l, L.Who.two{}),
        Ge.word(l, R.Fix.d(f), R.Fix.g(f), I.X.none(), Fr.fine.spots(l, Rw.base(f), Nil{}, 0n, 0n, fl), L.Who.two{}, 0, 0, 0)))

# The word of the user keeps its bytes
# ------------------------------------

def get.at(x: Maybe<&2, T.Bytes()>, +n: U32, +b: L.Dict(T.Bytes()), +b2: L.Dict(T.Bytes()), +ex: {Tr.Tree.get(~T.Bytes(), b, n) == x : Maybe<&2, T.Bytes()>}, f: {Tr.Tree.get(~T.Bytes(), b, n) == None{} : Maybe<&2, T.Bytes()>} -> {I.times([n], n) == 0n : Nat},
  k: Tc.Few(T.Bytes(), Tr.Tree.get(~T.Bytes(), b, n), Tr.Tree.get(~T.Bytes(), b2, n))) -> {Tr.Tree.get(~T.Bytes(), b2, n) == Tr.Tree.get(~T.Bytes(), b, n) : Maybe<&2, T.Bytes()>}:
  match x:
    case Some{+v}:
      Equal.trans(Maybe<&2, T.Bytes()>, Tr.Tree.get(~T.Bytes(), b2, n), Some{v}, Tr.Tree.get(~T.Bytes(), b, n), (%ex : Tc.Few(T.Bytes(), _, Tr.Tree.get(~T.Bytes(), b2, n)); k), Equal.sym(Maybe<&2, T.Bytes()>, Tr.Tree.get(~T.Bytes(), b, n), Some{v}, ex))
    case None{}:
      K.ff({Tr.Tree.get(~T.Bytes(), b2, n) == Tr.Tree.get(~T.Bytes(), b, n) : Maybe<&2, T.Bytes()>}, Equal.trans(Bool, False{}, U32.is_eq(n, n), True{}, Equal.sym(Bool, U32.is_eq(n, n), False{}, Rm.one.zero(U32.is_eq(n, n), f(ex))), eq.refl(n)))

def word.bytes(k: Say(), +b: L.Dict(T.Bytes()), +b2: L.Dict(T.Bytes()), f: @+n: U32 -> {Tr.Tree.get(~T.Bytes(), b, n) == None{} : Maybe<&2, T.Bytes()>} -> {I.times(I.user.body(k), n) == 0n : Nat}, +e: Ev.Every(n => Tc.Few(T.Bytes(), Tr.Tree.get(~T.Bytes(), b, n), Tr.Tree.get(~T.Bytes(), b2, n)))) -> As.Same.word(k, b, b2):
  match k:
    case Some{Ro.Say.begin{L.Body{+n, _}}}:
      get.at(Tr.Tree.get(~T.Bytes(), b, n), n, b, b2, {==}, f(n), Ev.out(j => Tc.Few(T.Bytes(), Tr.Tree.get(~T.Bytes(), b, j), Tr.Tree.get(~T.Bytes(), b2, j)), e, n))
    case Some{Ro.Say.response{L.Body{+n, _}}}:
      get.at(Tr.Tree.get(~T.Bytes(), b, n), n, b, b2, {==}, f(n), Ev.out(j => Tc.Few(T.Bytes(), Tr.Tree.get(~T.Bytes(), b, j), Tr.Tree.get(~T.Bytes(), b2, j)), e, n))
    case Some{Ro.Say.submit{_, _}}:
      Unit{}
    case Some{Ro.Say.cancel{_}}:
      Unit{}
    case Some{Ro.Say.local{_}}:
      Unit{}
    case Some{Ro.Say.value{_, _}}:
      Unit{}
    case Some{Ro.Say.evict{_}}:
      Unit{}
    case Some{Ro.Say.welcome{_}}:
      Unit{}
    case None{}:
      Unit{}

# a number without bytes is not the body of the word
def word.zero(+f: R.Fix, h: Sl.Stands(f), +n: U32, +e: {Tr.Tree.get(~T.Bytes(), R.Fix.b(f), n) == None{} : Maybe<&2, T.Bytes()>}) -> {I.times(I.user.body(L.Side.user(L.Link.side(R.Fix.l0(f), L.Who.one{}))), n) == 0n : Nat}:
  match h:
    case Tuple{Tuple{_, rs}, Tuple{_, Tuple{Tuple{_, sz}, _}}}:
      +l = {R.Fix.l0(f) : L.Link}
      +hd = {Re.Held{R.Fix.h(f), Nil{}} : Re.Held}
      Rm.user.zero(l, n, Rm.bodies.zero(l, hd, n, Rm.node.of(l, Rw.base(f), hd, 0n, 0n, n, rs), Equal.trans(Maybe<&2, Nat>, Tr.Tree.get(~Nat, R.Fix.h(f), n), Sl.size(Tr.Tree.get(~T.Bytes(), R.Fix.b(f), n)), None{}, Ev.out(s.goal(Hq{R.Fix.h(f), R.Fix.b(f)}), sz, n),
        Equal.cong(Maybe<&2, T.Bytes()>, Maybe<&2, Nat>, z => Sl.size(z), Tr.Tree.get(~T.Bytes(), R.Fix.b(f), n), None{}, e))))

# The rules of a message
# ----------------------

def silent.main(-A: Type, -G: Type, h: {False{} == True{} : Bool} & A) -> G:
  match h:
    case Tuple{a, _}:
      K.ff(G, a)

def silent.end(s: Ro.Spot, +q: Tl.Body(), +r: Ro.Run, -next: Nn.Talks(), -G: Type, h: Sigma<Ro.Talk, v => Tl.Ends(Ro.Last.ask{s}, r, False{}, q, v, next)>) -> G:
  match s h:
    case Ro.Spot{_, +n} Tuple{+v, b}:
      silent.main(Sigma<T.Bytes(), k => Sigma<List<&2, Nat>, ns => {Ro.Bytes.exact(q, n) == Some{k} : Tl.Body()} & Tl.Gives(r, W.asked(v), k, ns) & next(La.waited(v, Ro.Wait.response{}, List.append(&2, T.Bytes(), W.asked(v), [k])))>>, G, Te.ask.rule(r, False{}, v, Ro.Bytes.exact(q, n), next, b))

# a helper does not ask
def silent(+ns: Nn.Notes(), +s: Ro.Spot, +q: Tl.Body(), -ps: List<&2, Tl.Piece>, +r: Ro.Run, +names: Bo.Names, +t: Ro.Talk, -next: Nn.Talks(), -G: Type, h: Tl.Right(Tl.Message{ps, ns, Ro.Last.ask{s}, q}, r, False{}, names, t, next)) -> G:
  match h:
    case Tuple{+x, Tuple{_, b}}:
      silent.end(s, q, r, next, G, To.notes.end(ns, r, False{}, Nn.under(t, x), v => Tl.Ends(Ro.Last.ask{s}, r, False{}, q, v, next), To.under.next(t, x, u => Ro.Notes.are_right(ns, r, False{}, u, v => Tl.Ends(Ro.Last.ask{s}, r, False{}, q, v, next)), b)))

# It asks only when the last request is said
# ------------------------------------------

def owes.none(k: Maybe<&2, L.Body>, +f: R.Fix, +a: Ro.Talk, e: {W.wait(a) == Ro.Wait.none{} : Ro.Wait}, h: Ps.Owes(f, a, k)) -> K.P2({k == None{} : Maybe<&2, L.Body>}, W.Asked(R.Fix.l0(f), a, R.Fix.t(f))):
  match k h:
    case None{} h1:
      Tuple{{==}, h1}
    case Some{L.Body{+n, +sz}} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{w, _}}}}}}}}:
      wait.not(W.wait(a), Ro.Wait.response{}, K.P2({Some{L.Body{n, sz}} == None{} : Maybe<&2, L.Body>}, W.Asked(R.Fix.l0(f), a, R.Fix.t(f))), e, w, {==})
