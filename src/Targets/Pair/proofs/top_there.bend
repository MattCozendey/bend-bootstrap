# The bodies of a row that starts are in the heap
# ===============================================
#
# LAW there: There.law. The blocks of a row are those of the link (link/there_line.bend), and the word of the user is in the state (pair_parts.bend, Good).

import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/proofs/kit.bend as K
import ../../shared/target.bend as T
import ../role.bend as Ro
import ../link.bend as L
import ../nest.bend as N
import ./top_facts.bend as Fa
import ./top_test.bend as Te
import ./top_two.bend as To
import ./link/inv.bend as I
import ./link/whole.bend as W
import ./link/every.bend as Ev
import ./link/rest.bend as Re
import ./link/free.bend as Fr
import ./link/wake.bend as Wa
import ./link/rows.bend as R
import ./link/row_start.bend as Rw
import ./link/roles.bend as Rk
import ./link/says_law.bend as Sl
import ./link/sizes.bend as Sz
import ./link/there.bend as Th
import ./link/there_tally.bend as Ta
import ./link/there_line.bend as Tl
import ./link/tally_evict.bend as Tv
import ./link/pair_heap.bend as Ph
import ./link/pair_free.bend as Pr
import ./link/pair_fit.bend as Pf
import ./link/pair_state.bend as Ps
import ./link/pair_parts.bend as Pp

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def Heap() -> Data:
  N.Heap<T.Bytes()>

def Say() -> Data:
  Ro.Say<L.Body>

def Bs() -> Data:
  L.Dict(T.Bytes())

# The blocks of the link
# ----------------------

def reads.at(m: Te.MB(), +n: Nat, e: {Some{n} == Sl.size(m) : Maybe<&2, Nat>}) -> So(Te.reads(m, n)):
  match m e:
    case None{} e1: K.none.some(Nat, So(False{}), n, Equal.sym(Maybe<&2, Nat>, Some{n}, None{}, e1))
    case Some{+bs} e1:
      %K.some.inj(Nat, n, Ro.size(bs), e1) : So(Nat.is_eq(_, n))
      K.eq.refl(n)

def shape.at(x: Maybe<&2, L.Shape>, +names: L.Supply, +b: Bs(), +n: U32, +z: Maybe<&2, Nat>, -u: Nat, a: W.Node.is(x, z, u), e: {z == Sl.size(Tr.Tree.get(~T.Bytes(), b, n)) : Maybe<&2, Nat>}) -> Th.Shape.there(N.Heap{names, b}, n, x):
  match x a:
    case None{} _: Unit{}
    case Some{+y} Tuple{_, k}:
      reads.at(Tr.Tree.get(~T.Bytes(), b, n), W.Shape.size(y), Equal.trans(Maybe<&2, Nat>, Some{W.Shape.size(y)}, z, Sl.size(Tr.Tree.get(~T.Bytes(), b, n)), Equal.sym(Maybe<&2, Nat>, z, Some{W.Shape.size(y)}, k), e))

def goal(q: Pf.Fq, +n: U32) -> Data:
  match q:
    case Pf.Fq{l, names, b, _}: Th.Shape.there(N.Heap{names, b}, n, I.shape(l, n))

def each(+q: Pf.Fq, +h: Pf.fit.know(q), +n: U32) -> goal(q, n):
  match q h:
    case Pf.Fq{+l, +names, +b, +z} Tuple{+a, +s}:
      shape.at(I.shape(l, n), names, b, n, Tr.Tree.get(~Nat, z, n), Re.others(Re.seen(l), Re.owed(Ph.H(z), Re.users(l, n), n), n), Pf.node.fst(l, z, n, Ev.out(j => Re.Node.of(Re.seen(l), Re.users(l, j), Ph.H(z), j), a, n)),
        Ev.out(j => {Tr.Tree.get(~Nat, z, j) == Sl.size(Tr.Tree.get(~T.Bytes(), b, j)) : Maybe<&2, Nat>}, s, n))

def shapes(+l: L.Link, +names: L.Supply, +b: Bs(), +z: I.Ranks(), +a: Ph.Nodes(l, z), +s: Ph.Sizes(b, z)) -> Th.Shapes.there(N.Heap{names, b}, l):
  Ev.in(~Pf.Fq, ~Pf.fit.know, ~goal, ~each, Pf.Fq{l, names, b, z}, (a, s))

# The word of the user
# --------------------

def Spoken(+h: Heap(), u: Maybe<&2, Say()>) -> Data:
  match u:
    case Some{s}: So(To.say(s, h))
    case None{}: Unit

def none.word(-h: Heap(), +u: Maybe<&2, Say()>, e: {u == None{} : Maybe<&2, Say()>}) -> Spoken(h, u):
  %Equal.sym(Maybe<&2, Say()>, u, None{}, e) : Spoken(h, _)
  Unit{}

def exact(m: Te.MB(), +n: Nat, a: So(Maybe.is_some(&2, T.Bytes(), m)), e: {Ro.size(Maybe.default(&2, T.Bytes(), m, Nil{})) == n : Nat}) -> So(Te.reads(m, n)):
  match m a e:
    case Some{+bs} _ e1:
      %e1 : So(Nat.is_eq(Ro.size(bs), _))
      K.eq.refl(Ro.size(bs))
    case None{} no _: K.ff(So(False{}), no)

def word.at(u: Maybe<&2, Say()>, +names: L.Supply, +b: Bs(), yes: @+n: U32 -> @+a: {I.user.body(u) == [n] : L.Us()} -> So(L.Dict.has(~T.Bytes(), b, n)), h: Sz.Word.fits(N.Heap{names, b}, u)) -> Spoken(N.Heap{names, b}, u):
  match u yes h:
    case None{} _ _: Unit{}
    case Some{Ro.Say.begin{L.Body{+n, +size}}} y e: exact(Tr.Tree.get(~T.Bytes(), b, n), size, y(n)({==}), e)
    case Some{Ro.Say.response{L.Body{+n, +size}}} y e: exact(Tr.Tree.get(~T.Bytes(), b, n), size, y(n)({==}), e)
    case Some{Ro.Say.submit{+t, +x}} _ e: K.none.some(Say(), Spoken(N.Heap{names, b}, Some{Ro.Say.submit{t, x}}), Ro.Say.submit{t, x}, Equal.sym(Maybe<&2, Say()>, Some{Ro.Say.submit{t, x}}, None{}, e))
    case Some{Ro.Say.value{+t, +x}} _ e: K.none.some(Say(), Spoken(N.Heap{names, b}, Some{Ro.Say.value{t, x}}), Ro.Say.value{t, x}, Equal.sym(Maybe<&2, Say()>, Some{Ro.Say.value{t, x}}, None{}, e))
    case Some{Ro.Say.cancel{_}} _ _: {==}
    case Some{Ro.Say.local{_}} _ _: {==}
    case Some{Ro.Say.evict{_}} _ _: {==}
    case Some{Ro.Say.welcome{_}} _ _: {==}

def word(w: L.Who, hw: Rk.is.role(w), +l: L.Link, +names: L.Supply, +b: Bs(), +d: I.Items(), +g: I.Ranks(), +z: I.Ranks(), +f: Pr.Fine(l, d, g, z), +a: Ph.Nodes(l, z), +s: Ph.Sizes(b, z), h: Sz.Word.fits(N.Heap{names, b}, L.Side.user(L.Link.side(l, L.Who.one{})))) ->
  Spoken(N.Heap{names, b}, L.Side.user(L.Link.side(l, w))):
  match w hw:
    case L.Who.one{} _: word.at(L.Side.user(L.Link.side(l, L.Who.one{})), names, b, +n => +hu => Pf.used.word(l, z, b, n, hu, Ev.out(j => Re.Node.of(Re.seen(l), Re.users(l, j), Ph.H(z), j), a, n), Ev.out(j => {Tr.Tree.get(~Nat, z, j) == Sl.size(Tr.Tree.get(~T.Bytes(), b, j)) : Maybe<&2, Nat>}, s, n)), h)
    case L.Who.two{} _: none.word(N.Heap{names, b}, L.Side.user(L.Link.side(l, L.Who.two{})), Rw.heard.main(l, L.Who.two{}, d, g, I.X.none(), Fr.fine.spots(l, Wa.plain(d, g, Ph.H(z)), Nil{}, 0n, 0n, f)))
    case L.Who.out{} no: Empty.absurd(Spoken(N.Heap{names, b}, L.Side.user(L.Link.side(l, L.Who.out{}))), no)

# The commands
# ------------

def Odd(+h: Heap(), p: L.Put) -> Data:
  match p:
    case L.Put.say{s}: So(To.say(s, h))
    case _: Unit

def Odds(+h: Heap(), ps: Ta.Puts()) -> Data:
  match ps:
    case Nil{}: Unit
    case Con{p, rest}: K.P2(Odd(h, p), Odds(h, rest))

def other(p: L.Put, -rest: Ta.Puts(), -h: Heap(), a: Odds(h, Ta.other(p, rest))) -> K.P2(Odd(h, p), Odds(h, rest)):
  match p:
    case L.Put.say{_}: a
    case L.Put.evict{_}: a
    case L.Put.call{_, _, _, _}: (Unit{}, a)
    case L.Put.stop{_}: (Unit{}, a)
    case L.Put.value{_, _, _}: (Unit{}, a)
    case L.Put.local{_}: (Unit{}, a)

def odds.then(-p: L.Put, -rest: Ta.Puts(), -os: Ta.Puts(), -h: Heap(), a: K.P2(Odd(h, p), Odds(h, os)), ih: Odds(h, os) -> Odds(h, rest)) -> Odds(h, Con{p, rest}):
  match a:
    case Tuple{b, c}: (b, ih(c))

def odds(ps: Ta.Puts(), -h: Heap(), a: Odds(h, Ta.others(ps))) -> Odds(h, ps):
  match ps:
    case Nil{}: Unit{}
    case Con{+p, +rest}: odds.then(p, rest, Ta.others(rest), h, other(p, Ta.others(rest), h, a), b => odds(rest, h, b))

def odds.word(u: Maybe<&2, Say()>, -h: Heap(), f: Spoken(h, u)) -> Odds(h, Tl.words(u)):
  match u f:
    case Some{_} f1: (f1, Unit{})
    case None{} _: Unit{}

def slices(ss: Ta.Slices(), +h: Heap(), f: Ta.Fits(h, ss)) -> So(To.slices(ss, h)):
  match ss f:
    case Nil{} _: {==}
    case Con{Ro.Slice{_, _, L.Body{+n, +size}}, +rest} Tuple{a, b}: K.and.i(To.body(L.Body{n, size}, h), To.slices(rest, h), a, slices(rest, h, b))

def put(p: L.Put, +h: Heap(), f: Ta.Fits(h, Ta.Put.slices(p)), g: Odd(h, p)) -> So(To.say(L.Put.say(p), h)):
  match p f g:
    case L.Put.say{_} _ g1: g1
    case L.Put.call{_, _, _, +ss} f1 _: slices(ss, h, f1)
    case L.Put.value{_, _, +ss} f1 _: slices(ss, h, f1)
    case L.Put.stop{_} _ _: {==}
    case L.Put.local{_} _ _: {==}
    case L.Put.evict{_} _ _: {==}

def puts(ps: Ta.Puts(), +rows: List<&2, Say()>, +h: Heap(), f: Ta.Loads.fit(h, ps), g: Odds(h, ps), r: So(To.says(rows, h))) -> So(To.says(L.Puts.says(ps, rows), h)):
  match ps f g:
    case Nil{} _ _: r
    case Con{+p, +rest} Tuple{a, b} Tuple{c, d}: puts(rest, Con{L.Put.say(p), rows}, h, b, d, K.and.i(To.say(L.Put.say(p), h), To.says(rows, h), put(p, h, a, c), r))

def evicted(ks: L.Us(), +rev: Ta.Puts(), +h: Heap(), f: Ta.Loads.fit(h, rev), g: Odds(h, rev)) -> So(To.says(L.Puts.says(L.Puts.evict(ks, rev), Nil{}), h)):
  match ks:
    case Nil{}: puts(rev, Nil{}, h, f, g, {==})
    case Con{+k, +rest}: puts(Con{L.Put.evict{Con{k, rest}}, rev}, Nil{}, h, (Unit{}, f), (Unit{}, g), {==})

# The row
# -------

def start.if(y: L.Line, +l: L.Link, +m: L.Link, +rev: Ta.Puts(), +room: Nat, +u: Maybe<&2, Say()>, +w: L.Who, +h: Heap(), fu: Spoken(h, u), -cap: Nat, a: Ta.Tally(h, Tl.Begin(l, cap, u), L.Line{m, rev, room, True{}}), b: Tv.Evicts(m, rev, room, y)) -> So(To.launch(L.Line.start.if(True{}, y, w), h)):
  match y a b:
    case L.Line{+k, +rev2, +room2, _} Tuple{_, Tuple{_, Tuple{_, Tuple{+e, f}}}} Tuple{_, Tuple{_, Tuple{+ks, Tuple{+ek, _}}}}:
      %Equal.sym(Ta.Puts(), rev2, L.Puts.evict(ks, rev), ek) : So(To.says(L.Puts.says(_, Nil{}), h))
      evicted(ks, rev, h, f, odds(rev, h, (%Equal.sym(Ta.Puts(), Ta.others(rev), Tl.words(u), e) : Odds(h, _); odds.word(u, h, fu))))

def start(x: L.Line, +l: L.Link, +u: Maybe<&2, Say()>, +w: L.Who, +h: Heap(), fu: Spoken(h, u), -cap: Nat, a: Ta.Tally(h, Tl.Begin(l, cap, u), x)) -> So(To.launch(L.Line.start(x, w), h)):
  match x a:
    case L.Line{+m, +rev, +room, True{}} a1: start.if(L.Line.evict(L.Line{m, rev, room, True{}}, w), l, m, rev, room, u, w, h, fu, cap, a1, Tv.evict(m, rev, room, True{}, w))
    case L.Line{_, _, _, False{}} _: {==}

def launch.if(b: Bool, +l: L.Link, +w: L.Who, +h: Heap(), +f: Th.Shapes.there(h, l), fu: Spoken(h, L.Side.user(L.Link.side(l, w)))) -> So(To.launch(L.Link.launch.if(b, l, w), h)):
  match b:
    case True{}:
      +o = {L.Wait.is_none(L.Side.wait(L.Link.side(l, w))) : Bool}
      start(L.Link.line(w, L.Line{l, Nil{}, L.Link.cap(l), o}), l, L.Side.user(L.Link.side(l, w)), w, h, fu, L.Link.cap(l), Tl.line(l, w, L.Link.cap(l), o, h, f))
    case False{}: {==}

def launch(+w: L.Who, hw: Rk.is.role(w), +l: L.Link, +names: L.Supply, +b: Bs(), +d: I.Items(), +g: I.Ranks(), +z: I.Ranks(), +f: Pr.Fine(l, d, g, z), +s: Ph.Sizes(b, z), h: Sz.Word.fits(N.Heap{names, b}, L.Side.user(L.Link.side(l, L.Who.one{})))) -> So(To.launch(L.Link.launch(l, w), N.Heap{names, b})):
  +a = {Pr.nodes.of(l, d, g, z, f) : Ph.Nodes(l, z)}
  launch.if(L.Link.is_ready(l, w), l, w, N.Heap{names, b}, shapes(l, names, b, z, a, s), word(w, hw, l, names, b, d, g, z, f, a, s, h))

def good(e: Pp.Env, +t: Ro.Talk, +l: L.Link, h: Heap(), +a: Ro.Talk, +b: Ro.Talk, +w: L.Who, hw: Rk.is.role(w), k: Pp.Good(e, t, l, h, a, b)) -> So(To.launch(L.Link.launch(l, w), h)):
  match e h k:
    case Pp.Env{+r, +main, +ns, +u} N.Heap{+names, +b0} Tuple{+d, Tuple{+g, Tuple{+z, Tuple{+o, Tuple{Tuple{Tuple{_, Tuple{Tuple{+fl, Tuple{_, Tuple{Tuple{_, hs}, _}}}, _}}, _}, Tuple{_, hu}}}}}}: launch(w, hw, l, names, b0, d, g, z, fl, hs, hu)

# the bodies of a row that starts are in the heap, with their sizes
def There.law() -> Type:
  @+e: Pp.Env -> @+t: Ro.Talk -> @+l: L.Link -> @+h: Pp.Heap() -> @+a: Ro.Talk -> @+b: Ro.Talk -> @+w: L.Who -> Rk.is.role(w) -> Pp.Good(e, t, l, h, a, b) -> Fa.Launch.is_there(L.Link.launch(l, w), h)

# LAW
def proven() -> There.law():
  +e => +t => +l => +h => +a => +b => +w => hw => k => To.launch.sound(L.Link.launch(l, w), h, good(e, t, l, h, a, b, w, hw, k))
