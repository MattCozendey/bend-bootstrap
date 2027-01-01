# The word of the user starts main
# ================================
#
# For a step without a take: its row has the word of the user, and main waits for it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./goes.bend as G
import ./goes_main.bend as M
import ./goes_row.bend as R
import ./goes_due.bend as Gd

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# LAW
def Word.law(+l: L.Link) -> Type:
  So(L.Side.is_idle(G.one(l))) -> So(I.is_user(L.Side.wait(G.one(l)))) -> So(Maybe.is_some(&2, Ro.Say<L.Body>, L.Side.user(G.one(l)))) ->
    So(L.Side.runs(G.one(G.Launch.link(L.Link.launch(l, L.Who.one{})))))

def hears(s: L.Side, w: So(I.is_user(L.Side.wait(s))), u: So(Maybe.is_some(&2, Ro.Say<L.Body>, L.Side.user(s)))) -> So(L.Side.hears(s)):
  match s:
    case L.Side{_, _, _, _, _, L.Wait.user{}, _, _, _, _, _, _, _, _}:
      u
    case L.Side{+a1, +a2, +a3, +a4, +a5, L.Wait.none{}, +a7, +a8, +a9, +b1, +b2, +b3, +b4, +b5}:
      K.ff(So(L.Side.hears(L.Side{a1, a2, a3, a4, a5, L.Wait.none{}, a7, a8, a9, b1, b2, b3, b4, b5})), w)
    case L.Side{+a1, +a2, +a3, +a4, +a5, L.Wait.any{}, +a7, +a8, +a9, +b1, +b2, +b3, +b4, +b5}:
      K.ff(So(L.Side.hears(L.Side{a1, a2, a3, a4, a5, L.Wait.any{}, a7, a8, a9, b1, b2, b3, b4, b5})), w)
    case L.Side{+a1, +a2, +a3, +a4, +a5, L.Wait.named{+c1, +c2}, +a7, +a8, +a9, +b1, +b2, +b3, +b4, +b5}:
      K.ff(So(L.Side.hears(L.Side{a1, a2, a3, a4, a5, L.Wait.named{c1, c2}, a7, a8, a9, b1, b2, b3, b4, b5})), w)

def rowed(u: Maybe<&2, Ro.Say<L.Body>>, +b: Bool, +l: L.Link, +cap: Nat, +fs: L.Us(), +n: L.News, h: So(Maybe.is_some(&2, Ro.Say<L.Body>, u))) ->
  So(L.Side.runs(G.one(G.Launch.link(L.Line.start(L.Went.first(L.Line.go(fs, L.What.answer{}, L.Who.one{}, L.Line.user(L.Line{M.quieted(l), Nil{}, cap, b}, u)), L.Who.one{}, n), L.Who.one{}))))):
  match u:
    case Some{+s}:
      +x = {L.Line{L.Link.gone_too(M.quieted(l), L.Say.body(s)), [L.Put.say{s}], cap, True{}} : L.Line}
      +g = {L.Line.go(fs, L.What.answer{}, L.Who.one{}, x) : L.Went}
      M.over.runs(L.Went.first(g, L.Who.one{}, n), R.first.over(g, L.Who.one{}, n, R.go.over(fs, L.What.answer{}, L.Who.one{}, x, {==})))
    case None{}:
      K.ff(So(L.Side.runs(G.one(G.Launch.link(L.Line.start(L.Went.first(L.Line.go(fs, L.What.answer{}, L.Who.one{}, L.Line{M.quieted(l), Nil{}, cap, b}), L.Who.one{}, n), L.Who.one{}))))), h)

# LAW
def word(+l: L.Link) -> Word.law(l):
  i => w => +u =>
    +s = G.one(l)
    +k = {L.Wait.is_none(L.Side.wait(s)) && ((L.Link.main(l) && True{}) || Nat.is_lt(0n, L.Side.count(s))) : Bool}
    %Equal.sym(Bool, L.Link.is_ready(l, L.Who.one{}), True{}, Gd.ready(L.Side.is_idle(s), L.Side.hears(s), k, i, hears(s, w, u))) : So(L.Side.runs(G.one(G.Launch.link(L.Link.launch.if(_, l, L.Who.one{})))))
    rowed(L.Side.user(s), L.Wait.is_none(L.Side.wait(s)), l, L.Link.cap(l), L.Side.first(s), L.Side.news(s), u)
