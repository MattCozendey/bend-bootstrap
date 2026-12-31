# A new offer of a role, before somebody gets it
# ==============================================
#
# The call is there with its ticket, its node has one user more, and its parent lists it. It is still to be given to somebody.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/taut.bend as Tt
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./gets.bend as Ge
import ./keys.bend as Ks
import ./supply.bend as Su
import ./atoms.bend as At
import ./totals.bend as To
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./stops.bend as St
import ./free.bend as Fr
import ./lag.bend as La
import ./lag_key.bend as Lk
import ./block_link.bend as Bk
import ./new_call.bend as Nc
import ./build.bend as Nb
import ./told_came.bend as Tcm
import ./told_hang.bend as Thg

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def M(d: I.Items(), g: I.Ranks(), h: Re.Held, zs: L.Us(), ps: L.Us(), ov: Maybe<&2, L.Who>, di: I.Due) -> St.Mid:
  St.Mid{d, g, h, zs, Nil{}, Nil{}, ps, Nil{}, ov, di}

def X0(ov: Maybe<&2, L.Who>, di: I.Due) -> I.X:
  I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, ov, di}

def counted.is(l: L.Link, -x: L.Call) -> {Nb.born(l, L.Supply.take(L.Link.names(l)), Nc.number(l), x) == Nc.counted(l, x) : L.Link}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def opened(+a: L.Link, +w: L.Who, +t: U32, +c: U32) -> L.Link:
  L.Link.set(a, w, L.Side.with_open(L.Link.side(a, w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(a, w)), t, c)))

# What a role says of the new call
# --------------------------------

# c: its number
def Facts(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +c: U32, +w: L.Who, +t: U32, +node: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, ov: Maybe<&2, L.Who>, di: I.Due) -> Data:
  K.P2(Ev.Every(j => So(Bool.not(I.s.open(l, w, t, j)))), K.P2(So(Bool.not(I.s.dead(l, w))), K.P2(So(Maybe.is_some(&2, Pa.Offer, Ro.Item.offer(I.item(d, node)))), K.P2(So(I.l.node(l, node)), K.P2(So(I.s.runs(l, w) || I.x.over(X0(ov, di), w)),
    K.P2(Ev.Every(j => So(Tt.so(I.is_at(under, j), I.c.at(l, j, w) || I.c.stop(l, j, w)))), K.P2(Ev.Every(j => So(Tt.so(I.is_at(under, j), I.g.less(g, j, c)))),
      K.P2(So(Bool.not(L.Who.is_same(w, L.Who.out{})) && (Tt.same(Maybe.is_some(&2, U32, root), Bool.not(L.Link.main(l))) && Tt.same(Maybe.is_some(&2, U32, under), Bool.not(L.Link.main(l) && L.Who.is_same(w, L.Who.one{}))))),
        Ev.Every(k => Ev.Every(r => So(Tt.so(I.is_at(under, k), Tt.same(I.is_at(root, r), Tt.pick(I.c.from(l, k, L.Who.out{}), U32.is_eq(k, r), I.c.root(l, k, r)))))))))))))))

def one(under: Maybe<&2, U32>) -> Nat:
  Nat.add(I.one_if(Maybe.is_some(&2, U32, under)), 0n)

# LAW: the call is there, and its node has a user that is still to be counted
def coming(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: Re.Held, +ov: Maybe<&2, L.Who>, +di: I.Due, +w: L.Who, +t: U32, +node: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +no: Su.Fa(L.Link.is_full(l)), hf: Facts(l, d, g, Nc.number(l), w, t, node, under, root, ov, di), f: St.Fine(l, M(d, g, h, Nil{}, Nil{}, ov, di), Nil{}, 0n, 0n)) ->
  Bk.Near(Nc.came(l, w, t, Lk.new(node, w, t, under, root)), M(d, g, h, [Nc.number(l)], [Nc.number(l)], ov, di), one(under), 0n, [node]):
  match hf f:
    case Tuple{+ht, Tuple{+hd, Tuple{+ho, Tuple{+hn, Tuple{+hv, Tuple{+hu, Tuple{+hg, Tuple{+hw, +hr}}}}}}}} Tuple{+old, Tuple{+b, +fi}}:
      +x = {Lk.new(node, w, t, under, root) : L.Call}
      +c = {Nc.number(l) : U32}
      +a = {Nc.counted(l, x) : L.Link}
      +s0 = {L.Supply.take(L.Link.names(l)) : L.Supply}
      +sa = {L.Side.with_open(L.Link.side(a, w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(a, w)), t, c)) : L.Side}
      +m = {L.Link.set(a, w, sa) : L.Link}
      +es = {Nc.names.is(l) : {Re.spare(Re.seen(l)) == L.Link.names(l) : L.Supply}}
      +nh = {(%es : Su.Fa(L.Dict.has(~L.Call, L.Link.calls(l), L.Supply.next(_))); Su.next(~L.Call, Re.spare(Re.seen(l)), L.Link.calls(l), Nc.free.of(l, h, 0n, b))) : Su.Fa(I.c.has(l, c))}
      +ga = {Rs.fitted.same(l, a, L.Link.side(l, L.Who.one{}), Nc.counted.side(l, x, L.Who.one{}), Nc.counted.side(l, x, L.Who.two{}), Nc.counted.side(l, x, L.Who.out{}), fi) : Rs.Fitted(a)}
      Tuple{(%counted.is(l, x) : W.Spots(y => I.Local(opened(_, w, t, c), d, g, I.X{Nil{}, [c], Nil{}, Nil{}, [c], Nil{}, ov, di}, y));
            Tcm.told_came(l, d, g, c, s0, node, w, t, under, root, ov, di, old, Nc.not.has(I.c.has(l, c), nh), ht, hd, ho, hn, hv, hu, hg, hw, hr)),
        Tuple{(%Equal.sym(Re.Seen, Re.seen(m), Lk.taken(Re.seen(l)), Equal.trans(Re.Seen, Re.seen(m), Re.seen(a), Lk.taken(Re.seen(l)), Re.set.seen(a, w, sa, Nc.kept.open(L.Link.side(a, w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(a, w)), t, c))), Nc.counted.seen(l, x))) : La.Behind(_, L.Link.calls(m), h, one(under), 0n, [node]);
            %Equal.sym(L.Dict(L.Call), L.Link.calls(m), Tr.Tree.add(~L.Call, L.Link.calls(l), c, x), Equal.trans(L.Dict(L.Call), L.Link.calls(m), L.Link.calls(a), Tr.Tree.add(~L.Call, L.Link.calls(l), c, x), At.set.calls(a, w, sa), Nc.counted.calls(l, x))) : La.Behind(Lk.taken(Re.seen(l)), _, h, one(under), 0n, [node]);
            Lk.call(Re.seen(l), L.Link.calls(l), h, 0n, 0n, c, node, w, t, under, root, Equal.cong(L.Supply, U32, z => L.Supply.next(z), Re.spare(Re.seen(l)), L.Link.names(l), es), Nc.none.get(I.call(l, c), nh), Nc.node.seen(l, node, hn),
              (%Equal.sym(L.Supply, Re.spare(Re.seen(l)), L.Link.names(l), es) : Su.Fa(L.Supply.is_full(_)); no), b)),
          Rs.fitted.set(a, w, sa, Nc.fits.open(L.Link.side(a, w), t, c, Rs.fitted.at(a, w, ga)), ga)}}

# Its parent lists it
# -------------------

def count.add(+t: L.Marks(), +c: U32) -> {Nat.add(1n, W.count(~Unit, t)) == Nat.add(To.had(~Unit, ~W.one(~Unit), Tr.Tree.get(~Unit, t, c), 0), W.count(~Unit, L.Marks.add(t, c))) : Nat}:
  To.add(~Unit, ~W.one(~Unit), t, c, Unit{}, 0)

def step.le(+a: Nat, +a2: Nat, +b: Nat, +u: Nat, e: {Nat.add(1n, a) == Nat.add(u, a2) : Nat}) -> Li.Le(Nat.add(Nat.add(a2, b), Nat.add(0n, 0n)), Nat.add(Nat.add(a, b), Nat.add(1n, 0n))):
  Li.le([a, a2, b, u], [Li.Two{Li.E.a{Li.E.v{3n}, Li.E.v{1n}}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}], Li.E.a{Li.E.a{Li.E.v{1n}, Li.E.v{2n}}, Li.E.a{Li.E.k{0n}, Li.E.k{0n}}}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.k{1n}, Li.E.k{0n}}},
    Tuple{Re.le.eq(Nat.add(u, a2), Nat.add(1n, a), Equal.sym(Nat, Nat.add(1n, a), Nat.add(u, a2), e)), Unit{}}, {==})

def fits(+parts: L.Marks(), -away: L.Marks(), +c: U32, h: K.P2(Ks.Fit(Unit, parts), Ks.Fit(Unit, away))) -> K.P2(Ks.Fit(Unit, L.Marks.add(parts, c)), Ks.Fit(Unit, away)):
  match h:
    case Tuple{a, b}:
      Tuple{Ks.fit.add(~Unit, parts, c, Unit{}, a), b}

def rest.part.at(m: Maybe<&2, L.Call>, +l: L.Link, +k: U32, +c: U32, +h: Re.Held, +hm: {I.call(l, k) == m : Maybe<&2, L.Call>}, hs: So(Maybe.is_some(&2, L.Call, m)), +r: Rs.Rest(l, h, 1n, 0n)) ->
  Rs.Rest(L.Link.edit.if(Maybe.is_some(&2, L.Call, m), l, k, Nb.part.f(c, Maybe.default(&2, L.Call, m, L.Call.none()))), h, 0n, 0n):
  match m:
    case Some{L.Call{+node, +w, +t, +under, +root, +is_open, +runs, +ans, +parts, +away}}:
      +x = {L.Call{node, w, t, under, root, is_open, runs, ans, parts, away} : L.Call}
      Rs.rest.put(l, h, k, x, Nb.part.f(c, x), 1n, 0n, 0n, 0n, hm, {==}, fits(parts, away, c, Rs.fits.of(l, h, 1n, 0n, k, x, hm, r)),
        step.le(W.count(~Unit, parts), W.count(~Unit, L.Marks.add(parts, c)), I.one_if(is_open && Maybe.is_some(&2, U32, under)), To.had(~Unit, ~W.one(~Unit), Tr.Tree.get(~Unit, parts, c), 0), count.add(parts, c)), r)
    case None{}:
      K.ff(Rs.Rest(l, h, 0n, 0n), hs)

def rest.part(+l: L.Link, m: Maybe<&2, U32>, +c: U32, +h: Re.Held, hs: Ev.Every(j => So(Tt.so(I.is_at(m, j), I.c.has(l, j)))), r: Rs.Rest(l, h, one(m), 0n)) -> Rs.Rest(L.Link.part(l, m, c), h, 0n, 0n):
  match m:
    case Some{+k}:
      rest.part.at(I.call(l, k), l, k, c, h, {==}, (%At.eq.refl(k) : So(Tt.so(_, I.c.has(l, k))); Ev.out(j => So(Tt.so(U32.is_eq(k, j), I.c.has(l, j))), hs, k)), r)
    case None{}:
      r

# LAW: the parent of the call lists it
def hang(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: Re.Held, +ov: Maybe<&2, L.Who>, +di: I.Due, +c: U32, +under: Maybe<&2, U32>, +ho: So(I.c.open(l, c)), +hu: Ev.Every(j => So(Tt.so(I.is_at(under, j), I.c.under(l, c, j)))), hs: Ev.Every(j => So(Tt.so(I.is_at(under, j), I.c.has(l, j)))), f: St.Fine(l, M(d, g, h, [c], [c], ov, di), Nil{}, one(under), 0n)) ->
  St.Fine(L.Link.part(l, under, c), M(d, g, h, [c], [c], ov, di), Nil{}, 0n, 0n):
  match f:
    case Tuple{+old, r}:
      Tuple{Thg.told_hang(l, d, g, c, under, [c], [c], ov, di, old, ho, hu), rest.part(l, under, c, h, hs, r)}
