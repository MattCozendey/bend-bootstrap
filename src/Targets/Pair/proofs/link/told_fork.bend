# The word that a role offers a call
# ==================================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../body.bend as Bo
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./supply.bend as Su
import ./atoms.bend as At
import ./traces.bend as Tc
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./stops.bend as St
import ./sees.bend as Se
import ./blocks.bend as Bl
import ./tokens.bend as Tk
import ./talks.bend as Ta
import ./rows.bend as R
import ./row_shut.bend as Rh
import ./row_cancel.bend as Rc
import ./new_call.bend as Nc
import ./serve.bend as Sv
import ./told_law.bend as Tl
import ./told_state.bend as S
import ./told_word.bend as Wo
import ./told_kids.bend as Kd
import ./told_rank.bend as Rk
import ./told_born.bend as Br
import ./told_offer.bend as Of
import ./told_sight.bend as Si
import ./told_shows.bend as Sh
import ./told_talk.bend as Fk
import ./told_asks.bend as As
import ./told_hung.bend as Hu

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# the state with another link, another talk and other ranks
def with(+y: R.Fix, m: L.Link, v: Ro.Talk, g: I.Ranks()) -> R.Fix:
  R.Fix{R.Fix.r(y), R.Fix.main(y), v, m, R.Fix.w(y), R.Fix.d(y), g, R.Fix.h(y), R.Fix.a(y), R.Fix.ns(y), R.Fix.names(y), R.Fix.b(y)}

def Forked(+y: R.Fix, +m: L.Link, +v: Ro.Talk) -> Type:
  Sigma<I.Ranks(), g => Tk.Tokens(R.Fix.r(y), m, R.Fix.d(y)) & K.P2(S.Now(with(y, m, v, g)), S.Since(y, with(y, m, v, g)))>

# What the new call is
# --------------------

def has.none(x: Sv.Fresh, r: L.Runs, a: L.Answer, h: So(Sv.is.sent(r, a))) -> {Tc.Call.has(Sv.call(x, r, a)) == None{} : Maybe<&2, Tc.Has>}:
  match x r:
    case Sv.Fresh{_, _, _, _, _} L.Runs.new{_}:
      {==}
    case Sv.Fresh{_, _, _, _, _} L.Runs.none{}:
      {==}
    case Sv.Fresh{n, w, t, u, o} L.Runs.at{z}:
      K.ff({Tc.Call.has(Sv.call(Sv.Fresh{n, w, t, u, o}, L.Runs.at{z}, a)) == None{} : Maybe<&2, Tc.Has>}, h)
    case Sv.Fresh{n, w, t, u, o} L.Runs.stop{z}:
      K.ff({Tc.Call.has(Sv.call(Sv.Fresh{n, w, t, u, o}, L.Runs.stop{z}, a)) == None{} : Maybe<&2, Tc.Has>}, h)

def holds(r: Ro.Run, +o: Pa.Offer, h: Ro.Offer.is_real(r, o)) -> Ro.Claim.holds(r, Ro.Claim.real{o}):
  match r:
    case Ro.Run{_, _, _, _}:
      h

def real(+r: Ro.Run, +d: I.Items(), +n: U32, +o: Pa.Offer, ho: {Ro.Item.offer(I.item(d, n)) == Some{o} : Maybe<&2, Pa.Offer>}, h: Ro.Offer.is_real(r, o)) -> Tk.Real(r, Ro.Item.offer(I.item(d, n))):
  %Equal.sym(Maybe<&2, Pa.Offer>, Ro.Item.offer(I.item(d, n)), Some{o}, ho) : Tk.Real(r, _)
  holds(r, o, h)

# the one who gets it hears a real offer
def token(s: L.Runs, a: L.Answer, +r: Ro.Run, +d: I.Items(), +n: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +o: Pa.Offer, hs: So(Sv.is.sent(s, a)), ho: {Ro.Item.offer(I.item(d, n)) == Some{o} : Maybe<&2, Pa.Offer>}, h: Ro.Offer.is_real(r, o)) ->
  Tk.New(r, d, Tc.Call.new(Sv.call(Sv.Fresh{n, w, t, under, root}, s, a))) & Tk.Val(r, d, Tc.Call.val(Sv.call(Sv.Fresh{n, w, t, under, root}, s, a))):
  match s a:
    case L.Runs.new{+z} L.Answer.none{}:
      Tuple{real(r, d, n, o, ho, h), Unit{}}
    case L.Runs.none{} L.Answer.local{}:
      Tuple{Unit{}, Unit{}}
    case L.Runs.new{+z} L.Answer.local{}:
      K.ff(Tk.New(r, d, Some{Tc.Has{n, z, root}}) & Unit, hs)
    case L.Runs.new{+z} L.Answer.value{+v}:
      K.ff(Tk.New(r, d, Some{Tc.Has{n, z, root}}) & Tk.Val(r, d, Some{Tc.Val{n, v}}), hs)
    case L.Runs.none{} L.Answer.none{}:
      K.ff(Unit & Unit, hs)
    case L.Runs.none{} L.Answer.value{+v}:
      K.ff(Unit & Tk.Val(r, d, Some{Tc.Val{n, v}}), hs)
    case L.Runs.at{+z} +b:
      K.ff(Tk.New(r, d, Tc.Call.new(Sv.call(Sv.Fresh{n, w, t, under, root}, L.Runs.at{z}, b))) & Tk.Val(r, d, Tc.Call.val(Sv.call(Sv.Fresh{n, w, t, under, root}, L.Runs.at{z}, b))), hs)
    case L.Runs.stop{+z} +b:
      K.ff(Tk.New(r, d, Tc.Call.new(Sv.call(Sv.Fresh{n, w, t, under, root}, L.Runs.stop{z}, b))) & Tk.Val(r, d, Tc.Call.val(Sv.call(Sv.Fresh{n, w, t, under, root}, L.Runs.stop{z}, b))), hs)

def tok(+z: L.Link, +c: U32, +y: L.Call, +r: Ro.Run, +d: I.Items(), hz: {I.call(z, c) == Some{y} : Maybe<&2, L.Call>}, h: Tk.New(r, d, Tc.Call.new(y)) & Tk.Val(r, d, Tc.Call.val(y))) -> Tk.Tok(r, z, d, c):
  %Equal.sym(Maybe<&2, L.Call>, I.call(z, c), Some{y}, hz) : Tk.New(r, d, I.by(L.Call, Tc.Has, _, Tc.Call.new)) & Tk.Val(r, d, I.by(L.Call, Tc.Val, _, Tc.Call.val))
  h

# After it
# --------

def Dead(s: Tc.CalmSide) -> Bool:
  match s:
    case Tc.CalmSide{_, _, _, _, _, _, _, b}:
      b

def dead.is(s: L.Side) -> {Dead(Tc.calm.side(s)) == L.Side.is_dead(s) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def dead.same(+l: L.Link, +m: L.Link, +w: L.Who, e: Si.Same(l, m)) -> {I.s.dead(m, w) == I.s.dead(l, w) : Bool}:
  %dead.is(L.Link.side(m, w)) : {_ == I.s.dead(l, w) : Bool}
  %dead.is(L.Link.side(l, w)) : {Dead(Tc.calm.side(L.Link.side(m, w))) == _ : Bool}
  Equal.cong(Tc.CalmSide, Bool, z => Dead(z), Tc.calm.side(L.Link.side(m, w)), Tc.calm.side(L.Link.side(l, w)), Si.side(l, m, w, e))

def tick(+z: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +hz: Se.Fine(z, d, g, x), +c: U32, +n: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +r: L.Runs, +a: L.Answer, +hc: {I.call(z, c) == Some{Sv.call(Sv.Fresh{n, w, t, under, root}, r, a)} : Maybe<&2, L.Call>}) -> {Se.tick(z, w, t) == Some{c} : Maybe<&2, U32>}:
  Se.ticket(z, d, g, x, hz, w, t, c, (%Equal.sym(Maybe<&2, L.Call>, I.call(z, c), Some{Sv.call(Sv.Fresh{n, w, t, under, root}, r, a)}, hc) : So(Se.is_of(I.by(L.Call, Tc.Opn, _, Tc.Call.opn), w, t));
    %Equal.sym(Bool, L.Who.is_same(w, w), True{}, At.who.refl(w)) : So(_ && U32.is_eq(t, t)); At.eq.refl(t)))

def opened(+z: L.Link, +d: I.Items(), +c: U32, +n: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +r: L.Runs, +a: L.Answer, +o: Pa.Offer, +hc: {I.call(z, c) == Some{Sv.call(Sv.Fresh{n, w, t, under, root}, r, a)} : Maybe<&2, L.Call>}, ht: {Se.tick(z, w, t) == Some{c} : Maybe<&2, U32>}, ho: {Ro.Item.offer(I.item(d, n)) == Some{o} : Maybe<&2, Pa.Offer>}) ->
  {I.role.open(d, z, w, t) == Some{Ro.Open{under, o}} : Maybe<&2, Ro.Open>}:
  %Equal.sym(Maybe<&2, U32>, Se.tick(z, w, t), Some{c}, ht) : {I.by(U32, Ro.Open, _, i => I.by(L.Call, Ro.Open, I.call(z, i), (+x) => I.opened(L.Call.under(x), I.offer(d, x)))) == Some{Ro.Open{under, o}} : Maybe<&2, Ro.Open>}
  %Equal.sym(Maybe<&2, L.Call>, I.call(z, c), Some{Sv.call(Sv.Fresh{n, w, t, under, root}, r, a)}, hc) : {I.by(L.Call, Ro.Open, _, (+x) => I.opened(L.Call.under(x), I.offer(d, x))) == Some{Ro.Open{under, o}} : Maybe<&2, Ro.Open>}
  %Equal.sym(Maybe<&2, Pa.Offer>, Ro.Item.offer(I.item(d, n)), Some{o}, ho) : {I.opened(under, _) == Some{Ro.Open{under, o}} : Maybe<&2, Ro.Open>}
  {==}

# what one has to know of the link after it
def Came(+l: L.Link, +z: L.Link, +c: U32, +y: L.Call, +d: I.Items(), +g: I.Ranks(), +h: Re.Held, +ov: Maybe<&2, L.Who>, +di: I.Due) -> Data:
  K.P2(St.Fine(z, Br.M(d, g, h, Nil{}, Nil{}, ov, di), Nil{}, 0n, 0n), K.P2(Si.Same(l, z), K.P2({I.call(z, c) == Some{y} : Maybe<&2, L.Call>}, Ev.Every(k => Sh.Each.on(l, z, c, y, k)))))

def came(+y: R.Fix, +z: L.Link, +g: I.Ranks(), +c: U32, +n: U32, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +s: L.Runs, +a: L.Answer, +o: Pa.Offer, +hs: So(Sv.is.sent(s, a)), +hc: {I.call(R.Fix.l0(y), c) == None{} : Maybe<&2, L.Call>}, +ho: {Ro.Item.offer(I.item(R.Fix.d(y), n)) == Some{o} : Maybe<&2, Pa.Offer>}, hr: Ro.Offer.is_real(R.Fix.r(y), o),
  +hl: Se.Fine(R.Fix.l0(y), R.Fix.d(y), g, Rk.X1(Some{R.Fix.w(y)}, I.Due{None{}, Some{S.row(R.Fix.w(y))}})), +nw: S.Now(y), tk: Tk.Tokens(R.Fix.r(y), R.Fix.l0(y), R.Fix.d(y)), h: Came(R.Fix.l0(y), z, c, Sv.call(Sv.Fresh{n, R.Fix.w(y), t, under, root}, s, a), R.Fix.d(y), g, Re.Held{R.Fix.h(y), Nil{}}, Some{R.Fix.w(y)}, I.Due{None{}, Some{S.row(R.Fix.w(y))}})) ->
  Forked(y, z, Fk.forked(R.Fix.t(y), t, Ro.Open{under, o})):
  match h:
    case Tuple{Tuple{+fz, +rz}, Tuple{+es, Tuple{+hz, +hk}}}:
      +l = {R.Fix.l0(y) : L.Link}
      +w = {R.Fix.w(y) : L.Who}
      +d = {R.Fix.d(y) : I.Items()}
      +x = {Rk.X1(Some{w}, I.Due{None{}, Some{S.row(w)}}) : I.X}
      +e = {Sv.call(Sv.Fresh{n, w, t, under, root}, s, a) : L.Call}
      +v = {Fk.forked(R.Fix.t(y), t, Ro.Open{under, o}) : Ro.Talk}
      +q = {Sh.Two{l, z, c, e, w} : Sh.Two}
      +kq = {Tuple{hk, Tuple{hc, Tuple{has.none(Sv.Fresh{n, w, t, under, root}, s, a, hs), Tuple{hz, At.who.refl(w)}}}} : Sh.know(q)}
      +ht = {tick(z, d, g, x, fz, c, n, w, t, under, root, s, a, hz) : {Se.tick(z, w, t) == Some{c} : Maybe<&2, U32>}}
      +hb = {Tuple{hl, Tuple{fz, Tuple{Sh.turns(q, kq), Tuple{ht, es}}}} : Fk.Both(Fk.Rev{l, z, d, g, x, c, w, t, w})}
      +kp = {Si.keep(l, z, w, es) : S.Keep(l, z, w)}
      Tuple{g, Tuple{Tk.add(R.Fix.r(y), l, z, d, c, Sh.oks(q, kq), tok(z, c, e, R.Fix.r(y), d, hz, token(s, a, R.Fix.r(y), d, n, w, t, under, root, o, hs, ho, hr)), tk),
        Tuple{Tuple{Tuple{fz, rz}, Tuple{Bl.fewer(l, z, R.mean(y), Si.fewer(l, z, es), Wo.now.blocks(y, nw)), Tuple{Fk.talks(l, z, d, g, x, c, w, t, R.Fix.t(y), Ro.Open{under, o}, hb, opened(z, d, c, n, w, t, under, root, s, a, o, hz, ht, ho), Wo.now.talks(y, nw)), R.awake.side(l, z, w, Si.side(l, z, w, es), Wo.now.awake(y, nw))}}},
          Tuple{Tuple{S.keep.aside(l, z, w, kp), Tuple{Fk.others(l, z, d, g, x, c, w, t, hb), Tuple{Sh.olds(q, kq), S.fewer.self(R.Fix.b(y))}}}, Tuple{S.keep.own(l, z, w, kp), Fk.forked.kin(R.Fix.t(y), t, Ro.Open{under, o})}}}}}

# Link.fork
# ---------

def none.of(+l: L.Link, +h: Re.Held, +no: Su.Fa(L.Link.is_full(l)), r: Rs.Rest(l, h, 0n, 0n)) -> {I.c.has(l, Nc.number(l)) == False{} : Bool}:
  match r:
    case Tuple{b, _}:
      +es = {Nc.names.is(l) : {Re.spare(Re.seen(l)) == L.Link.names(l) : L.Supply}}
      %es : {L.Dict.has(~L.Call, L.Link.calls(l), L.Supply.next(_)) == False{} : Bool}
      Su.next(~L.Call, Re.spare(Re.seen(l)), L.Link.calls(l), Nc.free.of(l, h, 0n, b))

def same.hung(+l: L.Link, +w: L.Who, +under: Maybe<&2, U32>, +t: U32, +at: U32) -> Si.Same(l, Hu.hung(l, w, under, t, at)):
  +a = {Hu.first(l, w, under, t, at) : L.Link}
  +b = {Hu.used(l, w, under, t, at) : L.Link}
  +n = {L.Link.node(l, w, at) : U32}
  Si.then(l, a, Hu.hung(l, w, under, t, at), Si.hold.came(l, w, t, Hu.call(l, w, under, t, at)), Si.then(a, b, Hu.hung(l, w, under, t, at), Si.hold.use.at(I.shape(a, n), a, n, {==}), Si.hold.part(b, under, Nc.number(l))))

def sent(+l: L.Link, +z: L.Link, +d: I.Items(), +g: I.Ranks(), +h: Re.Held, +ov: Maybe<&2, L.Who>, +di: I.Due, +w: L.Who, +under: Maybe<&2, U32>, +t: U32, +at: U32, +hm: Hu.Made(l, Hu.used(l, w, under, t, at), Nc.number(l), Hu.call(l, w, under, t, at)), +s: L.Runs, +a: L.Answer,
  f: K.P2(St.Fine(z, Br.M(d, g, h, Nil{}, Nil{}, ov, di), Nil{}, 0n, 0n), K.P2(So(Sv.is.sent(s, a)), Sv.Only(Hu.hung(l, w, under, t, at), z, Nc.number(l), Sv.call(Sv.Fresh{L.Link.node(l, w, at), w, t, under, L.Under.root(under, l)}, s, a))))) ->
  K.P2(So(Sv.is.sent(s, a)), Came(l, z, Nc.number(l), Sv.call(Sv.Fresh{L.Link.node(l, w, at), w, t, under, L.Under.root(under, l)}, s, a), d, g, h, ov, di)):
  match f:
    case Tuple{fz, Tuple{hs, Tuple{+e1, +e2}}}:
      +c = {Nc.number(l) : U32}
      +x = {Hu.call(l, w, under, t, at) : L.Call}
      +y = {Sv.call(Sv.Fresh{L.Link.node(l, w, at), w, t, under, L.Under.root(under, l)}, s, a) : L.Call}
      +p = {Hu.hung(l, w, under, t, at) : L.Link}
      +b = {Hu.used(l, w, under, t, at) : L.Link}
      Tuple{hs, Tuple{fz, Tuple{Si.then(l, p, z, same.hung(l, w, under, t, at), Si.hold.firm(p, z, e2)), Tuple{Sv.only.at(p, z, c, y, Tuple{e1, e2}), Sh.ons(Si.Path{l, b, b, z, c, under, x, y}, Tuple{hm, Tuple{{==}, e1}})}}}}

# the offer goes
def fork.to(+y: R.Fix, +z: L.Link, +g: I.Ranks(), +under: Maybe<&2, U32>, +t: U32, +at: U32, +o: Pa.Offer, +hc: {I.c.has(R.Fix.l0(y), Nc.number(R.Fix.l0(y))) == False{} : Bool}, +ho: {Ro.Item.offer(I.item(R.Fix.d(y), L.Link.node(R.Fix.l0(y), R.Fix.w(y), at))) == Some{o} : Maybe<&2, Pa.Offer>}, hr: Ro.Offer.is_real(R.Fix.r(y), o),
  +hl: Se.Fine(R.Fix.l0(y), R.Fix.d(y), g, Rk.X1(Some{R.Fix.w(y)}, I.Due{None{}, Some{S.row(R.Fix.w(y))}})), +nw: S.Now(y), tk: Tk.Tokens(R.Fix.r(y), R.Fix.l0(y), R.Fix.d(y)),
  +hm: Hu.Made(R.Fix.l0(y), Hu.used(R.Fix.l0(y), R.Fix.w(y), under, t, at), Nc.number(R.Fix.l0(y)), Hu.call(R.Fix.l0(y), R.Fix.w(y), under, t, at)),
  i: Sv.Sent(Hu.hung(R.Fix.l0(y), R.Fix.w(y), under, t, at), z, Br.M(R.Fix.d(y), g, Re.Held{R.Fix.h(y), Nil{}}, Nil{}, Nil{}, Some{R.Fix.w(y)}, I.Due{None{}, Some{S.row(R.Fix.w(y))}}), 0n, Nc.number(R.Fix.l0(y)), Sv.Fresh{L.Link.node(R.Fix.l0(y), R.Fix.w(y), at), R.Fix.w(y), t, under, L.Under.root(under, R.Fix.l0(y))})) ->
  Forked(y, z, Fk.forked(R.Fix.t(y), t, Ro.Open{under, o})):
  match i:
    case Tuple{+s, Tuple{+a, f}}:
      +l = {R.Fix.l0(y) : L.Link}
      +w = {R.Fix.w(y) : L.Who}
      +n = {L.Link.node(l, w, at) : U32}
      +c = {Nc.number(l) : U32}
      +di = {I.Due{None{}, Some{S.row(w)}} : I.Due}
      +e = {Sv.call(Sv.Fresh{n, w, t, under, L.Under.root(under, l)}, s, a) : L.Call}
      +h = {Re.Held{R.Fix.h(y), Nil{}} : Re.Held}
      +r = {sent(l, z, R.Fix.d(y), g, h, Some{w}, di, w, under, t, at, hm, s, a, f) : K.P2(So(Sv.is.sent(s, a)), Came(l, z, c, e, R.Fix.d(y), g, h, Some{w}, di))}
      came(y, z, g, c, n, t, under, L.Under.root(under, l), s, a, o, K.p2.fst(So(Sv.is.sent(s, a)), Came(l, z, c, e, R.Fix.d(y), g, h, Some{w}, di), r), Nc.none.get(I.call(l, c), hc), ho, hr, hl, nw, tk, K.p2.snd(So(Sv.is.sent(s, a)), Came(l, z, c, e, R.Fix.d(y), g, h, Some{w}, di), r))

def goes(+y: R.Fix, +g: I.Ranks(), +under: Maybe<&2, U32>, +t: U32, +at: U32, +o: Pa.Offer, +hc: {I.c.has(R.Fix.l0(y), Nc.number(R.Fix.l0(y))) == False{} : Bool}, +ho: {Ro.Item.offer(I.item(R.Fix.d(y), L.Link.node(R.Fix.l0(y), R.Fix.w(y), at))) == Some{o} : Maybe<&2, Pa.Offer>}, hr: Ro.Offer.is_real(R.Fix.r(y), o), +hd: So(Bool.not(I.s.dead(R.Fix.l0(y), L.Who.out{}))),
  +hl: Se.Fine(R.Fix.l0(y), R.Fix.d(y), g, Rk.X1(Some{R.Fix.w(y)}, I.Due{None{}, Some{S.row(R.Fix.w(y))}})), +nw: S.Now(y), tk: Tk.Tokens(R.Fix.r(y), R.Fix.l0(y), R.Fix.d(y)), h: Hu.Hung(R.Fix.l0(y), R.Fix.d(y), g, Re.Held{R.Fix.h(y), Nil{}}, Some{R.Fix.w(y)}, I.Due{None{}, Some{S.row(R.Fix.w(y))}}, R.Fix.w(y), under, t, at)) ->
  Forked(y, L.Link.offer(L.Under.is_ok(under, R.Fix.l0(y), R.Fix.w(y)), Hu.hung(R.Fix.l0(y), R.Fix.w(y), under, t, at), Nc.number(R.Fix.l0(y)), R.Fix.w(y)), Fk.forked(R.Fix.t(y), t, Ro.Open{under, o})):
  match h:
    case Tuple{+hm, Tuple{+hx, Tuple{+hi, f}}}:
      +l = {R.Fix.l0(y) : L.Link}
      +w = {R.Fix.w(y) : L.Who}
      +c = {Nc.number(l) : U32}
      +p = {Hu.hung(l, w, under, t, at) : L.Link}
      +k = {L.Under.is_ok(under, l, w) : Bool}
      fork.to(y, L.Link.offer(k, p, c, w), g, under, t, at, o, hc, ho, hr, hl, nw, tk, hm,
        Of.offer(k, p, R.Fix.d(y), g, Re.Held{R.Fix.h(y), Nil{}}, Some{w}, I.Due{None{}, Some{S.row(w)}}, c, L.Link.node(l, w, at), w, t, under, L.Under.root(under, l), hx, hi, (+e) => Hu.goes(l, Hu.used(l, w, under, t, at), c, Hu.call(l, w, under, t, at), under, w, hm, {==}, e), At.who.refl(w),
          (%Equal.sym(Bool, I.s.dead(p, L.Who.out{}), I.s.dead(l, L.Who.out{}), dead.same(l, p, L.Who.out{}, same.hung(l, w, under, t, at))) : So(Bool.not(_)); hd), f))

# LAW: w offers the item at the key at, with the ticket t, as a part of the call under
def fork(+y: R.Fix, +under: Maybe<&2, U32>, +t: U32, +at: U32, +o: Pa.Offer, +hw: So(Bool.not(L.Who.is_same(R.Fix.w(y), L.Who.out{}))), +hm: Rc.Mains(y), +hd: So(Bool.not(I.s.dead(R.Fix.l0(y), L.Who.out{}))), +no: Su.Fa(L.Link.is_full(R.Fix.l0(y))), +nw: S.Now(y), tk: Tk.Tokens(R.Fix.r(y), R.Fix.l0(y), R.Fix.d(y)),
  hp: So(Ro.Parent.is_ok(R.Fix.main(y), under, W.work(R.Fix.t(y)))), ht: {Ro.Table.get(~Ro.Open, W.open(R.Fix.t(y)), t) == None{} : Maybe<&2, Ro.Open>}, hi: {Ro.Item.offer(Ro.Table.get(~Bo.Item, W.sent(R.Fix.t(y)), at)) == Some{o} : Maybe<&2, Pa.Offer>}, hr: Ro.Offer.is_real(R.Fix.r(y), o)) ->
  Forked(y, L.Link.fork(R.Fix.l0(y), R.Fix.w(y), under, t, at), Fk.forked(R.Fix.t(y), t, Ro.Open{under, o})):
  +l = {R.Fix.l0(y) : L.Link}
  +w = {R.Fix.w(y) : L.Who}
  +d = {R.Fix.d(y) : I.Items()}
  +u = {R.Fix.t(y) : Ro.Talk}
  +n = {L.Link.node(l, w, at) : U32}
  +c = {Nc.number(l) : U32}
  +h = {Re.Held{R.Fix.h(y), Nil{}} : Re.Held}
  +ov = {Some{w} : Maybe<&2, L.Who>}
  +di = {I.Due{None{}, Some{S.row(w)}} : I.Due}
  +x = {Rk.X1(ov, di) : I.X}
  +hu = {Wo.now.talks(y, nw) : Ta.Talks(l, d, w, u)}
  +g = {Rk.raise(R.Fix.g(y), c, As.depth(under, R.Fix.g(y))) : I.Ranks()}
  +f = {Wo.now.fine(y, nw) : S.Fine(y)}
  +old = {Wo.now.spots(y, nw) : Se.Fine(l, d, R.Fix.g(y), x)}
  +rs = {K.p2.snd(St.Spots(l, S.mid(y), Nil{}), Rs.Rest(l, h, 0n, 0n), f) : Rs.Rest(l, h, 0n, 0n)}
  +hc = {none.of(l, h, no, rs) : {I.c.has(l, c) == False{} : Bool}}
  +pa = {As.parent(R.Fix.main(y), under, l, d, w, W.work(u), (+k) => Rh.work.at(l, d, w, u, hu, k), hp) : K.P2(As.Par(l, w, under), {Maybe.is_some(&2, U32, under) == Bool.not(R.Fix.main(y)) : Bool})}
  +pr = {K.p2.fst(As.Par(l, w, under), {Maybe.is_some(&2, U32, under) == Bool.not(R.Fix.main(y)) : Bool}, pa) : As.Par(l, w, under)}
  +hs = {(%Kd.got.at(l, w, d, u, hu, at) : {Ro.Item.offer(_) == Some{o} : Maybe<&2, Pa.Offer>}; hi) : {Ro.Item.offer(I.role.sent(d, l, w, at)) == Some{o} : Maybe<&2, Pa.Offer>}}
  +nd = {As.node(l, d, R.Fix.g(y), x, old, w, at, o, hs) : K.P2({Ro.Item.offer(I.item(d, n)) == Some{o} : Maybe<&2, Pa.Offer>}, So(I.l.node(l, n)))}
  +hl = {Rk.ranked(l, d, R.Fix.g(y), ov, di, c, As.depth(under, R.Fix.g(y)), hc, old) : Se.Fine(l, d, g, x)}
  +hh = {Ev.in(~As.Un, ~As.un.know, ~As.has.goal, ~As.has.each, As.Un{l, g, c, w, under}, Tuple{pr, hc}) : Ev.Every(j => So(Tt.so(I.is_at(under, j), I.c.has(l, j))))}
  +fa = {As.facts(l, d, R.Fix.g(y), c, ov, di, old, w, t, at, under, R.Fix.main(y), o, hc, K.p2.fst(So(Bool.not(I.s.dead(l, w))), So(Bool.not(I.s.runs(l, w))), R.lives.is(L.Link.side(l, w), Wo.now.awake(y, nw))), hw, At.who.refl(w),
      Equal.trans(Maybe<&2, Ro.Open>, I.role.open(d, l, w, t), Ro.Table.get(~Ro.Open, W.open(u), t), None{}, Equal.sym(Maybe<&2, Ro.Open>, Ro.Table.get(~Ro.Open, W.open(u), t), I.role.open(d, l, w, t), Rh.open.at(l, d, w, u, hu, t)), ht), hs, pr, K.p2.snd(As.Par(l, w, under), {Maybe.is_some(&2, U32, under) == Bool.not(R.Fix.main(y)) : Bool}, pa), hm) : Br.Facts(l, d, g, c, w, t, n, under, L.Under.root(under, l), ov, di)}
  +hg = {Hu.hang(l, d, g, h, ov, di, w, under, t, at, no, hc, K.p2.snd({Ro.Item.offer(I.item(d, n)) == Some{o} : Maybe<&2, Pa.Offer>}, So(I.l.node(l, n)), nd), hh, fa, Tuple{hl, rs}) : Hu.Hung(l, d, g, h, ov, di, w, under, t, at)}
  %Equal.sym(L.Link, L.Link.fork(l, w, under, t, at), L.Link.offer(L.Under.is_ok(under, l, w), Hu.hung(l, w, under, t, at), c, w), Hu.fork.is(l, w, under, t, at)) : Forked(y, _, Fk.forked(u, t, Ro.Open{under, o}))
  goes(y, g, under, t, at, o, hc, K.p2.fst({Ro.Item.offer(I.item(d, n)) == Some{o} : Maybe<&2, Pa.Offer>}, So(I.l.node(l, n)), nd), hr, hd, hl, nw, tk, hg)
