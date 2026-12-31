# A role stops, and says what it waits for
# ========================================
#
# Only what w runs or waits for changes. Before the first word of a message, and at its last one.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./atoms.bend as At
import ./traces.bend as Tc
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./stops.bend as St
import ./blocks.bend as Bl
import ./tokens.bend as Tk
import ./talks.bend as Ta
import ./talk_steps.bend as Ts
import ./rows.bend as R
import ./row_start.bend as Rw
import ./row_cancel.bend as Rc
import ./line.bend as Ln
import ./to_taken.bend as Tak
import ./to_due.bend as Tdu
import ./told_law.bend as Tl
import ./told_state.bend as S
import ./told_word.bend as Wo

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# What stays of a side
# --------------------

type Kept is Data:
  Kept{see: Ts.Seen, user: Maybe<&2, Ro.Say<L.Body>>, work: L.Marks()}

def kept(s: L.Side) -> Kept:
  match s:
    case L.Side{view, keys, open, work, _, _, _, _, _, user, _, _, _, _}:
      Kept{Ts.Seen{view, keys, open}, user, work}

def Kept.see(k: Kept) -> Ts.Seen:
  match k:
    case Kept{a, _, _}:
      a

def Kept.user(k: Kept) -> Maybe<&2, Ro.Say<L.Body>>:
  match k:
    case Kept{_, a, _}:
      a

def see.is(s: L.Side) -> {Kept.see(kept(s)) == Ts.seen(s) : Ts.Seen}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def user.is(s: L.Side) -> {Kept.user(kept(s)) == L.Side.user(s) : Maybe<&2, Ro.Say<L.Body>>}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def rest.of(k: Kept) -> Re.Kept:
  match k:
    case Kept{Ts.Seen{view, keys, _}, user, _}:
      Re.Kept{view, keys, I.user.body(user)}

def rest.is(s: L.Side) -> {rest.of(kept(s)) == Re.kept(s) : Re.Kept}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def fits.of(k: Kept) -> Data:
  match k:
    case Kept{Ts.Seen{view, keys, open}, _, work}:
      W.Fits.side(L.Side{view, keys, open, work, 0n, L.Wait.none{}, Tr.Tree.none{}, Tr.Tree.none{}, Nil{}, None{}, Nil{}, L.News{L.Queue{Nil{}, Nil{}}, L.Queue{Nil{}, Nil{}}, L.Queue{Nil{}, Nil{}}}, False{}, False{}})

def fits.to(s: L.Side, h: W.Fits.side(s)) -> fits.of(kept(s)):
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      h

def fits.from(s: L.Side, h: fits.of(kept(s))) -> W.Fits.side(s):
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      h

def Same(-s: L.Side, -t: L.Side) -> Data:
  {kept(t) == kept(s) : Kept}

def same.see(+s: L.Side, +t: L.Side, e: Same(s, t)) -> {Ts.seen(t) == Ts.seen(s) : Ts.Seen}:
  %see.is(t) : {_ == Ts.seen(s) : Ts.Seen}
  %see.is(s) : {Kept.see(kept(t)) == _ : Ts.Seen}
  Equal.cong(Kept, Ts.Seen, z => Kept.see(z), kept(t), kept(s), e)

def same.user(+s: L.Side, +t: L.Side, e: Same(s, t)) -> {L.Side.user(t) == L.Side.user(s) : Maybe<&2, Ro.Say<L.Body>>}:
  %user.is(t) : {_ == L.Side.user(s) : Maybe<&2, Ro.Say<L.Body>>}
  %user.is(s) : {Kept.user(kept(t)) == _ : Maybe<&2, Ro.Say<L.Body>>}
  Equal.cong(Kept, Maybe<&2, Ro.Say<L.Body>>, z => Kept.user(z), kept(t), kept(s), e)

def same.rest(+s: L.Side, +t: L.Side, e: Same(s, t)) -> {Re.kept(t) == Re.kept(s) : Re.Kept}:
  %rest.is(t) : {_ == Re.kept(s) : Re.Kept}
  %rest.is(s) : {rest.of(kept(t)) == _ : Re.Kept}
  Equal.cong(Kept, Re.Kept, z => rest.of(z), kept(t), kept(s), e)

def same.fits(+s: L.Side, +t: L.Side, e: Same(s, t), h: W.Fits.side(s)) -> W.Fits.side(t):
  fits.from(t, (%Equal.sym(Kept, kept(t), kept(s), e) : fits.of(_); fits.to(s, h)))

# A side in its place
# -------------------

def put(+y: R.Fix, +s: L.Side) -> L.Link:
  L.Link.set(R.Fix.l0(y), R.Fix.w(y), s)

def rest(+l: L.Link, +w: L.Who, +s: L.Side, +h: Re.Held, +e: Same(L.Link.side(l, w), s), r: Rs.Rest(l, h, 0n, 0n)) -> Rs.Rest(L.Link.set(l, w, s), h, 0n, 0n):
  match r:
    case Tuple{t, +g}:
      Rs.rest.keep(l, L.Link.set(l, w, s), h, 0n, 0n, Re.set.seen(l, w, s, same.rest(L.Link.side(l, w), s, e)), At.set.calls(l, w, s), Rs.fitted.set(l, w, s, same.fits(L.Link.side(l, w), s, e, Rs.fitted.at(l, w, g)), g), t)

def Moved(+y: R.Fix, +m: L.Link, +v: Ro.Talk) -> Type:
  Tk.Tokens(R.Fix.r(y), m, R.Fix.d(y)) & K.P2(Bl.Blocks(m, R.mean(y)), K.P2(Ta.Talks(m, R.Fix.d(y), R.Fix.w(y), v), K.P2(Tl.Beside.of(R.Fix.w(y), R.Fix.d(y), R.Fix.l0(y), R.Fix.b(y), R.Fix.d(y), m, R.Fix.b(y)), S.Keep(R.Fix.l0(y), m, R.Fix.w(y)))))

# LAW: all but the clauses, and whether w is idle
def moved(+y: R.Fix, +s: L.Side, +v: Ro.Talk, +e: Same(L.Link.side(R.Fix.l0(y), R.Fix.w(y)), s), +hb: Bl.Blocks(R.Fix.l0(y), R.mean(y)), ht: Ta.Talks(R.Fix.l0(y), R.Fix.d(y), R.Fix.w(y), R.Fix.t(y)), tk: Tk.Tokens(R.Fix.r(y), R.Fix.l0(y), R.Fix.d(y)),
  +hv: Ev.Every(k => {Ta.talk4(v, k) == Ta.talk4(R.Fix.t(y), k) : Ta.Four}), ho: W.Once(R.Fix.t(y)) -> W.Once(v)) -> Moved(y, put(y, s), v):
  +l = {R.Fix.l0(y) : L.Link}
  +w = {R.Fix.w(y) : L.Who}
  +d = {R.Fix.d(y) : I.Items()}
  +m = {L.Link.set(l, w, s) : L.Link}
  +ec = {At.set.calls(l, w, s) : {L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}}
  +kp = {S.keep.set(l, w, s, same.user(L.Link.side(l, w), s, e)) : S.Keep(l, m, w)}
  Tuple{Ln.tokens.calls(R.Fix.r(y), l, m, d, ec, tk), Tuple{Bl.fewer(l, m, R.mean(y), R.fewer.bones(l, m, Equal.cong(L.Dict(L.Shape), L.Dict(L.Shape), z => Tc.bones(z), L.Link.shapes(m), L.Link.shapes(l), At.set.shapes(l, w, s))), hb),
    Tuple{Ln.talks.same(l, m, d, w, v, R.Fix.t(y), ht, hv, ho, ec, (%Equal.sym(L.Side, L.Link.side(m, w), s, Rw.side.set(l, w, s)) : {Ts.seen(_) == Ts.seen(L.Link.side(l, w)) : Ts.Seen}; same.see(L.Link.side(l, w), s, e))),
      Tuple{S.beside.calls(w, d, l, R.Fix.b(y), m, kp, Ts.others.set(d, l, w, s), R.older.calls(l, m, ec)), kp}}}}

type Tw is Data:
  Tw{t: Ro.Talk}

def tw.know(q: Tw) -> Data:
  Unit

def tw.goal(q: Tw, +k: U32) -> Data:
  match q:
    case Tw{+t}:
      {Ta.talk4(t, k) == Ta.talk4(t, k) : Ta.Four}

def tw.each(+q: Tw, +h: Unit, +k: U32) -> tw.goal(q, k):
  match q:
    case Tw{+t}:
      {==}

# Before the first word
# ---------------------

def stop(s: L.Side) -> Same(s, L.Side.with_runs(s, False{})):
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def stop.idle(s: L.Side, h: So(Bool.not(L.Side.is_dead(s)))) -> So(L.Side.is_idle(L.Side.with_runs(s, False{}))):
  match s h:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, False{}} _:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, True{}} e:
      K.ff(So(False{}), e)

def with(+f: R.Fix, m: L.Link) -> R.Fix:
  Wo.with(f, m, R.Fix.t(f))

def taken(+f: R.Fix) -> R.Fix:
  with(f, L.Link.taken(R.Fix.l0(f), R.Fix.w(f)))

def Started(+f: R.Fix) -> Type:
  Tk.Tokens(R.Fix.r(f), R.Fix.l0(taken(f)), R.Fix.d(f)) & K.P2(S.Now(taken(f)), S.Since(f, taken(f)))

def start.of(+f: R.Fix, +fl: S.Fine(taken(f)), +aw: R.Awake(R.Fix.l0(taken(f)), R.Fix.w(f)), h: Moved(f, L.Link.taken(R.Fix.l0(f), R.Fix.w(f)), R.Fix.t(f))) -> Started(f):
  match h:
    case Tuple{tk, Tuple{hb, Tuple{ht, Tuple{bs, +kp}}}}:
      Tuple{tk, Tuple{Tuple{fl, Tuple{hb, Tuple{ht, aw}}}, Tuple{bs, Tuple{S.keep.own(R.Fix.l0(f), R.Fix.l0(taken(f)), R.Fix.w(f), kp), {==}}}}}

# LAW: the pair takes the step of w in
def start(+f: R.Fix, +hm: Rc.Mains(f), hs: Tl.Stands(f), hr: Tl.Ran(f), tk: Tk.Tokens(R.Fix.r(f), R.Fix.l0(f), R.Fix.d(f))) -> Started(f):
  match hs hr:
    case Tuple{Tuple{+old, r}, Tuple{+hb, Tuple{_, ht}}} Tuple{_, Tuple{_, Tuple{+hd, Tuple{_, Tuple{+hu, _}}}}}:
      +l = {R.Fix.l0(f) : L.Link}
      +w = {R.Fix.w(f) : L.Who}
      +d = {R.Fix.d(f) : I.Items()}
      +g = {R.Fix.g(f) : I.Ranks()}
      +s = {L.Side.with_runs(L.Link.side(l, w), False{}) : L.Side}
      +e = {stop(L.Link.side(l, w)) : Same(L.Link.side(l, w), s)}
      +m = {L.Link.set(l, w, s) : L.Link}
      start.of(f, Tuple{Tdu.to_due(m, d, g, w, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Some{w}, Tak.to_taken(l, d, g, w, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, I.Due{None{}, None{}}, old, (%hm : So(Tt.so(I.s.waits_user(l, w), _)); hu))), rest(l, w, s, Re.Held{R.Fix.h(f), Nil{}}, e, r)},
        (%Equal.sym(L.Side, L.Link.side(m, w), s, Rw.side.set(l, w, s)) : So(L.Side.is_idle(_)); stop.idle(L.Link.side(l, w), hd)),
        moved(f, s, R.Fix.t(f), e, hb, ht, tk, Ev.in(~Tw, ~tw.know, ~tw.goal, ~tw.each, Tw{R.Fix.t(f)}, Unit{}), o => o))
