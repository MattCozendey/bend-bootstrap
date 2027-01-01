# A turn that ends its call on its own way: the law of the kind
# ============================================================
#
# For the kinds collected, learns and adopts of ./lanes_lane.bend: after the passes of the turn the lane works, but at no known jump of its own task. LEMMA open: Open.law of ./lanes_behind_ground.bend from two open laws of the kind.
# Walk.law: what the code does, over all passes of the turn. Last.law: what the lane saves, the cells, and what the tasks say then

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_behind_ground.bend as Bg
import ./lanes_inside_law.bend as I
import ./lanes_inside_step.bend as St
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_stay_kind.bend as Sk

def Es() -> Data:
  List<&2, S.Entry>

# What the kind shows
# -------------------

# y: where the lane is after 1 + j passes, w: what it saves there
def Walk(+h: L.Here, +x: Me.St, +j: Nat, +y: Me.St, +w: Me.St) -> Data:
  Gc.And(L.Turns(1n+j, L.Here.n(h), x, y), Gc.And(I.Works(h, y), I.Saves(h, y, w)))

# b: what the lanes do then, ds: the cells
def End(+h: L.Here, +u: Me.St, +y: Me.St, +w: Me.St, +a: S.All, +cs: S.Cells) -> Type:
  Sigma<&2, &1, S.All, b => Sigma<&2, &1, S.Cells, ds => Sigma<&2, &1, N.Far, i2 => N.Means(I.Tn(h), b) &
    Gc.And(Gc.And(Sk.With(Some{ds}, h, i2, b, C.St.bs(w)), Sk.Turned(Some{cs}, Some{ds}, h, C.St.bs(u))), Gc.And(I.New(False{}, h, y, w, b, i2), Sk.Tasked(Some{cs}, L.Here.l(h), N.All.tasks(a), N.All.tasks(b))))>>>

# LAW, open, of the kind
def Walk.law(+q: L.Deed) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> @+cs: S.Cells -> @+xs: St.Ts() -> @+ys: St.Ts() -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: Es() -> @+s: S.Space ->
    Lc.Bound(h) -> {L.Deed.of(L.Here.n(h), x) == q : L.Deed} -> Bg.Ground(h, x, u, a, i, cs, xs, ys, own, c, es, s) -> Hp.Ex(Nat, j => Hp.Ex(Me.St, y => Hp.Ex(Me.St, w => Walk(h, x, j, y, w))))

# LAW, open, of the kind
def Last.law(+q: L.Deed) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> @+cs: S.Cells -> @+xs: St.Ts() -> @+ys: St.Ts() -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: Es() -> @+s: S.Space -> @+j: Nat -> @+y: Me.St -> @+w: Me.St ->
    M.Right(I.Tn(h)) -> N.Means(I.Tn(h), a) -> Lc.Bound(h) -> L.Bounds(h) -> {L.Deed.of(L.Here.n(h), x) == q : L.Deed} -> Bg.Ground(h, x, u, a, i, cs, xs, ys, own, c, es, s) -> Walk(h, x, j, y, w) -> End(h, u, y, w, a, cs)

# The law
# -------

def last(+h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +cs: S.Cells, +j: Nat, +y: Me.St, +w: Me.St, wk: Walk(h, x, j, y, w), e: End(h, u, y, w, a, cs)) -> Sk.Goes(h, x, u, a, Some{cs}):
  match wk e:
    case Tuple{+tu, Tuple{+wo, _}} Tuple{+b, Tuple{+ds, Tuple{+i2, Tuple{me, Tuple{+wt, Tuple{+nw, +tk}}}}}}:
      (j, (y, (w, (b, (i2, (me, (tu, (Some{ds}, (wt, Inl{((wo, nw), tk)})))))))))

def ends(+q: L.Deed, last0: Last.law(q), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, ri: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +bd: Lc.Bound(h), bo: L.Bounds(h), +dq: {L.Deed.of(L.Here.n(h), x) == q : L.Deed}, +gr: Bg.Ground(h, x, u, a, i, cs, xs, ys, own, c, es, s), wk: Hp.Ex(Nat, j => Hp.Ex(Me.St, y => Hp.Ex(Me.St, w => Walk(h, x, j, y, w))))) -> Sk.Goes(h, x, u, a, Some{cs}):
  match wk:
    case Tuple{+j, Tuple{+y, Tuple{+w, +k}}}:
      last(h, x, u, a, cs, j, y, w, k, last0(h)(x)(u)(a)(i)(cs)(xs)(ys)(own)(c)(es)(s)(j)(y)(w)(ri)(me)(bd)(bo)(dq)(gr)(k))

# LEMMA
def open(+q: L.Deed, walk: Walk.law(q), last0: Last.law(q)) -> Bg.Open.law(q):
  +h => +x => +u => +a => +i => +cs => +xs => +ys => +own => +c => +es => +s => ri => me => +bd => bo => +dq => +gr => ends(q, last0, h, x, u, a, i, cs, xs, ys, own, c, es, s, ri, me, bd, bo, dq, gr, walk(h)(x)(u)(a)(i)(cs)(xs)(ys)(own)(c)(es)(s)(bd)(dq)(gr))

# THE KINDS
def collected(walk: Walk.law(L.Deed.collected{}), last0: Last.law(L.Deed.collected{})) -> Bg.Open.law(L.Deed.collected{}):
  open(L.Deed.collected{}, walk, last0)

def learns(walk: Walk.law(L.Deed.learns{}), last0: Last.law(L.Deed.learns{})) -> Bg.Open.law(L.Deed.learns{}):
  open(L.Deed.learns{}, walk, last0)

def adopts(walk: Walk.law(L.Deed.adopts{}), last0: Last.law(L.Deed.adopts{})) -> Bg.Open.law(L.Deed.adopts{}):
  open(L.Deed.adopts{}, walk, last0)
