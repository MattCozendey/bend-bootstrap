# The laws of a lane that stays in its zones
# ==========================================
#
# LEMMA laws: the laws of ./lanes_stay_lane.bend, for what ./lanes_stay_mine.bend keeps, from those of the next state (Kind.law of ./lanes_stay_kind.bend, and ./lanes_stay_ways.bend) and those of the touches.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as Cd
import ./lanes_state.bend as S
import ./lanes_all.bend as Tl
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_lane.bend as L
import ./lanes_rest.bend as Re
import ./lanes_lane_call.bend as Lc
import ./lanes_next_call.bend as Nc
import ./lanes_next_opens.bend as Nx
import ./lanes_inside_law.bend as I
import ./lanes_boots.bend as Bo
import ./lanes_went.bend as We
import ./lanes_sees.bend as Se
import ./lanes_pieces.bend as P
import ../../Machine/group.bend as G
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/impl.bend as Ma
import ./lanes_stay_kind.bend as Ki
import ../../../../Shared/proofs/kit.bend as K
import ../../Machine/proofs/writes.bend as Wr
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_still_state.bend as As
import ./lanes_end_law.bend as El
import ./lanes_null_tells.bend as Nl
import ./lanes_null_land.bend as La
import ./lanes_stay_ways.bend as Wy
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/deals.bend as D
import ../../Machine/proofs/together_same.bend as Sa
import ../../Machine/proofs/together_seq.bend as Sq
import ./lanes_stay_one.bend as So
import ./lanes_null_chain.bend as Ch
import ../../Machine/proofs/turn_touches.bend as Tt
import ./lanes_means_two.bend as Mt
import ./lanes_lane_proof.bend as Lj
import ./lanes_stay_lane.bend as Sl
import ./lanes_null_agree.bend as Ag
import ./lanes_stay_mine.bend as Mi

def Cells() -> Data:
  Maybe<&2, S.Cells>

# What the lane keeps
# -------------------

def Works.on(p: Sl.Part) -> Bool:
  match p:
    case Sl.Part.over{}:
      False{}
    case _:
      True{}

def Mode(p: Sl.Part, +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far) -> Data:
  match p:
    case Sl.Part.works{}:
      Gc.And(I.Works(h, x), I.New(False{}, h, x, u, a, i))
    case Sl.Part.over{}:
      Gc.And(L.Stopped(L.Here.n(h), x), I.New(True{}, h, x, u, a, i))
    case Sl.Part.backs{}:
      Gc.And(Wy.Backs(h, x), I.New(False{}, h, x, u, a, i))
    case Sl.Part.resumes{}:
      Gc.And(Wy.Resumes(h, x), Wy.Left(h, x, u, a, i))

def Held(+p: Sl.Part, -Of: So.Rel(), +h: L.Here, +zs: Zo.Zones(), +x: Me.St, +a: S.All) -> Data:
  Hp.Ex(L.Here, h0 => Hp.Ex(Cells(), c0 => Hp.Ex(D.Deals(), ds => Hp.Ex(Cells(), w => Hp.Ex(Me.St, u => Hp.Ex(Cells(), c => Hp.Ex(N.Far, i => Gc.And(Mi.Stand(Works.on(p), Of, h0, c0, ds, h, w, zs, u, c, a, i), Mode(p, h, x, u, a, i)))))))))

def Kept(+p: Sl.Part, -Of: So.Rel(), +h: L.Here, +zs: Zo.Zones(), +x: Me.St) -> Type:
  Sigma<&2, &1, S.All, a => N.Means(L.Here.t(h), a) & Held(p, Of, h, zs, x, a)>

def Mine(-Of: So.Rel()) -> Sl.Mine():
  +p => +h => +zs => +x => Kept(p, Of, h, zs, x)

def Asked(-Of: So.Rel(), +h: L.Here, +zs: Zo.Zones(), +y: Me.St) -> Data:
  Hp.Ex(L.Here, h0 => Hp.Ex(Cells(), c0 => Hp.Ex(D.Deals(), ds => Hp.Ex(Cells(), w => Hp.Ex(Me.St, u => Hp.Ex(Cells(), c => Gc.And(Mi.Place(Of, h0, c0, ds, h, w, zs), Ch.Began(h, w, y, u, c))))))))

def Asks(-Of: So.Rel()) -> Sl.Keep():
  +h => +zs => +y => Asked(Of, h, zs, y)

def Saw(-Of: So.Rel(), +h: L.Here, +zs: Zo.Zones()) -> Data:
  Hp.Ex(L.Here, h0 => Hp.Ex(Cells(), c0 => Hp.Ex(D.Deals(), ds => Hp.Ex(Cells(), w => Mi.Place(Of, h0, c0, ds, h, w, zs)))))

def Seen(-Of: So.Rel()) -> Sl.Known():
  +h => +zs => Saw(Of, h, zs)

# One pass more
# -------------

def links.more(+e: Bool, +h: L.Here, +w: Cells(), +c: Cells(), +a: S.All, +u: Mm.Buffers, +d: Cells(), +b: S.All, +v: Mm.Buffers, p: Mi.Past(True{}, h, w, c, a, u), +l: Mi.Link(e, h, c, a, u, d, b)) -> Mi.Past(e, h, w, d, b, v):
  match p:
    case Tuple{+y, Tuple{+z, Tuple{+c1, Tuple{+bg, Tuple{+k, +ls}}}}}:
      (y, (z, (c1, (bg, (1n+k, (c, (a, (u, (ls, l)))))))))

def stand.more(+e: Bool, -Of: So.Rel(), +h0: L.Here, +c0: Cells(), +ds: D.Deals(), +h: L.Here, +w: Cells(), +zs: Zo.Zones(), +u: Me.St, +c: Cells(), +a: S.All, +i: N.Far, s: Mi.Stand(True{}, Of, h0, c0, ds, h, w, zs, u, c, a, i), +z: Me.St, +v: Cells(), +b: S.All, +k: N.Far, +wi: Ki.With(v, h, k, b, Cd.St.bs(z)), +l: Mi.Link(e, h, c, a, Cd.St.bs(u), v, b)) -> Mi.Stand(e, Of, h0, c0, ds, h, w, zs, z, v, b, k):
  match s:
    case Tuple{pl, Tuple{_, p}}:
      (pl, (wi, links.more(e, h, w, c, a, Cd.St.bs(u), v, b, Cd.St.bs(z), p, l)))

def works.goal(-Of: So.Rel(), +h0: L.Here, +c0: Cells(), +ds: D.Deals(), +h: L.Here, +w: Cells(), +zs: Zo.Zones(), +y: Me.St, +z: Me.St, +v: Cells(), +b: S.All, +k: N.Far, me: N.Means(L.Here.t(h), b) & N.Means(L.Here.t(h), b), +wk: I.Works(h, y), +n: I.New(False{}, h, y, z, b, k), +s: Mi.Stand(True{}, Of, h0, c0, ds, h, w, zs, z, v, b, k)) -> Sl.Goal(h, zs, Mine(Of), y):
  match me:
    case Tuple{m1, m2}:
      Inl{((wk, I.saved(False{}, h, y, z, b, k, m1, n)), (b, (m2, (h0, (c0, (ds, (w, (z, (v, (k, (s, (wk, n))))))))))))}

def over.goal(-Of: So.Rel(), +h0: L.Here, +c0: Cells(), +ds: D.Deals(), +h: L.Here, +w: Cells(), +zs: Zo.Zones(), +y: Me.St, +z: Me.St, +v: Cells(), +b: S.All, +k: N.Far, me: N.Means(L.Here.t(h), b) & N.Means(L.Here.t(h), b), +st: L.Stopped(L.Here.n(h), y), +n: I.New(True{}, h, y, z, b, k), +s: Mi.Stand(False{}, Of, h0, c0, ds, h, w, zs, z, v, b, k)) -> Sl.Goal(h, zs, Mine(Of), y):
  match me:
    case Tuple{m1, m2}:
      Inr{((st, I.saved(True{}, h, y, z, b, k, m1, n)), (b, (m2, (h0, (c0, (ds, (w, (z, (v, (k, (s, (st, n))))))))))))}

def goal(-Of: So.Rel(), +h0: L.Here, +c0: Cells(), +ds: D.Deals(), +h: L.Here, +w: Cells(), +zs: Zo.Zones(), +u: Me.St, +c: Cells(), +a: S.All, +i: N.Far, +s: Mi.Stand(True{}, Of, h0, c0, ds, h, w, zs, u, c, a, i), +y: Me.St, +z: Me.St, +b: S.All, +k: N.Far, me: N.Means(L.Here.t(h), b) & N.Means(L.Here.t(h), b), e: Ki.Ends(h, c, a, u, y, z, b, k)) -> Sl.Goal(h, zs, Mine(Of), y):
  match e:
    case Tuple{+v, Tuple{Tuple{+wi, +tu}, Inl{Tuple{Tuple{+wk, +n}, +ta}}}}:
      works.goal(Of, h0, c0, ds, h, w, zs, y, z, v, b, k, me, wk, n, stand.more(True{}, Of, h0, c0, ds, h, w, zs, u, c, a, i, s, z, v, b, k, wi, Inr{(tu, ta)}))
    case Tuple{+v, Tuple{Tuple{+wi, +tu}, Inr{Tuple{+st, +n}}}}:
      over.goal(Of, h0, c0, ds, h, w, zs, y, z, v, b, k, me, st, n, stand.more(False{}, Of, h0, c0, ds, h, w, zs, u, c, a, i, s, z, v, b, k, wi, Inr{(tu, Unit{})}))

def goes(-Of: So.Rel(), +h0: L.Here, +c0: Cells(), +ds: D.Deals(), +h: L.Here, +w: Cells(), +zs: Zo.Zones(), +x: Me.St, +u: Me.St, +c: Cells(), +a: S.All, +i: N.Far, +s: Mi.Stand(True{}, Of, h0, c0, ds, h, w, zs, u, c, a, i), g: Ki.Goes(h, x, u, a, c),
  tt: @+j: Nat -> @+y: Me.St -> @+z: Me.St -> @+b: S.All -> @+k: N.Far -> L.Turns(1n+j, L.Here.n(h), x, y) -> Ki.Ends(h, c, a, u, y, z, b, k) -> Sl.Within(1n+j, L.Here.n(h), x, y, zs)) -> Sl.Goes(h, zs, Mine(Of), x):
  match g:
    case Tuple{+j, Tuple{+y, Tuple{+z, Tuple{+b, Tuple{+k, Tuple{me, Tuple{+ps, +e}}}}}}}:
      (j, (y, (tt(j)(y)(z)(b)(k)(ps)(e), goal(Of, h0, c0, ds, h, w, zs, u, c, a, i, s, y, z, b, k, Mt.means(L.Here.t(h), b, me), e))))

# The turns
# ---------

def bounds.of(+e: Bool, -Of: So.Rel(), +h0: L.Here, +c0: Cells(), +ds: D.Deals(), +h: L.Here, +w: Cells(), +zs: Zo.Zones(), +u: Me.St, +c: Cells(), +a: S.All, +i: N.Far, s: Mi.Stand(e, Of, h0, c0, ds, h, w, zs, u, c, a, i)) -> Gc.And(L.Bounds(h), Ki.With(c, h, i, a, Cd.St.bs(u))):
  match s:
    case Tuple{Tuple{_, Tuple{_, bo}}, Tuple{wi, _}}:
      (bo, wi)

def with.of(+h: L.Here, +c: Cells(), +a: S.All, +i: N.Far, +u: Me.St, b: Gc.And(L.Bounds(h), Ki.With(c, h, i, a, Cd.St.bs(u)))) -> Ki.With(c, h, i, a, Cd.St.bs(u)):
  match b:
    case Tuple{_, wi}:
      wi

def old.of(+h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, n: I.New(False{}, h, x, u, a, i)) -> Gc.And(I.Saves(h, x, u), I.Old(h, a, i, Cd.St.bs(u))):
  match n:
    case Tuple{_, Tuple{sv, Tuple{op, Tuple{fi, Tuple{sz, Tuple{Tuple{nw, _}, we}}}}}}:
      (sv, (op, (fi, (sz, (nw, we)))))

def turn.rule(+q: L.Deed, rule: Ki.Kind.law(q), +h: L.Here, +x: Me.St, +u: Me.St, +c: Cells(), +a: S.All, +i: N.Far, right: M.Right(L.Here.t(h)), me: N.Means(L.Here.t(h), a), +le: I.Wide(h), b: Gc.And(L.Bounds(h), Ki.With(c, h, i, a, Cd.St.bs(u))), +d: {L.Deed.of(L.Here.n(h), x) == q : L.Deed}, +wk: I.Works(h, x), o: Gc.And(I.Saves(h, x, u), I.Old(h, a, i, Cd.St.bs(u)))) -> Ki.Goes(h, x, u, a, c):
  match b o:
    case Tuple{bo, wi} Tuple{sv, old}:
      rule(h)(x)(u)(a)(i)(c)(right)(me)(le)(bo)(d)(wk)(sv)(old)(wi)

def turn.at(-Of: So.Rel(), +q: L.Deed, rule: Ki.Kind.law(q), touch: Mi.Turn.touch(Of, q), +h: L.Here, +zs: Zo.Zones(), +x: Me.St, right: M.Right(L.Here.t(h)), +le: Lj.In(h), +d: {L.Deed.of(L.Here.n(h), x) == q : L.Deed}, k: L.Works(h, x) & Kept(Sl.Part.works{}, Of, h, zs, x)) -> Sl.Goes(h, zs, Mine(Of), x):
  match k:
    case Tuple{_, Tuple{+a, Tuple{me, Tuple{+h0, Tuple{+c0, Tuple{+ds, Tuple{+w, Tuple{+u, Tuple{+c, Tuple{+i, Tuple{+s, Tuple{+wk, +n}}}}}}}}}}}}:
      goes(Of, h0, c0, ds, h, w, zs, x, u, c, a, i, s, turn.rule(q, rule, h, x, u, c, a, i, right, me, le, bounds.of(True{}, Of, h0, c0, ds, h, w, zs, u, c, a, i, s), d, wk, old.of(h, x, u, a, i, n)),
        touch(h0)(c0)(ds)(h)(w)(zs)(x)(u)(c)(a)(i)(s)((d, (wk, n))))

# LEMMA
def turn(-Of: So.Rel(), +q: L.Deed, rule: Ki.Kind.law(q), touch: Mi.Turn.touch(Of, q)) -> Sl.Turn.law(Mine(Of), q):
  +h => +zs => +x => right => +le => +d => k => turn.at(Of, q, rule, touch, h, zs, x, right, le, d, k)

# Back, and on
# ------------

def back.at(-Of: So.Rel(), rule: Wy.Back.at(), touch: Mi.Back.touch(Of), +h: L.Here, +zs: Zo.Zones(), +x: Me.St, right: M.Right(L.Here.t(h)), +le: Lj.In(h), k: L.Backs(h, x) & Kept(Sl.Part.backs{}, Of, h, zs, x)) -> Sl.Goes(h, zs, Mine(Of), x):
  match k:
    case Tuple{_, Tuple{+a, Tuple{me, Tuple{+h0, Tuple{+c0, Tuple{+ds, Tuple{+w, Tuple{+u, Tuple{+c, Tuple{+i, Tuple{+s, Tuple{+bk, +n}}}}}}}}}}}}:
      goes(Of, h0, c0, ds, h, w, zs, x, u, c, a, i, s, rule(h)(x)(u)(a)(i)(c)(right)(me)(le)(bk)(n)(with.of(h, c, a, i, u, bounds.of(True{}, Of, h0, c0, ds, h, w, zs, u, c, a, i, s))),
        touch(h0)(c0)(ds)(h)(w)(zs)(x)(u)(c)(a)(i)(s)((bk, n)))

# LEMMA
def back(-Of: So.Rel(), rule: Wy.Back.at(), touch: Mi.Back.touch(Of)) -> Sl.Back.law(Mine(Of)):
  +h => +zs => +x => right => +le => k => back.at(Of, rule, touch, h, zs, x, right, le, k)

def resume.at(-Of: So.Rel(), rule: Wy.Resume.at(), touch: Mi.Resume.touch(Of), +h: L.Here, +zs: Zo.Zones(), +x: Me.St, right: M.Right(L.Here.t(h)), +le: Lj.In(h), k: L.Resumes(h, x) & Kept(Sl.Part.resumes{}, Of, h, zs, x)) -> Sl.Goes(h, zs, Mine(Of), x):
  match k:
    case Tuple{_, Tuple{+a, Tuple{me, Tuple{+h0, Tuple{+c0, Tuple{+ds, Tuple{+w, Tuple{+u, Tuple{+c, Tuple{+i, Tuple{+s, Tuple{+bk, +n}}}}}}}}}}}}:
      goes(Of, h0, c0, ds, h, w, zs, x, u, c, a, i, s, rule(h)(x)(u)(a)(i)(c)(right)(me)(le)(bk)(n)(with.of(h, c, a, i, u, bounds.of(True{}, Of, h0, c0, ds, h, w, zs, u, c, a, i, s))),
        touch(h0)(c0)(ds)(h)(w)(zs)(x)(u)(c)(a)(i)(s)((bk, n)))

# LEMMA
def resume(-Of: So.Rel(), rule: Wy.Resume.at(), touch: Mi.Resume.touch(Of)) -> Sl.Resume.law(Mine(Of)):
  +h => +zs => +x => right => +le => k => resume.at(Of, rule, touch, h, zs, x, right, le, k)

# The start
# ---------

def began.ready(+h: L.Here, +w: Cells(), rule: Wy.Start.law(), +le: I.Wide(h), s: Ch.Stands(w, h)) -> Wy.Started(h, w):
  match s:
    case Tuple{b, Tuple{f, y}}:
      rule(h)(w)(le)(f)(y)(b)

def stands.of(-Of: So.Rel(), +h0: L.Here, +c0: Cells(), +ds: D.Deals(), +h: L.Here, +w: Cells(), +zs: Zo.Zones(), p: Mi.Place(Of, h0, c0, ds, h, w, zs)) -> Ch.Stands(w, h):
  match p:
    case Tuple{_, Tuple{Tuple{_, Tuple{s, _}}, _}}:
      s

def start.in(-Of: So.Rel(), +h0: L.Here, +c0: Cells(), +ds: D.Deals(), +h: L.Here, +w: Cells(), +zs: Zo.Zones(), +x: Me.St, +j: Nat, +y: Me.St, +u: Me.St, +c: Cells(), +p: Mi.Place(Of, h0, c0, ds, h, w, zs), +r: Lj.Began(h, x), +ps: L.Passes(j, L.Here.n(h), x, y), +d: Wy.Decides(c, h, y, u), +mv: Wy.Moved(w, c, h, N.Now(L.Here.l(h), L.Here.two(h), L.Here.bs(h))), me: N.Means(L.Here.t(h), L.Here.a(h)),
  t: Gc.And(Zo.Inside(T.Code.touches(Pa.Start(), L.Here.n(h), 0, 0, M.Vars(L.Here.d(h)), L.Here.bs(h)), zs), Sl.Within(j, L.Here.n(h), x, y, zs))) -> Sl.Started(h, zs, Asks(Of)):
  match t:
    case Tuple{t1, t2}:
      (x, ((r, t1), (j, (y, (t2, (Wy.decides(c, h, y, u, me, d), (h0, (c0, (ds, (w, (u, (c, (p, ((x, (r, (j, ps))), (d, mv)))))))))))))))

def start.of(-Of: So.Rel(), touch: Mi.Start.touch(Of), +h0: L.Here, +c0: Cells(), +ds: D.Deals(), +h: L.Here, +w: Cells(), +zs: Zo.Zones(), +p: Mi.Place(Of, h0, c0, ds, h, w, zs), me: N.Means(L.Here.t(h), L.Here.a(h)), g: Wy.Started(h, w)) -> Sl.Started(h, zs, Asks(Of)):
  match g:
    case Tuple{+x, Tuple{+r, Tuple{+j, Tuple{+y, Tuple{+u, Tuple{+c, Tuple{+ps, Tuple{+d, +mv}}}}}}}}:
      start.in(Of, h0, c0, ds, h, w, zs, x, j, y, u, c, p, r, ps, d, mv, me, touch(h0)(c0)(ds)(h)(w)(zs)(x)(j)(y)(u)(c)(p)(r)(ps)(d)(mv))

def start.at(-Of: So.Rel(), rule: Wy.Start.law(), touch: Mi.Start.touch(Of), +h: L.Here, +zs: Zo.Zones(), +le: Lj.In(h), k: Saw(Of, h, zs), b: L.Before(h, L.Here.bs(h))) -> Sl.Started(h, zs, Asks(Of)):
  match k b:
    case Tuple{+h0, Tuple{+c0, Tuple{+ds, Tuple{+w, +p}}}} Tuple{me, _}:
      start.of(Of, touch, h0, c0, ds, h, w, zs, p, me, began.ready(h, w, rule, le, stands.of(Of, h0, c0, ds, h, w, zs, p)))

# LEMMA
def start(-Of: So.Rel(), rule: Wy.Start.law(), touch: Mi.Start.touch(Of)) -> Sl.Start.law(Asks(Of), Seen(Of)):
  +h => +zs => +le => f => y => k => b => start.at(Of, rule, touch, h, zs, le, k, b)

# The lane decides
# ----------------

def Landed(-Of: So.Rel(), +h: L.Here, +zs: Zo.Zones(), +y: Me.St) -> Type:
  Either<&1, &1, Sl.Goal(h, zs, Mine(Of), y), Either<&1, &1, Sl.Backs(h, zs, Mine(Of), y), Sl.Resumes(h, zs, Mine(Of), y)>>

def landed(-Of: So.Rel(), +h0: L.Here, +c0: Cells(), +ds: D.Deals(), +h: L.Here, +w: Cells(), +zs: Zo.Zones(), +y: Me.St, +z: Me.St, +v: Cells(), +b: S.All, +k: N.Far, me: N.Means(L.Here.t(h), b) & N.Means(L.Here.t(h), b), s: @+e: Bool -> Mi.Stand(e, Of, h0, c0, ds, h, w, zs, z, v, b, k), e: Wy.Lands(h, y, z, b, k)) -> Landed(Of, h, zs, y):
  match me e:
    case me Inl{Tuple{+wk, +n}}:
      Inl{works.goal(Of, h0, c0, ds, h, w, zs, y, z, v, b, k, me, wk, n, s(True{}))}
    case me Inr{Inl{Tuple{+st, +n}}}:
      Inl{over.goal(Of, h0, c0, ds, h, w, zs, y, z, v, b, k, me, st, n, s(False{}))}
    case Tuple{m1, m2} Inr{Inr{Inl{Tuple{+bk, +n}}}}:
      Inr{Inl{(Wy.backs(h, y, z, b, k, m1, bk, n), (b, (m2, (h0, (c0, (ds, (w, (z, (v, (k, (s(True{}), (bk, n))))))))))))}}
    case Tuple{m1, m2} Inr{Inr{Inr{Tuple{+bk, +n}}}}:
      Inr{Inr{(Wy.resumes(h, y, z, b, k, m1, bk, n), (b, (m2, (h0, (c0, (ds, (w, (z, (v, (k, (s(True{}), (bk, n))))))))))))}}

def decided(-Of: So.Rel(), +h0: L.Here, +c0: Cells(), +ds: D.Deals(), +h: L.Here, +w: Cells(), +zs: Zo.Zones(), +y: Me.St, +u: Me.St, +c: Cells(), +pl: Mi.Place(Of, h0, c0, ds, h, w, zs), +bg: Ch.Began(h, w, y, u, c), g: Wy.Decided(h, y, u, c),
  tt: @+p: Me.St -> @+z: Me.St -> @+b: S.All -> @+i: N.Far -> L.Pass(L.Here.n(h), y, p) -> Wy.Ends(h, u, c, p, z, b, i) -> Tt.Touches(L.Here.n(h), y, zs)) -> Sigma<&2, &1, Me.St, p => Sl.Within(1n, L.Here.n(h), y, p, zs) & Landed(Of, h, zs, p)>:
  match g:
    case Tuple{+p, Tuple{+z, Tuple{+b, Tuple{+i, Tuple{me, Tuple{+ps, Tuple{+v, Tuple{Tuple{+wi, +mv}, Tuple{+ta, +ld}}}}}}}}}:
      (p, ((p, ((tt(p)(z)(b)(i)(ps)((v, ((wi, mv), (ta, ld)))), ps), {==})),
        landed(Of, h0, c0, ds, h, w, zs, p, z, v, b, i, Mt.means(L.Here.t(h), b, me), +e => (pl, (wi, (y, (u, (c, (bg, (1n, (c, (L.Here.a(h), (Cd.St.bs(u), (({==}, ({==}, {==})), Inl{(mv, ta)}))))))))))), ld)))

def decides.of(+h: L.Here, +w: Cells(), +y: Me.St, +u: Me.St, +c: Cells(), b: Ch.Began(h, w, y, u, c)) -> Wy.Decides(c, h, y, u):
  match b:
    case Tuple{_, Tuple{d, _}}:
      d

def decide.at(-Of: So.Rel(), +q: L.Way, rule: Wy.Way.at(q), touch: Mi.Decide.touch(Of, q), +h: L.Here, +zs: Zo.Zones(), +y: Me.St, right: M.Right(L.Here.t(h)), +le: Lj.In(h), +e: {L.Way.of(h, y) == q : L.Way}, k: L.Decides(h, y) & Asked(Of, h, zs, y)) -> Sigma<&2, &1, Me.St, p => Sl.Within(1n, L.Here.n(h), y, p, zs) & Landed(Of, h, zs, p)>:
  match k:
    case Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{me, _}}}}, Tuple{+h0, Tuple{+c0, Tuple{+ds, Tuple{+w, Tuple{+u, Tuple{+c, Tuple{+pl, +bg}}}}}}}}:
      decided(Of, h0, c0, ds, h, w, zs, y, u, c, pl, bg, rule(h)(y)(u)(c)(right)(le)(e)(me)(decides.of(h, w, y, u, c, bg)), +p => +z => +b => +i => ps => en => touch(h0)(c0)(ds)(h)(w)(zs)(y)(u)(c)(p)(z)(b)(i)(pl)(bg)(e)(ps)(en))

# LEMMA
def decide(-Of: So.Rel(), +q: L.Way, rule: Wy.Way.at(q), touch: Mi.Decide.touch(Of, q)) -> Sl.Decide.law(Mine(Of), Asks(Of), q):
  +h => +zs => +y => right => +le => +e => k => decide.at(Of, q, rule, touch, h, zs, y, right, le, e, k)

# The end
# -------

def end.touch(-Of: So.Rel(), touch: Mi.End.touch(Of), +h: L.Here, +zs: Zo.Zones(), +x: Me.St, k: Kept(Sl.Part.over{}, Of, h, zs, x)) -> Sl.Ending(h, x, zs):
  match k:
    case Tuple{+a, Tuple{_, Tuple{+h0, Tuple{+c0, Tuple{+ds, Tuple{+w, Tuple{+u, Tuple{+c, Tuple{+i, Tuple{+s, Tuple{+st, +n}}}}}}}}}}}:
      touch(False{})(h0)(c0)(ds)(h)(w)(zs)(x)(u)(c)(a)(i)(s)(st)(n)

# LEMMA
def end(-Of: So.Rel(), rule: L.End.law(), touch: Mi.End.touch(Of)) -> Sl.End.law(Mine(Of)):
  +h => +zs => +x => +le => sv => k => (rule(h)(x)(le)(sv), end.touch(Of, touch, h, zs, x, k))

# All of them
# -----------

# as often as a lane may need them
def Turn.tools(k: Nat, -Of: So.Rel()) -> Type:
  match k:
    case 0n:
      Unit
    case 1n+p:
      (@+q: L.Deed -> Ki.Kind.law(q) & Mi.Turn.touch(Of, q)) & Turn.tools(p, Of)

def Tools(k: Nat, -Of: So.Rel()) -> Type:
  (Wy.Start.law() & Mi.Start.touch(Of)) & (L.End.law() & Mi.End.touch(Of)) & (@+q: L.Way -> Wy.Way.at(q) & Mi.Decide.touch(Of, q)) & (Wy.Back.at() & Mi.Back.touch(Of)) & (Wy.Resume.at() & Mi.Resume.touch(Of)) & Turn.tools(1n+k, Of)

def turn.both(-Of: So.Rel(), +q: L.Deed, t: Ki.Kind.law(q) & Mi.Turn.touch(Of, q)) -> Sl.Turn.law(Mine(Of), q):
  match t:
    case Tuple{a, b}:
      turn(Of, q, a, b)

def turns(k: Nat, -Of: So.Rel(), t: Turn.tools(k, Of)) -> Sl.Turns(k, Mine(Of)):
  match k t:
    case 0n _:
      Unit{}
    case 1n++p Tuple{one, more}:
      (+q => turn.both(Of, q, one(q)), turns(p, Of, more))

def decide.both(-Of: So.Rel(), +q: L.Way, t: Wy.Way.at(q) & Mi.Decide.touch(Of, q)) -> Sl.Decide.law(Mine(Of), Asks(Of), q):
  match t:
    case Tuple{a, b}:
      decide(Of, q, a, b)

# LEMMA
def laws(+k: Nat, -Of: So.Rel(), t: Tools(k, Of)) -> Sl.Laws(k, Mine(Of), Asks(Of), Seen(Of)):
  match t:
    case Tuple{Tuple{s1, s2}, Tuple{Tuple{e1, e2}, Tuple{d, Tuple{Tuple{b1, b2}, Tuple{Tuple{r1, r2}, ts}}}}}:
      (start(Of, s1, s2), (end(Of, e1, e2), (+q => decide.both(Of, q, d(q)), (back(Of, b1, b2), (resume(Of, r1, r2), turns(1n+k, Of, ts))))))
