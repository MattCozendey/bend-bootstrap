# The host between two dispatches
# ==============================
#
# LAW: Works.host.law of ./lanes_x2_laws.bend. The lanes left the buffers bs. The run ends for the status 5 or 6. Else the host does what the question says (./lanes_grow_act.bend), the state goes on (./lanes_grow_end.bend),
# and so does its rank (./lanes_grow_rank.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bits.bend as B
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Model/impl.bend as Sv
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/host/one.bend as On
import ../../Machine/proofs/host/settle.bend as Se
import ../../Machine/proofs/host/low.bend as Lo
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_boots.bend as Br
import ./lanes_host.bend as H
import ./lanes_like_host.bend as Lh
import ./lanes_rank.bend as Rk
import ./lanes_went.bend as We
import ./lanes_most_calls.bend as Mc
import ./lanes_most_turns.bend as Tn
import ./lanes_grow.bend as Q
import ./lanes_grow_state.bend as A
import ./lanes_grow_loaded.bend as Ld
import ./lanes_grow_end.bend as En
import ./lanes_grow_rank.bend as Ra
import ./lanes_grow_act.bend as Ga
import ./lanes_inside_ran.bend as Ir
import ./lanes_x2.bend as X
import ./lanes_x2_laws.bend as L

def Mu() -> Data:
  Maybe<&2, U32>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

def Ms() -> Data:
  Maybe<&2, Mm.Buffers>

# A stop has a good call
# ----------------------

def GoodP(p: S.Point, h: S.Hand) -> Data:
  match p h:
    case S.Point.call{+c} S.Hand.runs{_}:
      {Ss.Call.is_good(c) == True{} : Bool}
    case S.Point.waits{_, _, _, _} S.Hand.runs{_}:
      Unit
    case S.Point.call{_} _:
      Unit
    case S.Point.waits{_, _, _, _} _:
      Unit

def GoodK(t: S.Task) -> Data:
  match t:
    case S.Task{_, h, p, _}:
      GoodP(p, h)

def GoodT(ts: List<&2, S.Task>) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{t, _}:
      GoodK(t)

def GoodA(a: S.All) -> Data:
  match a:
    case S.All{ts, _, _}:
      GoodT(ts)

def good.point(p: S.Point, h: S.Hand, +bs: S.Blocks(), su: S.Point.suits(bs, p, h)) -> GoodP(p, h) & S.Point.suits(bs, p, h):
  match p h su:
    case S.Point.call{+c} S.Hand.runs{+l} Tuple{+g, +th}:
      (g, (g, th))
    case S.Point.call{+c} S.Hand.parks{} x:
      (Unit{}, x)
    case S.Point.call{+c} S.Hand.leaves{+l} x:
      (Unit{}, x)
    case S.Point.call{+c} S.Hand.left{} x:
      (Unit{}, x)
    case S.Point.waits{+i, +o, +r, +fs} S.Hand.runs{+l} x:
      (Unit{}, x)
    case S.Point.waits{+i, +o, +r, +fs} S.Hand.parks{} x:
      (Unit{}, x)
    case S.Point.waits{+i, +o, +r, +fs} S.Hand.leaves{+l} x:
      (Unit{}, x)
    case S.Point.waits{+i, +o, +r, +fs} S.Hand.left{} x:
      (Unit{}, x)

def good.task.of(-A: Type, -B: Type, +p: S.Point, +h: S.Hand, +bs: S.Blocks(), a: A, x: GoodP(p, h) & S.Point.suits(bs, p, h), b: B) -> GoodP(p, h) & (A & S.Point.suits(bs, p, h) & B):
  (g, s) = x
  (g, (a, (s, b)))

def good.task(t: S.Task, +bs: S.Blocks(), +s: Fl.Step, h: S.Task.fine(bs, s, t)) -> GoodK(t) & S.Task.fine(bs, s, t):
  match t h:
    case S.Task{+own, +h, +p, +es} Tuple{a, Tuple{su, b}}:
      good.task.of(S.Task.comes(bs, s, own, p), S.Entries.fine(es, bs, S.Task.start(bs, s, own), p, S.Own.depth(own)), p, h, bs, a, good.point(p, h, bs, su), b)

def good.con(-R: Type, +t: S.Task, +bs: S.Blocks(), +s: Fl.Step, x: GoodK(t) & S.Task.fine(bs, s, t), r: R) -> GoodK(t) & (S.Task.fine(bs, s, t) & R):
  (g, f) = x
  (g, (f, r))

def good.tasks(ts: List<&2, S.Task>, +bs: S.Blocks(), +s: Fl.Step, h: S.Tasks.fine(ts, bs, s)) -> GoodT(ts) & S.Tasks.fine(ts, bs, s):
  match ts h:
    case Nil{} x:
      (Unit{}, x)
    case Con{+t, +rest} Tuple{f, r}:
      good.con(S.Tasks.fine(rest, bs, s), t, bs, s, good.task(t, bs, s, f), r)

def good.over(-R: Type, +ts: List<&2, S.Task>, +bs: S.Blocks(), +s: Fl.Step, h: GoodT(ts) & S.Tasks.fine(ts, bs, s), r: R) -> GoodT(ts) & (S.Tasks.fine(ts, bs, s) & R):
  (g, t) = h
  (g, (t, r))

def good.all(a: S.All, +bs: S.Blocks(), +s: Fl.Step, h: S.All.fine(bs, s, a)) -> GoodA(a) & S.All.fine(bs, s, a):
  match a h:
    case S.All{+ts, +ss, +ck} Tuple{t, r}:
      good.over(S.Said.fine(ss, bs) & S.All.once(S.All{ts, ss, ck}) & S.Named.agree(S.Tasks.named(ts, S.Saids.named(ss))) & S.Check.comes(bs, s, ck), ts, bs, s, good.tasks(ts, bs, s, t), r)

def good.put(-R: Type, +a: S.All, +bs: S.Blocks(), +s: Fl.Step, h: GoodA(a) & S.All.fine(bs, s, a), r: R) -> GoodA(a) & (S.All.fine(bs, s, a) & R):
  (g, t) = h
  (g, (t, r))

def good.means(t: N.Turn, +a: S.All, h: N.Means(t, a)) -> GoodA(a) & N.Means(t, a):
  match t h:
    case N.Turn{+g, _, +s, _, _, _} Tuple{f, r}:
      good.put(N.All.real(a, N.Prog.blocks(g), s), a, N.Prog.blocks(g), s, good.all(a, N.Prog.blocks(g), s, f), r)

def good(+a: S.All, +g: GoodA(a)) -> En.Good(a):
  +c => +ck => +e => (%e : GoodA(_); g)

# The sizes
# ---------

def Six(+two: Nat) -> Nat:
  Nat.mul(64n, Sl.Slice.size(two))

def six.fits(+two: Nat, +n: U32, +f: {Nu.fits(Nm.n30(), U32.to_nat(n)) == True{} : Bool}, +l: Gc.Le(Nat.add(Six(two), 64n), U32.to_nat(n))) -> Q.Room(two):
  Nu.fits.le(Nm.n30(), Six(two), U32.to_nat(n), K.le.trans(Six(two), Nat.add(Six(two), 64n), U32.to_nat(n), K.le.add(Six(two), 64n), l), f)

def one.le(+two: Nat, +n: U32, +l: Gc.Le(Nat.add(Six(two), 64n), U32.to_nat(n))) -> Gc.Le(Sl.Slice.size(two), U32.to_nat(n)):
  K.le.trans(Sl.Slice.size(two), Six(two), U32.to_nat(n), B.le.mul1(64n, Sl.Slice.size(two), {==}), K.le.trans(Six(two), Nat.add(Six(two), 64n), U32.to_nat(n), K.le.add(Six(two), 64n), l))

def small(+two: Nat, +n: U32, +f: {Nu.fits(Nm.n30(), U32.to_nat(n)) == True{} : Bool}, +l: Gc.Le(Nat.add(Six(two), 64n), U32.to_nat(n))) -> Sw.Small(two):
  (Nu.fits.le(Nm.n32(), Sl.Slice.size(two), U32.to_nat(n), one.le(two, n, l), Na.to.fits(n)), Nu.fits.le(Nm.n30(), Sl.Slice.size(two), U32.to_nat(n), one.le(two, n, l), f))

def big(+v: Mm.Buffers, +two: Nat, +n: U32, +s: {W.Size(v, 0) == Some{n} : Mu()}, +l: Gc.Le(Nat.add(Six(two), 64n), U32.to_nat(n))) -> Lo.Big(v):
  (n, (s, Lh.lt.of.nat(127, n, K.le.lt(127n, U32.to_nat(n), K.le.trans(128n, Sl.Slice.size(two), U32.to_nat(n), K.le.add(128n, Sl.Slice.links(two)), one.le(two, n, l))))))

def Sizes(+two: Nat, +v: Mm.Buffers) -> Data:
  Gc.And(Q.Room(two), Gc.And(Sw.Small(two), Lo.Big(v)))

def sizes(+z: X.Fixed, +v: Mm.Buffers, h: X.Sized(z, v)) -> Sizes(X.Fixed.two(z), v):
  match h:
    case Tuple{Tuple{+n, Tuple{+s, Tuple{+f, +l}}}, _}:
      +two = {X.Fixed.two(z) : Nat}
      (six.fits(two, n, f, l), (small(two, n, f, l), big(v, two, n, s, l)))

# What is kept
# ------------

def at3(+v: Mm.Buffers, +x: H.Act, +t: Nat, +f: H.Fine(v, x)) -> {Mm.Buffers.at(H.To(v, x, t), 3) == Mm.Buffers.at(v, 3) : Mb()}:
  Equal.trans(Mb(), Mm.Buffers.at(H.To(v, x, t), 3), Mm.Buffers.at(H.Done(v, x), 3), Mm.Buffers.at(v, 3), H.to.at(v, x, t, 3, {==}), H.done.code(v, x, f))

def sized(+z: X.Fixed, +v: Mm.Buffers, +x: H.Act, +t: Nat, +f: H.Fine(v, x), +pm: Br.Pages.most(H.To(v, x, t), X.Fixed.most(z)), h: X.Sized(z, v)) -> X.Sized(z, H.To(v, x, t)):
  match h:
    case Tuple{Tuple{+n, Tuple{+s, fl}}, Tuple{+c, Tuple{Tuple{w1, w2}, Tuple{_, +co}}}}:
      +w = {H.To(v, x, t) : Mm.Buffers}
      +e = {at3(v, x, t, f) : {Mm.Buffers.at(w, 3) == Mm.Buffers.at(v, 3) : Mb()}}
      ((n, (Q.size.zero(v, x, t, n, f, s), fl)),
        (Equal.trans(Mu(), Me.Read(w, 3, 4), Me.Read(v, 3, 4), Some{Gr.U(X.Fixed.two(z))}, Equal.cong(Mb(), Mu(), m => H.Look(m, 4), Mm.Buffers.at(w, 3), Mm.Buffers.at(v, 3), e), c),
          ((H.whole(v, x, t, 1, Inl{{==}}, f, w1), H.whole(v, x, t, 2, Inr{{==}}, f, w2)),
            (pm, Equal.trans(Mb(), Mm.Buffers.at(w, 3), Mm.Buffers.at(v, 3), Mm.Buffers.at(Sv.Spirv.first(X.Made.code(X.Fixed.m(z))), 3), e, co)))))

# the epoch of the first lane
def epoch.works(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +a: S.All, +v: Mm.Buffers, +cs: S.Cells, +m: U32, +p: U32, +k: U32, +c: U32, h: N.Body.far(i, N.Turn{g, q, s, r, e, w}, w, a, cs, v, m, p, k, c)) -> S.Link.is(v, N.Prog.two(g), G.At.epoch(), e):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{y, _}, _}, _}}}}}:
      y

def epoch(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +a: S.All, +v: Mm.Buffers, h: N.Between(N.Turn{g, q, s, r, e, w}, a, v)) -> S.Link.is(v, N.Prog.two(g), G.At.epoch(), e):
  match h:
    case Tuple{Inl{Tuple{+cs, Tuple{+m, Tuple{+p, Tuple{+k, Tuple{+c, Tuple{x, _}}}}}}}, _}:
      epoch.works(None{}, g, q, s, r, e, w, a, v, cs, m, p, k, c, x)
    case Tuple{Inr{Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{y, _}, _}}}}, _}}, _}:
      y

# The state goes on
# -----------------

def Tu(+z: X.Fixed, +s: Fl.Step, +odd: Bool, +e: U32, +w: Nat) -> N.Turn:
  X.Turn.of(z, s, Me.Bit(odd), e, w)

def Host(+odd: Bool, +x: H.Act, +n: Nat, +y: Q.Reply) -> Q.Host:
  Q.Host{odd, x, n, y}

# all that the lemmas on the state ask for
def Has(+z: X.Fixed, +odd: Bool, +w: Nat, +a: S.All, +x: H.Act, +n: Nat, +y: Q.Reply, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(X.Lanes.fine(w), GoodA(a)), Gc.And(Sizes(X.Fixed.two(z), v), Q.Base(Host(odd, x, n, y), X.Fixed.two(z), v)))

def ended(+z: X.Fixed, +odd: Bool, +w: Nat, +a: S.All, +x: H.Act, +n: Nat, +y: Q.Reply, +v: Mm.Buffers, h: Has(z, odd, w, a, x, n, y, v)) -> A.Ended(0n, Host(odd, x, n, y), X.Fixed.two(z), v, Q.To(Host(odd, x, n, y), v)):
  match h:
    case Tuple{_, Tuple{Tuple{+rm, Tuple{+sm, _}}, +b}}:
      (sm, ({==}, ({==}, (rm, b))))

def far(+ix: Maybe<&2, N.Far>, +z: X.Fixed, +s: Fl.Step, +odd: Bool, +e: U32, +w: Nat, +a: S.All, +x: H.Act, +n: Nat, +y: Q.Reply, +v: Mm.Buffers, +h: Has(z, odd, w, a, x, n, y, v), b: N.Between.far(ix, Tu(z, s, odd, e, w), a, v)) ->
  N.Between.far(Q.Ix(Host(odd, x, n, y), ix), Tu(z, s, odd, e, w), a, Q.To(Host(odd, x, n, y), v)):
  (((+h1, +hw), +g), _) = h
  +r = {Host(odd, x, n, y) : Q.Host}
  En.between(ix, X.Fixed.g(z), X.Fixed.x(z), s, r, e, w, a, v, Q.To(r, v), ended(z, odd, w, a, x, n, y, v, h), h1, hw, good(a, g), b)

def based(+z: X.Fixed, +odd: Bool, +w: Nat, +a: S.All, +x: H.Act, +n: Nat, +y: Q.Reply, +v: Mm.Buffers, h: Has(z, odd, w, a, x, n, y, v)) -> Gc.And(Sw.Small(X.Fixed.two(z)), Q.Base(Host(odd, x, n, y), X.Fixed.two(z), v)):
  match h:
    case Tuple{_, Tuple{Tuple{_, Tuple{+sm, _}}, +b}}:
      (sm, b)

# the rank, where no call takes more than mo turns
def Ranked(+mo: Nat, +t: N.Turn, +a: S.All, +bs: Mm.Buffers, +n: Nat) -> Data:
  Hp.Ex(N.Far, f => Gc.And(N.Between.far(Some{f}, t, a, bs), Gc.And(We.Near(mo, f), Rk.Rank(t, We.Top(mo), a, We.Left(mo, f), bs, n))))

def ranked(+mo: Nat, +m: Nat, +z: X.Fixed, +s: Fl.Step, +odd: Bool, +e: U32, +w: Nat, +a: S.All, +x: H.Act, +n: Nat, +y: Q.Reply, +v: Mm.Buffers, +h: Has(z, odd, w, a, x, n, y, v), k: Ranked(mo, Tu(z, s, odd, e, w), a, v, m), sb: Gc.And(Sw.Small(X.Fixed.two(z)), Q.Base(Host(odd, x, n, y), X.Fixed.two(z), v))) -> Ranked(mo, Tu(z, s, odd, e, w), a, Q.To(Host(odd, x, n, y), v), m):
  match k sb:
    case Tuple{+f, Tuple{Tuple{+la, Tuple{+lv, +as}}, Tuple{+near, +rk}}} Tuple{+sm, +b}:
      +r = {Host(odd, x, n, y) : Q.Host}
      (Q.Later(y, f), (far(Some{f}, z, s, odd, e, w, a, x, n, y, v, h, (la, (lv, as))),
        Ra.ranked(f, X.Fixed.g(z), X.Fixed.x(z), s, Me.Bit(odd), e, w, mo, a, odd, x, n, y, v, m, Q.small(X.Fixed.two(z), sm), b, lv, Ld.loaded(X.Fixed.g(z), X.Fixed.x(z), s, Me.Bit(odd), e, w, 0n, r, v, Q.To(r, v), ended(z, odd, w, a, x, n, y, v, h), lv), la, near, rk)))

def ranked.at(c: Maybe<&2, Nat>, +z: X.Fixed, +s: Fl.Step, +odd: Bool, +e: U32, +w: Nat, +a: S.All, +x: H.Act, +n: Nat, +y: Q.Reply, +v: Mm.Buffers, +h: Has(z, odd, w, a, x, n, y, v), k: X.Ranked(c, z, Tu(z, s, odd, e, w), a, v)) -> X.Ranked(c, z, Tu(z, s, odd, e, w), a, Q.To(Host(odd, x, n, y), v)):
  match c k:
    case Some{+m} k:
      ranked(Mc.Calls(Tn.big()), m, z, s, odd, e, w, a, x, n, y, v, h, k, based(z, odd, w, a, x, n, y, v, h))
    case None{} _:
      Unit{}

# LEMMA
def before(+c: Maybe<&2, Nat>, +z: X.Fixed, +s: Fl.Step, +odd: Bool, +e: U32, +w: Nat, +a: S.All, +x: H.Act, +n: Nat, +y: Q.Reply, +v: Mm.Buffers, +fe: L.Epoch.few(e), +h: Has(z, odd, w, a, x, n, y, v), +f: H.Fine(v, x), +ac: H.Acted(v, x), +es: {N.Started(X.Fixed.two(z), H.To(v, x, n)) == Q.Say(x, H.To(v, x, n)) : Mm.Buffers},
  +pm: Br.Pages.most(H.To(v, x, n), X.Fixed.most(z)), +q: N.Question.now(v, X.Fixed.two(z)), kp: L.Kept(z, v), sb: Gc.And(Sw.Small(X.Fixed.two(z)), Q.Base(Host(odd, x, n, y), X.Fixed.two(z), v)), +b: N.Between(Tu(z, s, odd, e, w), a, v), +k: X.Ranked(c, z, Tu(z, s, odd, e, w), a, v)) -> L.Before(z, Tu(z, s, odd, e, w), a, c, H.To(v, x, n)):
  (+sz, +ct) = kp
  (+sm, _) = sb
  +two = {X.Fixed.two(z) : Nat}
  +t = {Tu(z, s, odd, e, w) : N.Turn}
  +u = {H.To(v, x, n) : Mm.Buffers}
  +ey = {Equal.sym(Mm.Buffers, N.Started(two, u), Q.Say(x, u), es) : {Q.Say(x, u) == N.Started(two, u) : Mm.Buffers}}
  ((%ey : N.Between(t, a, _); far(None{}, z, s, odd, e, w, a, x, n, y, v, h, b)), ((%ey : X.Ranked(c, z, t, a, _); ranked.at(c, z, s, odd, e, w, a, x, n, y, v, h, k)),
    (H.answered(v, x, n, two, Q.small(two, sm), f, ac, (e, (epoch(X.Fixed.g(z), X.Fixed.x(z), s, Me.Bit(odd), e, w, a, v, b), fe)), q), (sized(z, v, x, n, f, pm, sz),
      Equal.trans(Mu(), Me.Read(u, 0, 1), Me.Read(v, 0, 1), Some{1}, H.to.word(v, x, n, 1, ({==}, ({==}, {==})), f), ct)))))

# The act and the law
# -------------------

# the buffers that the host goes on with are w, and the next dispatch sees them as v after the act x
def fresh(+w: Mm.Buffers, +v: Mm.Buffers, +x: H.Act, +n: Nat, +e: {Mm.Buffers.settle(w) == H.Done(v, x) : Mm.Buffers}) -> {Mm.Buffers.settle(On.Fresh(w, n)) == H.To(v, x, n) : Mm.Buffers}:
  +c0 = {Sv.Spirv.with_control(w, 0, 0) : Mm.Buffers}
  +k = {U32.from_nat(n) : U32}
  Equal.trans(Mm.Buffers, Mm.Buffers.settle(On.Fresh(w, n)), Sv.Spirv.with_control(Mm.Buffers.settle(c0), 2, k), H.To(v, x, n), Equal.sym(Mm.Buffers, Sv.Spirv.with_control(Mm.Buffers.settle(c0), 2, k), Mm.Buffers.settle(Sv.Spirv.with_control(c0, 2, k)), Se.with_control(c0, 2, k)),
    Equal.cong(Mm.Buffers, Mm.Buffers, y => Sv.Spirv.with_control(y, 2, k), Mm.Buffers.settle(c0), Sv.Spirv.with_control(H.Done(v, x), 0, 0), Equal.trans(Mm.Buffers, Mm.Buffers.settle(c0), Sv.Spirv.with_control(Mm.Buffers.settle(w), 0, 0), Sv.Spirv.with_control(H.Done(v, x), 0, 0),
      Equal.sym(Mm.Buffers, Sv.Spirv.with_control(Mm.Buffers.settle(w), 0, 0), Mm.Buffers.settle(c0), Se.with_control(w, 0, 0)), Equal.cong(Mm.Buffers, Mm.Buffers, y => Sv.Spirv.with_control(y, 0, 0), Mm.Buffers.settle(w), H.Done(v, x), e))))

# the buffers w of the host, and the same without marks
def Comes(m: Ms(), +d: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, w => Gc.And({m == Some{w} : Ms()}, {Mm.Buffers.settle(w) == d : Mm.Buffers}))

def comes(m: Ms(), +d: Mm.Buffers, e: {Se.Still(m) == Some{d} : Ms()}) -> Comes(m, d):
  match m:
    case Some{+w}:
      (w, ({==}, K.some.inj(Mm.Buffers, Mm.Buffers.settle(w), d, e)))
    case None{}:
      Empty.absurd(Comes(None{}, d), K.none.some(Mm.Buffers, Empty, d, e))

# what the host gives, for the status q
def Gave(+z: X.Fixed, +q: U32, +bs: Mm.Buffers, +y: Maybe<&2, Nat>, +x: H.Act) -> Data:
  Hp.Ex(Mm.Buffers, w => Gc.And(X.Given(q, bs, y, X.Fixed.most(z), w), {Mm.Buffers.settle(w) == H.Done(Mm.Buffers.settle(bs), x) : Mm.Buffers}))

def gave.more(+z: X.Fixed, +q: U32, +bs: Mm.Buffers, +y: Maybe<&2, Nat>, +x: H.Act, +b: U32, +n: U32, +eq: {q == 4 : U32}, +eb: {Sv.Spirv.control(bs, 3) == b : U32}, +en: {Sv.Spirv.control(bs, 4) == n : U32}, h: Comes(Sv.Spirv.grow(bs, b, n, y, X.Fixed.most(z)), H.Done(Mm.Buffers.settle(bs), x))) -> Gave(z, q, bs, y, x):
  (+w, (+g, +s)) = h
  (w, (Inr{(eq, (%Equal.sym(U32, Sv.Spirv.control(bs, 3), b, eb) : {Sv.Spirv.grow(bs, _, Sv.Spirv.control(bs, 4), y, X.Fixed.most(z)) == Some{w} : Ms()}; %Equal.sym(U32, Sv.Spirv.control(bs, 4), n, en) : {Sv.Spirv.grow(bs, b, _, y, X.Fixed.most(z)) == Some{w} : Ms()}; g))}, s))

# what is known of the buffers
def known(+z: X.Fixed, +v: Mm.Buffers, fine: X.Fixed.fine(z), kp: L.Kept(z, v), +cn: N.Counted(v), sz: Sizes(X.Fixed.two(z), v)) -> Ga.Known(X.Fixed.two(z), v, X.Fixed.most(z)):
  match fine kp sz:
    case Tuple{_, Tuple{+lt, _}} Tuple{Tuple{_, Tuple{_, Tuple{+wh, Tuple{+pm, _}}}}, _} Tuple{_, Tuple{+sm, +bg}}:
      ((Q.small(X.Fixed.two(z), sm), bg), (wh, (pm, (cn, lt))))

def counted(+t: N.Turn, +a: S.All, +v: Mm.Buffers, h: N.Between(t, a, v)) -> N.Counted(v):
  match h:
    case Tuple{_, Tuple{l, _}}:
      Ir.counted(t, v, l)

def word(+bs: Mm.Buffers, +i: U32, +q: U32, h: S.Control.is(Mm.Buffers.settle(bs), i, q)) -> {Sv.Spirv.control(bs, i) == q : U32}:
  Equal.trans(U32, Sv.Spirv.control(bs, i), Sv.Spirv.control(Mm.Buffers.settle(bs), i), q, Equal.sym(U32, Sv.Spirv.control(Mm.Buffers.settle(bs), i), Sv.Spirv.control(bs, i), Se.control(bs, i)), Lo.control(Mm.Buffers.settle(bs), i, q, h))

# which of the two acts it is
def Which(+v: Mm.Buffers, +x: H.Act, +y: Maybe<&2, Nat>, +most: U32) -> Data:
  Gc.Alt(Gc.And(S.Control.is(v, 0, 0), {x == H.Act.idle{} : H.Act}), Gc.And(S.Control.is(v, 0, 4), Hp.Ex(U32, b => Hp.Ex(U32, n => Hp.Ex(U32, k => Gc.And(Gc.And(Gc.And(S.Control.is(v, 3, b), S.Control.is(v, 4, n)), Gc.And({x == H.Act.more{b, k} : H.Act}, Gc.And(S.Yes(U32.is_lt(k, 65536)), S.Yes(U32.is_le(k, most))))), {Sv.Spirv.grow(v, b, n, y, most) == Some{H.Done(v, x)} : Ms()}))))))

def pages(+v: Mm.Buffers, +x: H.Act, +t: Nat, +y: Maybe<&2, Nat>, +most: U32, +f: H.Fine(v, x), +pm: Br.Pages.most(v, most), h: Which(v, x, y, most)) -> Br.Pages.most(H.To(v, x, t), most):
  match h:
    case Inl{Tuple{_, +e}}:
      %Equal.sym(H.Act, x, H.Act.idle{}, e) : Br.Pages.most(H.To(v, _, t), most)
      Ga.most.idle(v, t, most, pm)
    case Inr{Tuple{_, Tuple{+b, Tuple{+n, Tuple{+k, Tuple{Tuple{_, Tuple{+e, Tuple{+lk, +lm}}}, _}}}}}}:
      %Equal.sym(H.Act, x, H.Act.more{b, k}, e) : Br.Pages.most(H.To(v, _, t), most)
      Ga.most.more(v, t, b, k, most, lk, lm, (%e : H.Fine(v, _); f), pm)

def gave(+z: X.Fixed, +bs: Mm.Buffers, +x: H.Act, +y: Maybe<&2, Nat>, h: Which(Mm.Buffers.settle(bs), x, y, X.Fixed.most(z))) -> Gave(z, Sv.Spirv.control(bs, 0), bs, y, x):
  match h:
    case Inl{Tuple{+h0, +e}}:
      %Equal.sym(H.Act, x, H.Act.idle{}, e) : Gave(z, Sv.Spirv.control(bs, 0), bs, y, _)
      (bs, (Inl{(word(bs, 0, 0, h0), {==})}, {==}))
    case Inr{Tuple{+h0, Tuple{+b, Tuple{+n, Tuple{+k, Tuple{Tuple{Tuple{+h3, +h4}, _}, +ge}}}}}}:
      +most = {X.Fixed.most(z) : U32}
      +d = {H.Done(Mm.Buffers.settle(bs), x) : Mm.Buffers}
      gave.more(z, Sv.Spirv.control(bs, 0), bs, y, x, b, n, word(bs, 0, 4, h0), word(bs, 3, b, h3), word(bs, 4, n, h4),
        comes(Sv.Spirv.grow(bs, b, n, y, most), d, Equal.trans(Ms(), Se.Still(Sv.Spirv.grow(bs, b, n, y, most)), Sv.Spirv.grow(Mm.Buffers.settle(bs), b, n, y, most), Some{d}, Equal.sym(Ms(), Sv.Spirv.grow(Mm.Buffers.settle(bs), b, n, y, most), Se.Still(Sv.Spirv.grow(bs, b, n, y, most)), Se.grow(bs, b, n, y, most)), ge)))

# what the law has, for the buffers without marks
def Gets(+z: X.Fixed, +s: Fl.Step, +odd: Bool, +e: U32, +w: Nat, +a: S.All, +c: Maybe<&2, Nat>, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Gc.And(L.Epoch.few(e), X.Lanes.fine(w)), GoodA(a)), Gc.And(Gc.And(N.Between(Tu(z, s, odd, e, w), a, v), X.Ranked(c, z, Tu(z, s, odd, e, w), a, v)), Gc.And(Gc.And(N.Question.now(v, X.Fixed.two(z)), L.Kept(z, v)), Sizes(X.Fixed.two(z), v))))

def most.of(+z: X.Fixed, +v: Mm.Buffers, h: L.Kept(z, v)) -> Br.Pages.most(v, X.Fixed.most(z)):
  match h:
    case Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{pm, _}}}}, _}:
      pm

def whole(+z: X.Fixed, +v: Mm.Buffers, h: L.Kept(z, v)) -> Gc.And(H.Whole(v, 1), H.Whole(v, 2)):
  match h:
    case Tuple{Tuple{_, Tuple{_, Tuple{wh, _}}}, _}:
      wh

def after(+z: X.Fixed, +s: Fl.Step, +odd: Bool, +e: U32, +w: Nat, +a: S.All, +c: Maybe<&2, Nat>, +y: Maybe<&2, Nat>, +n: Nat, +bs: Mm.Buffers, +x: H.Act, +rp: Q.Reply, m: N.Means(Tu(z, s, odd, e, w), a), gt: Gets(z, s, odd, e, w, a, c, Mm.Buffers.settle(bs)), td: Ga.Told(X.Fixed.two(z), Mm.Buffers.settle(bs), x, n, rp),
  +pm: Br.Pages.most(H.To(Mm.Buffers.settle(bs), x, n), X.Fixed.most(z)), g: Gave(z, Sv.Spirv.control(bs, 0), bs, y, x)) -> L.Works.host.after(z, s, Me.Bit(odd), e, w, a, c, y, n, bs):
  match gt td g:
    case Tuple{Tuple{Tuple{+fe, +lf}, +gd}, Tuple{Tuple{+b, +k}, Tuple{Tuple{+qu, +kp}, +sz}}} Tuple{Tuple{+f, +fa}, Tuple{+ac, +es}} Tuple{+u, Tuple{+gv, +ew}}:
      +v = {Mm.Buffers.settle(bs) : Mm.Buffers}
      Inr{(m, (u, (gv, (%Equal.sym(Mm.Buffers, Mm.Buffers.settle(On.Fresh(u, n)), H.To(v, x, n), fresh(u, v, x, n, ew)) : L.Before(z, Tu(z, s, odd, e, w), a, c, _);
        before(c, z, s, odd, e, w, a, x, n, rp, v, fe, ((lf, gd), (sz, (f, (whole(z, v, kp), fa)))), f, ac, es, pm, qu, kp, based(z, odd, w, a, x, n, rp, v, ((lf, gd), (sz, (f, (whole(z, v, kp), fa))))), b, k)))))}

def told.fine(+two: Nat, +v: Mm.Buffers, +x: H.Act, +n: Nat, +rp: Q.Reply, h: Ga.Told(two, v, x, n, rp)) -> H.Fine(v, x):
  match h:
    case Tuple{Tuple{f, _}, _}:
      f

def served(+z: X.Fixed, +s: Fl.Step, +odd: Bool, +e: U32, +w: Nat, +a: S.All, +c: Maybe<&2, Nat>, +y: Maybe<&2, Nat>, +n: Nat, +bs: Mm.Buffers, m: N.Means(Tu(z, s, odd, e, w), a), +gt: Gets(z, s, odd, e, w, a, c, Mm.Buffers.settle(bs)), +pm: Br.Pages.most(Mm.Buffers.settle(bs), X.Fixed.most(z)),
  h: Ga.Served(X.Fixed.two(z), Mm.Buffers.settle(bs), y, X.Fixed.most(z), n)) -> L.Works.host.after(z, s, Me.Bit(odd), e, w, a, c, y, n, bs):
  match h:
    case Tuple{+x, Tuple{+rp, Tuple{+td, +wh}}}:
      +v = {Mm.Buffers.settle(bs) : Mm.Buffers}
      after(z, s, odd, e, w, a, c, y, n, bs, x, rp, m, gt, td, pages(v, x, n, y, X.Fixed.most(z), told.fine(X.Fixed.two(z), v, x, n, rp, td), pm, wh), gave(z, bs, x, y, wh))

def on(+z: X.Fixed, +s: Fl.Step, +odd: Bool, +e: U32, +w: Nat, +a: S.All, +c: Maybe<&2, Nat>, +y: Maybe<&2, Nat>, +n: Nat, +bs: Mm.Buffers, m: N.Means(Tu(z, s, odd, e, w), a), +gt: Gets(z, s, odd, e, w, a, c, Mm.Buffers.settle(bs)), +kn: Ga.Known(X.Fixed.two(z), Mm.Buffers.settle(bs), X.Fixed.most(z)),
  +pm: Br.Pages.most(Mm.Buffers.settle(bs), X.Fixed.most(z)), +qu: N.Question.now(Mm.Buffers.settle(bs), X.Fixed.two(z)), +n4: U32, +h4: S.Control.is(Mm.Buffers.settle(bs), 4, n4), +q: U32, +h0: S.Control.is(Mm.Buffers.settle(bs), 0, q), by: X.Asked.by(z, s, q)) -> L.Works.host.after(z, s, Me.Bit(odd), e, w, a, c, y, n, bs):
  match by:
    case Inl{+eq}:
      served(z, s, odd, e, w, a, c, y, n, bs, m, gt, pm, Ga.served(X.Fixed.two(z), Mm.Buffers.settle(bs), y, X.Fixed.most(z), n, n4, q, h4, h0, Inl{eq}, kn, qu))
    case Inr{Inl{+eq}}:
      served(z, s, odd, e, w, a, c, y, n, bs, m, gt, pm, Ga.served(X.Fixed.two(z), Mm.Buffers.settle(bs), y, X.Fixed.most(z), n, n4, q, h4, h0, Inr{eq}, kn, qu))
    case Inr{Inr{Inl{Tuple{+eq, +fr}}}}:
      Inl{Inl{(Equal.trans(U32, Sv.Spirv.control(bs, 0), q, 5, word(bs, 0, q, h0), eq), fr)}}
    case Inr{Inr{Inr{Tuple{+eq, +st}}}}:
      Inl{Inr{(Equal.trans(U32, Sv.Spirv.control(bs, 0), q, 6, word(bs, 0, q, h0), eq), st)}}

def all(+z: X.Fixed, +s: Fl.Step, +odd: Bool, +e: U32, +w: Nat, +a: S.All, +c: Maybe<&2, Nat>, +y: Maybe<&2, Nat>, +n: Nat, +bs: Mm.Buffers, +fine: X.Fixed.fine(z), +fw: Gc.And(L.Epoch.few(e), X.Lanes.fine(w)), m: GoodA(a) & N.Means(Tu(z, s, odd, e, w), a),
  bt: Gc.And(N.Between(Tu(z, s, odd, e, w), a, Mm.Buffers.settle(bs)), X.Ranked(c, z, Tu(z, s, odd, e, w), a, Mm.Buffers.settle(bs))), ask: X.Asked(z, s, Mm.Buffers.settle(bs)), +kp: L.Kept(z, Mm.Buffers.settle(bs)), +sz: Sizes(X.Fixed.two(z), Mm.Buffers.settle(bs))) -> L.Works.host.after(z, s, Me.Bit(odd), e, w, a, c, y, n, bs):
  match m bt ask:
    case Tuple{+gd, mn} Tuple{+b, +k} Tuple{+qu, Tuple{Tuple{+n4, +h4}, Tuple{+q, Tuple{+h0, by}}}}:
      +v = {Mm.Buffers.settle(bs) : Mm.Buffers}
      on(z, s, odd, e, w, a, c, y, n, bs, mn, ((fw, gd), ((b, k), ((qu, kp), sz))), known(z, v, fine, kp, counted(Tu(z, s, odd, e, w), a, v, b), sz), most.of(z, v, kp), qu, n4, h4, q, h0, by)

def sized.of(+z: X.Fixed, +v: Mm.Buffers, h: L.Kept(z, v)) -> Sizes(X.Fixed.two(z), v):
  (s, _) = h
  sizes(z, v, s)

def host.of(odd: Bool, +z: X.Fixed, +s: Fl.Step) -> @+e: U32 -> @+w: Nat -> @+a: S.All -> @+c: Maybe<&2, Nat> -> @+x: Maybe<&2, Nat> -> @+n: Nat -> @+bs: Mm.Buffers -> L.Works.host.goes(z, s, X.Bank(odd), e, w, a, c, x, n, bs):
  match odd:
    case True{}:
      +e => +w => +a => +c => +y => +n => +bs => +fine => gv => +fw => m => bt => ask => +kp => all(z, s, True{}, e, w, a, c, y, n, bs, fine, fw, good.means(Tu(z, s, True{}, e, w), a, m), bt, ask, kp, sized.of(z, Mm.Buffers.settle(bs), kp))
    case False{}:
      +e => +w => +a => +c => +y => +n => +bs => +fine => gv => +fw => m => bt => ask => +kp => all(z, s, False{}, e, w, a, c, y, n, bs, fine, fw, good.means(Tu(z, s, False{}, e, w), a, m), bt, ask, kp, sized.of(z, Mm.Buffers.settle(bs), kp))

# LAW: Works.host.law
def host() -> L.Works.host.law():
  +z => +s => +odd => host.of(odd, z, s)
