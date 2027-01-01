# An answer of the host keeps the state of the first module before the first call
# =================================================================================
#
# As lanes_boots_host.bend, for the first module: a Way goes on, and the words behind the machine stay 0, so the first lane never asks for itself. The buffers here are those of the machine without the questions of Wait.shader for the other
# module (../../Machine/proofs/wait.bend relates the two), so the status 7 does not come. As long as control has no slices (Early of lanes_solo.bend) this is not the state: nothing here says that a Way begins.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/impl.bend as Sv
import ../../Model/proofs/up.bend as Up
import ../../Model/proofs/pages.bend as Pg
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slice_view.bend as Sw
import ../../Machine/proofs/wait_host.bend as Wh
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/settle.bend as Se
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as A
import ./lanes_boots_host.bend as Bh
import ./lanes_solo.bend as So

# The state
# ---------

# the program has asked, and the host has not answered yet. As Solo of lanes_solo.bend, but with any status. cs: without marks
def Asked(+k: Nat, +d: B.Driver, +o: B.Says, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +w: Nat, +xs: Md.Bytes(), +cs: Mm.Buffers) -> Type:
  Sigma<Mm.Buffers, v => Sigma<S.Cpu, z => Gc.And(Gc.And(S.View.of(cs, 0n, N.Prog.two(g), v), S.Cpu.saved(z, v)),
    Gc.And(Gc.And(So.Blank(v, N.Prog.two(g)), A.Rest(g, r, 0, w, cs)), Gc.And(Gc.And(Hp.Ex(U32, q => S.Control.is(v, 0, q)), S.Control.is(v, 5, 0)), Gc.And(B.Memory(v), B.Count.zero(v))))) &
      So.Way(k, d, g, fx, s, Bh.Keep(Sv.Spirv.control(v, 0)), o, xs, z, v)>>

def Asks(+k: Nat, +d: B.Driver, +o: B.Says, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +w: Nat, +xs: Md.Bytes(), +bs: Mm.Buffers) -> Type:
  Asked(k, d, o, g, fx, s, r, w, xs, Mm.Buffers.settle(bs))

# what the host leaves
def Keeps(h: B.Served.to, +k: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +w: Nat) -> Type:
  match h:
    case B.Served.on{+o, +xs, +bs}:
      Sigma<Nat, j => Gc.Le(j, k) & So.Solo(j, d, o, g, fx, s, r, w, xs, bs)>
    case B.Served.end{}:
      Unit
    case B.Served.bad{}:
      Empty

# AN ANSWER KEEPS THE STATE, and what the host gets is what the turn gives. As B.Host.law
def Host.law() -> Type:
  @+k: Nat -> @+d: B.Driver -> @+o: B.Says -> @+g: N.Prog -> @+fx: Ss.Fix -> @+s: Fl.Step -> @+r: U32 -> @+w: Nat -> @+xs: Md.Bytes() -> @+bs: Mm.Buffers -> @+x: Maybe<&2, Nat> -> @+n: Nat -> S.Yes(U32.is_lt(B.Driver.most(d), 65536)) -> B.Driver.gives(d, x) ->
    Asks(k, d, o, g, fx, s, r, w, xs, bs) -> B.Host.fits(B.Status(bs), o, d, g, s, B.Host.said(bs)) & Keeps(B.Host.does(B.Status(bs), bs, o, xs, x, B.Driver.most(d), n), k, d, g, fx, s, r, w)

# The Way goes on
# ---------------

# the first lane has asked for nothing itself, and the program for no pages with the words of the lanes
def Mute(+two: Nat, +v: Mm.Buffers) -> Data:
  Gc.And(S.Link.is(v, two, G.At.asks(), 0), S.Link.is(v, two, G.At.short(), 0))

def mute.told(+two: Nat, +v: Mm.Buffers, h: Mute(two, v)) -> Mute(two, v):
  h

def mute.acts(+as: Bh.Acts(), +g: N.Prog, +r: U32, +e: U32, +w: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +i: Bh.All(as), +h: Bh.Side(g, r, e, w, z, v, cs), c: Mute(N.Prog.two(g), v)) -> Mute(N.Prog.two(g), Bh.Acts.do(as, v)):
  (a, b) = c
  (Bh.links(as, g, r, e, w, z, v, cs, G.At.asks(), 0, i, h, {==}, a), Bh.links(as, g, r, e, w, z, v, cs, G.At.short(), 0, i, h, {==}, b))

def near.refl(+keep: Bool, +two: Nat, +v: Mm.Buffers, h: S.Control.is(v, 5, 0)) -> So.Near(keep, two, v, v):
  +o = Sl.Slice.links(two)
  (({==}, {==}), (Inr{(Bh.both(2n, v, 0, 3n), (h, {==}))}, ((Bh.both(18n, v, 0, 16n), (Bh.both(3n, v, 0, 35n), (Bh.both(7n, v, 0, 39n), Bh.both(Nat.sub(o, 50n), v, 0, 50n)))), ((Inr{({==}, Inl{({==}, Unit{})})}, Inl{{==}}), ((Bh.both(4n, v, 0, Nat.add(o, 96n)), {==}), (Inl{{==}}, ({==}, {==})))))))

def early.refl(+two: Nat, +v: Mm.Buffers, h: S.Control.is(v, 5, 0)) -> So.Early.near(two, v, v):
  ((near.refl(True{}, two, v, h), {==}), (z => z, w => w))

def whole.rest(+two: Nat) -> Bh.Whole(two, 50n, Nat.sub(Sl.Slice.links(two), 50n)):
  ({==}, (%Equal.sym(Nat, Nat.add(50n, Nat.sub(Sl.Slice.links(two), 50n)), Sl.Slice.links(two), K.le.sub(50n, Sl.Slice.links(two), {==})) : Gc.Le(_, Sl.Slice.size(two)); A.link.all(two)))

# LEMMA: what may come after such an act may come before it
def near.act(+g: N.Prog, +r: U32, +e: U32, +w: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +u: Mm.Buffers, +keep: Bool, +a: A.Act, +q: Bh.Quiet.act(a), +h: Bh.Side(g, r, e, w, z, v, cs), low: Bh.Low.same(keep, v, A.Act.do(a, v)), n: So.Near(keep, N.Prog.two(g), A.Act.do(a, v), u)) -> So.Near(keep, N.Prog.two(g), v, u):
  (f0, (_, f1)) = low
  ((e0, sz), (k, ((a1, (a2, (a3, a4))), ((p1, p2), ((l4, lm), (g1, (g2, e3))))))) = n
  +as : Bh.Acts() = [a]
  +as2 : Bh.Acts() = Nil{}
  +two = N.Prog.two(g)
  +x : Bh.All(as) = (Bh.act.is(a, q), Unit{})
  +x2 : Bh.All(as2) = Unit{}
  +v2 = A.Act.do(a, v)
  +es = {Equal.cong(Bh.MB(), Maybe<&2, U32>, m => W.Size.of(m), Mm.Buffers.at(v, 1), Mm.Buffers.at(v2, 1), Bh.act.other(a, v, 1, {==}, q)) : {W.Size(v, 1) == W.Size(v2, 1) : Maybe<&2, U32>}}
  ((Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, 0), Me.Read(v2, 0, 0), Me.Read(u, 0, 0), f0, e0), B.size.back(v, v2, u, 0, Bh.acts.size(as2, as, g, r, e, w, z, v, cs, x2, x, h), sz)),
    (Bh.low.back(keep, v, v2, u, es, f1, k), ((Bh.both.back(18n, as, as2, g, r, e, w, z, v, cs, u, 16n, 18n, x, x2, h, ({==}, {==}), {==}, a1), (Bh.both.back(3n, as, as2, g, r, e, w, z, v, cs, u, 35n, 3n, x, x2, h, ({==}, {==}), {==}, a2),
        (Bh.both.back(7n, as, as2, g, r, e, w, z, v, cs, u, 39n, 7n, x, x2, h, ({==}, {==}), {==}, a3), Bh.both.back(Nat.sub(Sl.Slice.links(two), 50n), as, as2, g, r, e, w, z, v, cs, u, 50n, Nat.sub(Sl.Slice.links(two), 50n), x, x2, h, whole.rest(two), K.le.refl(Nat.sub(Sl.Slice.links(two), 50n)), a4)))),
      ((Bh.count.back(Unit, Unit, v, v2, u, Bh.read.two(as, as2, g, r, e, w, z, v, cs, 34, x, x2, h, {==}), es, t => t, p1), Bh.pages.back.of(v, v2, u, 38, 2, Bh.read.two(as, as2, g, r, e, w, z, v, cs, 38, x, x2, h, {==}), p2)),
        ((Bh.both.back(4n, as, as2, g, r, e, w, z, v, cs, u, Nat.add(Sl.Slice.links(two), 96n), 4n, x, x2, h, Bh.whole.bulk(two), {==}, l4), Equal.trans(Maybe<&2, U32>, S.Link(v, two, G.At.mode()), S.Link(v2, two, G.At.mode()), S.Link(u, two, G.At.mode()), Bh.read.two(as, as2, g, r, e, w, z, v, cs, U32.add(Gr.U(Sl.Slice.links(two)), G.At.mode()), x, x2, h, A.link.far(G.At.mode(), two, Bh.side.fits(g, r, e, w, z, v, cs, h), {==})), lm)),
          (Bh.memory.back(two, v, v2, u, (Bh.read.two(as, as2, g, r, e, w, z, v, cs, G.Reg.base(), x, x2, h, {==}), Bh.read.two(as, as2, g, r, e, w, z, v, cs, U32.add(Gr.U(Sl.Slice.links(two)), G.At.mode()), x, x2, h, A.link.far(G.At.mode(), two, Bh.side.fits(g, r, e, w, z, v, cs, h), {==}))), Bh.act.other(a, v, 1, {==}, q), g1), (Bh.arrays.back(v, v2, u, Bh.act.other(a, v, 2, {==}, q), g2), Equal.trans(Bh.MB(), Mm.Buffers.at(v, 3), Mm.Buffers.at(v2, 3), Mm.Buffers.at(u, 3), Bh.act.other(a, v, 3, {==}, q), e3))))))))

def way.act(k: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: B.Says, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +keep: Bool, +a: A.Act, +q: Bh.Quiet.act(a), +h: Bh.Side(g, r, e, w, z, v, cs), +low: Bh.Low.same(keep, v, A.Act.do(a, v)),
  way: So.Way(k, dr, g, fx, s, keep, o, xs, z, v)) -> So.Way(k, dr, g, fx, s, keep, o, xs, z, A.Act.do(a, v)):
  match k way:
    case 0n x:
      x
    case 1n+p Tuple{t, f}:
      (t, +u => n => f(u)(near.act(g, r, e, w, z, v, cs, u, keep, a, q, h, low, n)))

# The answers
# -----------

# Solo on settled buffers, for any epoch
def Body(+k: Nat, +o: B.Says, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +xs: Md.Bytes(), +cs: Mm.Buffers) -> Type:
  Sigma<Mm.Buffers, v => Sigma<S.Cpu, z => Sigma<Bool, keep => Gc.And(Gc.And(S.View.of(cs, 0n, N.Prog.two(g), v), Gc.And(S.Cpu.saved(z, v), S.Control.is(v, 0, 0))),
    Gc.And(Gc.And(Gc.And(B.Root.quiet(N.Prog.two(g), e, v), Mute(N.Prog.two(g), v)), A.Rest(g, r, e, w, cs)), Gc.And(S.Control.is(v, 5, 0), Gc.And(B.Memory(v), B.Count.zero(v))))) & So.Way(k, dr, g, fx, s, keep, o, xs, z, v)>>>

def Answer(+k: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, h: B.Served.to) -> Type:
  match h:
    case B.Served.on{+o, +xs, +cs}:
      Sigma<Nat, j => Gc.Le(j, k) & Body(j, o, dr, g, fx, s, r, e, w, xs, cs)>
    case B.Served.end{}:
      Unit
    case B.Served.bad{}:
      Empty

def Fed(+k: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: B.Says, +xs: Md.Bytes(), +m: Bh.MS()) -> Type:
  Answer(k, dr, g, fx, s, r, e, w, Bh.Host.on(m, o, xs))

def Done(+k: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +n: Nat, +o: B.Says, +xs: Md.Bytes(), +cs: Mm.Buffers, +x: Maybe<&2, Nat>, +most: U32) -> Type:
  B.Host.fits(n, o, dr, g, s, B.Host.said(cs)) & Answer(k, dr, g, fx, s, r, e, w, Bh.Host.does(n, cs, o, xs, x, most))

def ready.of(+k: Nat, +o: B.Says, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +keep: Bool, st: S.Control.is(v, 0, 0), told: Mute(N.Prog.two(g), v), +five: S.Control.is(v, 5, 0), m: B.Memory(v), c: B.Count.zero(v),
  h: Bh.Side(g, r, e, w, z, v, cs), road: So.Way(k, dr, g, fx, s, keep, o, xs, z, v)) -> Body(k, o, dr, g, fx, s, r, e, w, xs, cs):
  (x, (y, (q, t))) = h
  (v, (z, (keep, (((x, (y, st)), (((q, told), t), (five, (m, c)))), road))))

def ready(+k: Nat, +o: B.Says, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +keep: Bool, told: Mute(N.Prog.two(g), B.Served(v)), +five: S.Control.is(v, 5, 0), m: B.Memory(v), c: B.Count.zero(v),
  +h: Bh.Side(g, r, e, w, z, v, cs), road: So.Way(k, dr, g, fx, s, keep, o, xs, z, B.Served(v))) -> Body(k, o, dr, g, fx, s, r, e, w, xs, B.Served(cs)):
  +fine = {Bh.zero.fine(g, r, e, w, z, v, cs, h) : A.Act.fine(Bh.Zero(), v)}
  ready.of(k, o, dr, g, fx, s, r, e, w, xs, z, B.Served(v), B.Served(cs), keep, Bh.zero.read(v, K.p2.snd(S.Yes(U32.is_lt(0, 5)), W.In(v, 0, 0), fine)), told, Bh.word(Bh.Zero(), v, 5, 0, fine, {==}, five), Bh.zero.memory(v, m), Bh.zero.count(v, fine, c),
    Bh.zero.side(g, r, e, w, z, v, cs, h), road)

def fed.of(+k: Nat, +o: B.Says, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +as: Bh.Acts(), +i: Bh.All(as), +h: Bh.Side(g, r, e, w, z, v, cs), calm: Mute(N.Prog.two(g), v), five: S.Control.is(v, 5, 0), m: B.Memory(Bh.Acts.do(as, v)),
  c: B.Count.zero(Bh.Acts.do(as, v)), road: So.Way(k, dr, g, fx, s, True{}, o, xs, z, B.Served(Bh.Acts.do(as, v)))) -> Fed(1n+k, dr, g, fx, s, r, e, w, o, xs, Some{Bh.Acts.do(as, cs)}):
  +side2 = {Bh.sides(as, g, r, e, w, z, v, cs, i, h) : Bh.Side(g, r, e, w, z, Bh.Acts.do(as, v), Bh.Acts.do(as, cs))}
  (k, (K.lt.weak(k, 1n+k, K.le.lt(k, 1n+k, K.le.refl(1n+k))), ready(k, o, dr, g, fx, s, r, e, w, xs, z, Bh.Acts.do(as, v), Bh.Acts.do(as, cs), True{},
    mute.told(N.Prog.two(g), B.Served(Bh.Acts.do(as, v)), mute.acts([Bh.Zero()], g, r, e, w, z, Bh.Acts.do(as, v), Bh.Acts.do(as, cs), ({==}, Unit{}), side2, mute.acts(as, g, r, e, w, z, v, cs, i, h, calm))),
    Bh.words(as, g, r, e, w, z, v, cs, 5, 0, i, h, {==}, five), m, c, side2, road)))

def fed(+k: Nat, +o: B.Says, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +u: Mm.Buffers, +m: Bh.MS(), h: Bh.Side(g, r, e, w, z, v, cs), mem: B.Memory(v), calm: Mute(N.Prog.two(g), v), five: S.Control.is(v, 5, 0),
  t: Bh.Twin(u, m, v, cs), c: B.Count.zero(u), road: So.Way(k, dr, g, fx, s, True{}, o, xs, z, B.Served(u))) -> Fed(1n+k, dr, g, fx, s, r, e, w, o, xs, m):
  (+as, (i, (+ew, (+em, es)))) = t
  %Equal.sym(Bh.MS(), m, Some{Bh.Acts.do(as, cs)}, em) : Fed(1n+k, dr, g, fx, s, r, e, w, o, xs, _)
  fed.of(k, o, dr, g, fx, s, r, e, w, xs, z, v, cs, as, i, h, calm, five, (%ew : B.Memory(_); Bh.memory.size(u, v, es, mem)), (%ew : B.Count.zero(_); c), (%ew : So.Way(k, dr, g, fx, s, True{}, o, xs, z, B.Served(_)); road))

def input.asked(+k: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +x: List<&2, Word(8n)>, +rest: Md.Bytes(), +h: Bh.Side(g, r, e, w, z, v, cs), mem: B.Memory(v), calm: Mute(N.Prog.two(g), v), five: S.Control.is(v, 5, 0),
  t: Sigma<U32, a => Sigma<U32, n => Sigma<Mm.Buffers, u => Gc.And(B.Asked(v, a, n), Gc.And({Sv.Spirv.put(v, a, n, x) == Some{u} : Bh.MS()}, B.Count.zero(u))) & So.Way(k, dr, g, fx, s, True{}, B.Wants(x, n), B.Inputs(x, n, rest), z, B.Served(u))>>>) ->
  Fed(1n+k, dr, g, fx, s, r, e, w, B.Wants(x, Sv.Spirv.control(cs, 4)), B.Inputs(x, Sv.Spirv.control(cs, 4), rest), Sv.Spirv.put(cs, Sv.Spirv.control(cs, 3), Sv.Spirv.control(cs, 4), x)):
  (+a, (+n, (+u, (((h3, h4), (ep, c)), road)))) = t
  %Equal.sym(U32, Sv.Spirv.control(cs, 3), a, Bh.asked(g, r, e, w, z, v, cs, h, 3, a, h3)) : Fed(1n+k, dr, g, fx, s, r, e, w, B.Wants(x, Sv.Spirv.control(cs, 4)), B.Inputs(x, Sv.Spirv.control(cs, 4), rest), Sv.Spirv.put(cs, _, Sv.Spirv.control(cs, 4), x))
  %Equal.sym(U32, Sv.Spirv.control(cs, 4), n, Bh.asked(g, r, e, w, z, v, cs, h, 4, n, h4)) : Fed(1n+k, dr, g, fx, s, r, e, w, B.Wants(x, _), B.Inputs(x, _, rest), Sv.Spirv.put(cs, a, _, x))
  fed(k, B.Wants(x, n), dr, g, fx, s, r, e, w, B.Inputs(x, n, rest), z, v, cs, u, Sv.Spirv.put(cs, a, n, x), h, mem, calm, five, Bh.put(v, cs, N.Prog.two(g), a, n, x, u, Bh.side.view(g, r, e, w, z, v, cs, h), ep), c, road)

def input.fits(b: Bool, +k: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +x: List<&2, Word(8n)>, +rest: Md.Bytes(), +eb: {Sv.Spirv.input.fits(List.length(&2, Word(8n), x)) == b : Bool}, +h: Bh.Side(g, r, e, w, z, v, cs), mem: B.Memory(v), calm: Mute(N.Prog.two(g), v), five: S.Control.is(v, 5, 0),
  f: B.Road.input(So.Goes(k, dr, g, fx, s), Con{x, rest}, z, v)) ->
  Answer(1n+k, dr, g, fx, s, r, e, w, Bool.pick(B.Served.to, b, Bh.Host.on(Sv.Spirv.put(cs, Sv.Spirv.control(cs, 3), Sv.Spirv.control(cs, 4), x), B.Wants(x, Sv.Spirv.control(cs, 4)), B.Inputs(x, Sv.Spirv.control(cs, 4), rest)), B.Served.end{})):
  match b:
    case True{}:
      input.asked(k, dr, g, fx, s, r, e, w, z, v, cs, x, rest, h, mem, calm, five, f(eb))
    case False{}:
      Unit{}

def input(+k: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +h: Bh.Side(g, r, e, w, z, v, cs), mem: B.Memory(v), calm: Mute(N.Prog.two(g), v), five: S.Control.is(v, 5, 0), f: B.Road.input(So.Goes(k, dr, g, fx, s), xs, z, v)) ->
  Answer(1n+k, dr, g, fx, s, r, e, w, Bh.Host.input(cs, Sv.Spirv.control(cs, 3), Sv.Spirv.control(cs, 4), xs)):
  match xs f:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} f0:
      input.fits(Sv.Spirv.input.fits(List.length(&2, Word(8n), x)), k, dr, g, fx, s, r, e, w, z, v, cs, x, rest, {==}, h, mem, calm, five, f0)

def more(+k: Nat, +o: B.Says, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +keep: Bool, +a: U32, +b: Mm.Buffer, +x: Maybe<&2, Nat>, +n: U32, +most: U32, +h0: S.Yes(U32.is_lt(0, a)), +h3: S.Yes(U32.is_lt(a, 3)), +hm: S.Yes(U32.is_lt(most, 65536)),
  +eb: {Mm.Buffers.at(v, a) == Some{b} : Bh.MB()}, +h: Bh.Side(g, r, e, w, z, v, cs), mem: B.Memory(v), q: Mute(N.Prog.two(g), v), five: S.Control.is(Bh.Acts.do(Bh.More(a, b, Bh.Grown(x, n, most, b)), v), 5, 0), c: B.Count.zero(Bh.Acts.do(Bh.More(a, b, Bh.Grown(x, n, most, b)), v)),
  road: So.Way(k, dr, g, fx, s, keep, o, xs, z, B.Served(Bh.Acts.do(Bh.More(a, b, Bh.Grown(x, n, most, b)), v)))) -> Body(k, o, dr, g, fx, s, r, e, w, xs, B.Served(Bh.Acts.do(Bh.More(a, b, Bh.Grown(x, n, most, b)), cs))):
  +p = Bh.Grown(x, n, most, b)
  +i : Bh.All(Bh.More(a, b, p)) = Bh.more.all(a, b, p, h0, h3)
  +i2 : Bh.All([A.Act.buffer{a, Bh.Page(b, p)}, A.Act.word{4, p}, Bh.Zero()]) = (K.p2.fst(Bh.Is(A.Act.buffer{a, Bh.Page(b, p)}), Bh.All([A.Act.word{4, p}]), i), ({==}, ({==}, Unit{})))
  ready(k, o, dr, g, fx, s, r, e, w, xs, z, Bh.Acts.do(Bh.More(a, b, p), v), Bh.Acts.do(Bh.More(a, b, p), cs), keep,
    mute.acts([A.Act.buffer{a, Bh.Page(b, p)}, A.Act.word{4, p}, Bh.Zero()], g, r, e, w, z, v, cs, i2, h, q),
    five, Bh.more.memory(U32.is_eq(1, a), v, a, b, x, n, most, {==}, eb, hm, mem), c, Bh.sides(Bh.More(a, b, p), g, r, e, w, z, v, cs, i, h), road)

def pages(+k: Nat, +o: B.Says, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +a: U32, +n: U32, +u: Mm.Buffers, +x: Maybe<&2, Nat>, +most: U32, +h0: S.Yes(U32.is_lt(0, a)), +h3: S.Yes(U32.is_lt(a, 3)), +hm: S.Yes(U32.is_lt(most, 65536)), +m: Bh.MS(),
  +h: Bh.Side(g, r, e, w, z, v, cs), mem: B.Memory(v), q: Mute(N.Prog.two(g), v), five: S.Control.is(v, 5, 0), t: Bh.Wider(u, m, v, cs, a, n, x, most), c: B.Count.zero(u), road: So.Way(k, dr, g, fx, s, True{}, o, xs, z, B.Served(u))) -> Fed(1n+k, dr, g, fx, s, r, e, w, o, xs, m):
  (+b, (+eb, (+eu, +em))) = t
  +p = Bh.Grown(x, n, most, b)
  %Equal.sym(Bh.MS(), m, Some{Bh.Acts.do(Bh.More(a, b, p), cs)}, em) : Fed(1n+k, dr, g, fx, s, r, e, w, o, xs, _)
  (k, (K.lt.weak(k, 1n+k, K.le.lt(k, 1n+k, K.le.refl(1n+k))), more(k, o, dr, g, fx, s, r, e, w, xs, z, v, cs, True{}, a, b, x, n, most, h0, h3, hm, eb, h, mem, q,
    Bh.words(Bh.More(a, b, p), g, r, e, w, z, v, cs, 5, 0, Bh.more.all(a, b, p, h0, h3), h, {==}, five), (%eu : B.Count.zero(_); c), (%eu : So.Way(k, dr, g, fx, s, True{}, o, xs, z, B.Served(_)); road))))

def asks.pages(+k: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: B.Says, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +x: Maybe<&2, Nat>, +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), +h: Bh.Side(g, r, e, w, z, v, cs), mem: B.Memory(v), calm: Mute(N.Prog.two(g), v),
  five: S.Control.is(v, 5, 0), t: Sigma<U32, a => Sigma<U32, n => Sigma<Mm.Buffers, u => Gc.And(Gc.And(Gc.And(S.Yes(U32.is_lt(0, a)), B.Whole(v, a)), B.Asked(v, a, n)), Gc.And({Sv.Spirv.grow(v, a, n, x, most) == Some{u} : Bh.MS()}, B.Count.zero(u))) & So.Way(k, dr, g, fx, s, True{}, o, xs, z, B.Served(u))>>>) ->
  Fed(1n+k, dr, g, fx, s, r, e, w, o, xs, Sv.Spirv.grow(cs, Sv.Spirv.control(cs, 3), Sv.Spirv.control(cs, 4), x, most)):
  (+a, (+n, (+u, ((((+h0, _), (+h3, h4)), (+eg, c)), road)))) = t
  +l3 = {Bh.pick.true(U32.is_lt(a, 3), Bh.Grow(v, a, n, x, most, Mm.Buffers.at(v, a)), u, eg) : S.Yes(U32.is_lt(a, 3))}
  %Equal.sym(U32, Sv.Spirv.control(cs, 3), a, Bh.asked(g, r, e, w, z, v, cs, h, 3, a, h3)) : Fed(1n+k, dr, g, fx, s, r, e, w, o, xs, Sv.Spirv.grow(cs, _, Sv.Spirv.control(cs, 4), x, most))
  %Equal.sym(U32, Sv.Spirv.control(cs, 4), n, Bh.asked(g, r, e, w, z, v, cs, h, 4, n, h4)) : Fed(1n+k, dr, g, fx, s, r, e, w, o, xs, Sv.Spirv.grow(cs, a, _, x, most))
  pages(k, o, dr, g, fx, s, r, e, w, xs, z, v, cs, a, n, u, x, most, h0, l3, hm, Sv.Spirv.grow(cs, a, n, x, most), h, mem, calm, five,
    Bh.grow(v, cs, a, n, x, most, u, Bh.shared(a, v, cs, N.Prog.two(g), h0, l3, Bh.side.view(g, r, e, w, z, v, cs, h)), eg), c, road)

def asks.input(o: B.Says, +k: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +x: Maybe<&2, Nat>, +most: U32, +h: Bh.Side(g, r, e, w, z, v, cs), mem: B.Memory(v), calm: Mute(N.Prog.two(g), v), five: S.Control.is(v, 5, 0),
  t: So.Way.at(So.Goes(k, dr, g, fx, s), Bh.Later(k, dr, g, fx, s), dr, g, fx, s, xs, z, v, 1n, o)) -> Done(1n+k, dr, g, fx, s, r, e, w, 1n, o, xs, cs, x, most):
  match o t:
    case B.Says.wants{} f:
      (Unit{}, input(k, dr, g, fx, s, r, e, w, xs, z, v, cs, h, mem, calm, five, f))
    case B.Says.has{} no:
      Bh.never(Done(1n+k, dr, g, fx, s, r, e, w, 1n, B.Says.has{}, xs, cs, x, most), no)
    case B.Says.gives{+y} no:
      Bh.never(Done(1n+k, dr, g, fx, s, r, e, w, 1n, B.Says.gives{y}, xs, cs, x, most), no)

def asks.halt(o: B.Says, +k: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +x: Maybe<&2, Nat>, +most: U32, +h: Bh.Side(g, r, e, w, z, v, cs), t: So.Way.at(So.Goes(k, dr, g, fx, s), Bh.Later(k, dr, g, fx, s), dr, g, fx, s, xs, z, v, 2n, o)) -> Done(1n+k, dr, g, fx, s, r, e, w, 2n, o, xs, cs, x, most):
  match o t:
    case B.Says.gives{Fs.Turn.halt{+out}} f:
      (Bh.said.of(g, r, e, w, z, v, cs, out, h, f), Unit{})
    case B.Says.gives{Fs.Turn.ask{+req, +f}} no:
      Bh.never(Done(1n+k, dr, g, fx, s, r, e, w, 2n, B.Says.gives{Fs.Turn.ask{req, f}}, xs, cs, x, most), no)
    case B.Says.gives{Fs.Turn.none{}} no:
      Bh.never(Done(1n+k, dr, g, fx, s, r, e, w, 2n, B.Says.gives{Fs.Turn.none{}}, xs, cs, x, most), no)
    case B.Says.gives{Fs.Turn.wrong{}} no:
      Bh.never(Done(1n+k, dr, g, fx, s, r, e, w, 2n, B.Says.gives{Fs.Turn.wrong{}}, xs, cs, x, most), no)
    case B.Says.gives{Fs.Turn.more{}} no:
      Bh.never(Done(1n+k, dr, g, fx, s, r, e, w, 2n, B.Says.gives{Fs.Turn.more{}}, xs, cs, x, most), no)
    case B.Says.wants{} no:
      Bh.never(Done(1n+k, dr, g, fx, s, r, e, w, 2n, B.Says.wants{}, xs, cs, x, most), no)
    case B.Says.has{} no:
      Bh.never(Done(1n+k, dr, g, fx, s, r, e, w, 2n, B.Says.has{}, xs, cs, x, most), no)

def asks.says(+k: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +h: Bh.Side(g, r, e, w, z, v, cs), mem: B.Memory(v), c: B.Count.zero(v), calm: Mute(N.Prog.two(g), v), five: S.Control.is(v, 5, 0), road: So.Way(k, dr, g, fx, s, False{}, B.Says.wants{}, xs, z, B.Served(v))) ->
  Answer(1n+k, dr, g, fx, s, r, e, w, B.Served.on{B.Says.wants{}, xs, B.Served(cs)}):
  (k, (K.lt.weak(k, 1n+k, K.le.lt(k, 1n+k, K.le.refl(1n+k))), ready(k, B.Says.wants{}, dr, g, fx, s, r, e, w, xs, z, v, cs, False{}, mute.told(N.Prog.two(g), B.Served(v), mute.acts([Bh.Zero()], g, r, e, w, z, v, cs, ({==}, Unit{}), h, calm)), five, mem, c, h, road)))

def asks.ask(o: B.Says, +k: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +x: Maybe<&2, Nat>, +most: U32, +h: Bh.Side(g, r, e, w, z, v, cs), mem: B.Memory(v), c: B.Count.zero(v), calm: Mute(N.Prog.two(g), v), five: S.Control.is(v, 5, 0),
  t: So.Way.at(So.Goes(k, dr, g, fx, s), Bh.Later(k, dr, g, fx, s), dr, g, fx, s, xs, z, v, 3n, o)) -> Done(1n+k, dr, g, fx, s, r, e, w, 3n, o, xs, cs, x, most):
  match o t:
    case B.Says.gives{Fs.Turn.ask{+req, +f}} Tuple{y, road}:
      (Bh.said.of(g, r, e, w, z, v, cs, req, h, y), asks.says(k, dr, g, fx, s, r, e, w, xs, z, v, cs, h, mem, c, calm, five, road))
    case B.Says.gives{Fs.Turn.halt{+out}} no:
      Bh.never(Done(1n+k, dr, g, fx, s, r, e, w, 3n, B.Says.gives{Fs.Turn.halt{out}}, xs, cs, x, most), no)
    case B.Says.gives{Fs.Turn.none{}} no:
      Bh.never(Done(1n+k, dr, g, fx, s, r, e, w, 3n, B.Says.gives{Fs.Turn.none{}}, xs, cs, x, most), no)
    case B.Says.gives{Fs.Turn.wrong{}} no:
      Bh.never(Done(1n+k, dr, g, fx, s, r, e, w, 3n, B.Says.gives{Fs.Turn.wrong{}}, xs, cs, x, most), no)
    case B.Says.gives{Fs.Turn.more{}} no:
      Bh.never(Done(1n+k, dr, g, fx, s, r, e, w, 3n, B.Says.gives{Fs.Turn.more{}}, xs, cs, x, most), no)
    case B.Says.wants{} no:
      Bh.never(Done(1n+k, dr, g, fx, s, r, e, w, 3n, B.Says.wants{}, xs, cs, x, most), no)
    case B.Says.has{} no:
      Bh.never(Done(1n+k, dr, g, fx, s, r, e, w, 3n, B.Says.has{}, xs, cs, x, most), no)

def asks.none(o: B.Says, +k: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +x: Maybe<&2, Nat>, +most: U32, t: So.Way.at(So.Goes(k, dr, g, fx, s), Bh.Later(k, dr, g, fx, s), dr, g, fx, s, xs, z, v, 6n, o)) -> Done(1n+k, dr, g, fx, s, r, e, w, 6n, o, xs, cs, x, most):
  match o t:
    case B.Says.gives{Fs.Turn.none{}} _:
      (Unit{}, Unit{})
    case B.Says.gives{Fs.Turn.halt{+out}} no:
      Bh.never(Done(1n+k, dr, g, fx, s, r, e, w, 6n, B.Says.gives{Fs.Turn.halt{out}}, xs, cs, x, most), no)
    case B.Says.gives{Fs.Turn.ask{+req, +f}} no:
      Bh.never(Done(1n+k, dr, g, fx, s, r, e, w, 6n, B.Says.gives{Fs.Turn.ask{req, f}}, xs, cs, x, most), no)
    case B.Says.gives{Fs.Turn.wrong{}} no:
      Bh.never(Done(1n+k, dr, g, fx, s, r, e, w, 6n, B.Says.gives{Fs.Turn.wrong{}}, xs, cs, x, most), no)
    case B.Says.gives{Fs.Turn.more{}} no:
      Bh.never(Done(1n+k, dr, g, fx, s, r, e, w, 6n, B.Says.gives{Fs.Turn.more{}}, xs, cs, x, most), no)
    case B.Says.wants{} no:
      Bh.never(Done(1n+k, dr, g, fx, s, r, e, w, 6n, B.Says.wants{}, xs, cs, x, most), no)
    case B.Says.has{} f:
      (f, Unit{})

def go(n: Nat, +k: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: B.Says, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +x: Maybe<&2, Nat>, +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), +em: {B.Driver.most(dr) == most : U32}, +gv: B.Driver.gives(dr, x), +h: Bh.Side(g, r, e, w, z, v, cs),
  mem: B.Memory(v), c: B.Count.zero(v), calm: Mute(N.Prog.two(g), v), five: S.Control.is(v, 5, 0), t: So.Way.at(So.Goes(k, dr, g, fx, s), Bh.Later(k, dr, g, fx, s), dr, g, fx, s, xs, z, v, 1n+n, o)) -> Done(1n+k, dr, g, fx, s, r, e, w, 1n+n, o, xs, cs, x, most):
  match n t:
    case 0n f:
      asks.input(o, k, dr, g, fx, s, r, e, w, xs, z, v, cs, x, most, h, mem, calm, five, f)
    case 1n f:
      asks.halt(o, k, dr, g, fx, s, r, e, w, xs, z, v, cs, x, most, h, f)
    case 2n f:
      asks.ask(o, k, dr, g, fx, s, r, e, w, xs, z, v, cs, x, most, h, mem, c, calm, five, f)
    case 3n f:
      (Unit{}, asks.pages(k, dr, g, fx, s, r, e, w, o, xs, z, v, cs, x, most, hm, h, mem, calm, five, (%em : Sigma<U32, a => Sigma<U32, n => Sigma<Mm.Buffers, u => Gc.And(Gc.And(Gc.And(S.Yes(U32.is_lt(0, a)), B.Whole(v, a)), B.Asked(v, a, n)), Gc.And({Sv.Spirv.grow(v, a, n, x, _) == Some{u} : Bh.MS()}, B.Count.zero(u))) & So.Way(k, dr, g, fx, s, True{}, o, xs, z, B.Served(u))>>>; f(x)(gv))))
    case 4n f:
      (f, Unit{})
    case 5n f:
      asks.none(o, k, dr, g, fx, s, r, e, w, xs, z, v, cs, x, most, f)
    case 6n++p no:
      Bh.never(Done(1n+k, dr, g, fx, s, r, e, w, 7n+p, o, xs, cs, x, most), no)

def rests(+k: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: B.Says, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +x: Maybe<&2, Nat>, +most: U32, +h: Bh.Side(g, r, e, w, z, v, cs), mem: B.Memory(v), c: B.Count.zero(v), st: S.Control.is(v, 0, 0), calm: Mute(N.Prog.two(g), v), five: S.Control.is(v, 5, 0),
  road: So.Way(k, dr, g, fx, s, False{}, o, xs, z, v)) -> Done(k, dr, g, fx, s, r, e, w, 0n, o, xs, cs, x, most):
  (Unit{}, (k, (K.le.refl(k), ready(k, o, dr, g, fx, s, r, e, w, xs, z, v, cs, False{}, mute.told(N.Prog.two(g), B.Served(v), mute.acts([Bh.Zero()], g, r, e, w, z, v, cs, ({==}, Unit{}), h, calm)), five, mem, c, h,
    way.act(k, dr, g, fx, s, r, e, w, o, xs, z, v, cs, False{}, Bh.Zero(), {==}, h, (Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, 0), Some{0}, Me.Read(B.Served(v), 0, 0), st, Equal.sym(Maybe<&2, U32>, Me.Read(B.Served(v), 0, 0), Some{0}, Bh.zero.read(v, Bh.view.in(g, r, e, w, z, v, cs, h, 0, {==})))), (Equal.sym(Maybe<&2, U32>, Me.Read(B.Served(v), 0, 4), Me.Read(v, 0, 4), Wh.kept(v, 0, 0, 4, Bh.view.in(g, r, e, w, z, v, cs, h, 0, {==}), {==})), Inl{{==}})), road)))))

def by.steps(k: Nat, +n: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: B.Says, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +x: Maybe<&2, Nat>, +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), +em: {B.Driver.most(dr) == most : U32}, +gv: B.Driver.gives(dr, x), +q: U32, +eq: {U32.to_nat(q) == 1n+n : Nat}, +ek: {Bh.Keep(q) == True{} : Bool}, +ev: {Sv.Spirv.control(v, 0) == q : U32},
  +h: Bh.Side(g, r, e, w, z, v, cs), mem: B.Memory(v), c: B.Count.zero(v), calm: Mute(N.Prog.two(g), v), +five: S.Control.is(v, 5, 0), road: So.Way(k, dr, g, fx, s, True{}, o, xs, z, v)) -> Done(k, dr, g, fx, s, r, e, w, 1n+n, o, xs, cs, x, most):
  match k road:
    case 0n no:
      Bh.never(Done(0n, dr, g, fx, s, r, e, w, 1n+n, o, xs, cs, x, most), no)
    case 1n++p Tuple{_, f}:
      go(n, p, dr, g, fx, s, r, e, w, o, xs, z, v, cs, x, most, hm, em, gv, h, mem, c, calm, five,
        (%Equal.trans(Nat, B.Status(v), U32.to_nat(q), 1n+n, Equal.cong(U32, Nat, y => U32.to_nat(y), Sv.Spirv.control(v, 0), q, ev), eq) : So.Way.at(So.Goes(p, dr, g, fx, s), Bh.Later(p, dr, g, fx, s), dr, g, fx, s, xs, z, v, _, o); f(v)(near.refl(True{}, N.Prog.two(g), v, five))))

def by.status(n: Nat, +k: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: B.Says, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +x: Maybe<&2, Nat>, +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), +em: {B.Driver.most(dr) == most : U32}, +gv: B.Driver.gives(dr, x), +q: U32, +eq: {U32.to_nat(q) == n : Nat}, +st: S.Control.is(v, 0, q),
  +h: Bh.Side(g, r, e, w, z, v, cs), mem: B.Memory(v), c: B.Count.zero(v), calm: Mute(N.Prog.two(g), v), +five: S.Control.is(v, 5, 0), road: So.Way(k, dr, g, fx, s, Bh.Keep(q), o, xs, z, v)) -> Done(k, dr, g, fx, s, r, e, w, n, o, xs, cs, x, most):
  match n eq:
    case 0n +e0:
      +q0 : {q == 0 : U32} = Equal.trans(U32, q, U32.from_nat(U32.to_nat(q)), 0, Equal.sym(U32, U32.from_nat(U32.to_nat(q)), q, Na.from.to(q)), Equal.cong(Nat, U32, m => U32.from_nat(m), U32.to_nat(q), 0n, e0))
      rests(k, dr, g, fx, s, r, e, w, o, xs, z, v, cs, x, most, h, mem, c, (%q0 : S.Control.is(v, 0, _); st), calm, five, (%q0 : So.Way(k, dr, g, fx, s, Bh.Keep(_), o, xs, z, v); road))
    case 1n++m +e1:
      +ek = {Bh.keep.yes(q, m, e1) : {Bh.Keep(q) == True{} : Bool}}
      by.steps(k, m, dr, g, fx, s, r, e, w, o, xs, z, v, cs, x, most, hm, em, gv, q, e1, ek, Bh.control(v, 0, q, st), h, mem, c, calm, five, (%ek : So.Way(k, dr, g, fx, s, _, o, xs, z, v); road))

# How many turns the next dispatch has
# ------------------------------------

def fresh.of(+k: Nat, +o: B.Says, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +t: U32, +keep: Bool, st: S.Control.is(v, 0, 0), told: Mute(N.Prog.two(g), v), +five: S.Control.is(v, 5, 0), m: B.Memory(v), c: B.Count.zero(v),
  +h: Bh.Side(g, r, e, w, z, v, cs), way: So.Way(k, dr, g, fx, s, keep, o, xs, z, v)) -> Body(k, o, dr, g, fx, s, r, e, w, xs, A.Act.do(Bh.Turns(t), cs)):
  +i = {Bh.view.in(g, r, e, w, z, v, cs, h, 2, {==}) : W.In(v, 0, 2)}
  +fine = {({==}, i) : A.Act.fine(Bh.Turns(t), v)}
  ready.of(k, o, dr, g, fx, s, r, e, w, xs, z, A.Act.do(Bh.Turns(t), v), A.Act.do(Bh.Turns(t), cs), keep, Equal.trans(Maybe<&2, U32>, Me.Read(A.Act.do(Bh.Turns(t), v), 0, 0), Me.Read(v, 0, 0), Some{0}, Wh.kept(v, 2, t, 0, i, {==}), st),
    mute.acts([Bh.Turns(t)], g, r, e, w, z, v, cs, ({==}, Unit{}), h, told), Bh.word(Bh.Turns(t), v, 5, 0, fine, {==}, five), Bh.turns.memory(t, v, m), Bh.turns.count(t, v, fine, c), Bh.side(Bh.Turns(t), g, r, e, w, z, v, cs, {==}, h),
    way.act(k, dr, g, fx, s, r, e, w, o, xs, z, v, cs, keep, Bh.Turns(t), {==}, h, Bh.turns.low(keep, t, v, i), way))

def fresh(+k: Nat, +o: B.Says, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +xs: Md.Bytes(), +cs: Mm.Buffers, +t: U32, h: Body(k, o, dr, g, fx, s, r, e, w, xs, cs)) -> Body(k, o, dr, g, fx, s, r, e, w, xs, A.Act.do(Bh.Turns(t), cs)):
  (+v, (+z, (+keep, (((x, (y, st)), (((q, told), rest), (five, (m, c)))), way)))) = h
  fresh.of(k, o, dr, g, fx, s, r, e, w, xs, z, v, cs, t, keep, st, told, five, m, c, (x, (y, (q, rest))), way)

# The law
# -------

def keeps.of(h: B.Served.to, +k: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +w: Nat, +n: Nat, a: Answer(k, dr, g, fx, s, r, 0, w, Bh.Plain(h))) -> Keeps(Bh.Again(h, n), k, dr, g, fx, s, r, w):
  match h a:
    case B.Served.on{+o, +xs, +bs} Tuple{+j, Tuple{l, b}}:
      (j, (l, (%Se.with_control(bs, 2, U32.from_nat(n)) : Body(j, o, dr, g, fx, s, r, 0, w, xs, _); fresh(j, o, dr, g, fx, s, r, 0, w, xs, Mm.Buffers.settle(bs), U32.from_nat(n), b))))
    case B.Served.end{} _:
      Unit{}
    case B.Served.bad{} no:
      no

def keeps(+k: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +w: Nat, +o: B.Says, +xs: Md.Bytes(), +bs: Mm.Buffers, +x: Maybe<&2, Nat>, +most: U32, +n: Nat, d: Done(k, dr, g, fx, s, r, 0, w, B.Status(bs), o, xs, Mm.Buffers.settle(bs), x, most)) ->
  B.Host.fits(B.Status(bs), o, dr, g, s, B.Host.said(bs)) & Keeps(B.Host.does(B.Status(bs), bs, o, xs, x, most, n), k, dr, g, fx, s, r, w):
  (f, a) = d
  ((%Bh.said.plain(bs) : B.Host.fits(B.Status(bs), o, dr, g, s, _); f), (%Bh.does.again(B.Status(bs), bs, o, xs, x, most, n) : Keeps(_, k, dr, g, fx, s, r, w);
    keeps.of(Bh.Host.does(B.Status(bs), bs, o, xs, x, most), k, dr, g, fx, s, r, w, n, (%Bh.does.plain(B.Status(bs), bs, o, xs, x, most) : Answer(k, dr, g, fx, s, r, 0, w, _); a))))

def by.now(+k: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: B.Says, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +x: Maybe<&2, Nat>, +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), +em: {B.Driver.most(dr) == most : U32}, +gv: B.Driver.gives(dr, x), +h: Bh.Side(g, r, e, w, z, v, cs), mem: B.Memory(v), c: B.Count.zero(v),
  calm: Mute(N.Prog.two(g), v), +q: U32, +st: S.Control.is(v, 0, q), +five: S.Control.is(v, 5, 0), way: So.Way(k, dr, g, fx, s, Bh.Keep(Sv.Spirv.control(v, 0)), o, xs, z, v)) -> Done(k, dr, g, fx, s, r, e, w, B.Status(cs), o, xs, cs, x, most):
  %Bh.status.at(g, r, e, w, z, v, cs, h, q, st) : Done(k, dr, g, fx, s, r, e, w, _, o, xs, cs, x, most)
  by.status(U32.to_nat(q), k, dr, g, fx, s, r, e, w, o, xs, z, v, cs, x, most, hm, em, gv, q, {==}, st, h, mem, c, calm, five, (%Bh.control(v, 0, q, st) : So.Way(k, dr, g, fx, s, Bh.Keep(_), o, xs, z, v); way))

def settled(+k: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +w: Nat, +o: B.Says, +xs: Md.Bytes(), +bs: Mm.Buffers, +x: Maybe<&2, Nat>, +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), +em: {B.Driver.most(dr) == most : U32}, +gv: B.Driver.gives(dr, x), h: Asks(k, dr, o, g, fx, s, r, w, xs, bs)) ->
  Done(k, dr, g, fx, s, r, 0, w, B.Status(Mm.Buffers.settle(bs)), o, xs, Mm.Buffers.settle(bs), x, most):
  (+v, (+z, (((a, b), (((q, calm), t), (((+n, +st), five), (m, c)))), way))) = h
  by.now(k, dr, g, fx, s, r, 0, w, o, xs, z, v, Mm.Buffers.settle(bs), x, most, hm, em, gv, (a, (b, (q, t))), m, c, calm, n, st, five, way)

# LAW: an answer of the host keeps the state of the first module before the first call
def host() -> Host.law():
  +k => +d => +o => +g => +fx => +s => +r => +w => +xs => +bs => +x => +n => +hm => +gv => h => keeps(k, d, g, fx, s, r, w, o, xs, bs, x, B.Driver.most(d), n,
    (%Bh.status.plain(bs) : Done(k, d, g, fx, s, r, 0, w, _, o, xs, Mm.Buffers.settle(bs), x, B.Driver.most(d)); settled(k, d, g, fx, s, r, w, o, xs, bs, x, B.Driver.most(d), hm, {==}, gv, h)))
