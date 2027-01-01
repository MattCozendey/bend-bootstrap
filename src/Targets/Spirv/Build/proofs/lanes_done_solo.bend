# The engine of So.Way: one step of a part when control has the slices of all lanes
# ===============================================================================
#
# The next dispatch is of either module, so each step gives both: a turn of the first module (Go.turn, and the way goes on here), and the turn of the first lane in the module of many lanes (LAW Many.law, and from there a Road goes on).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/may_loose.bend as Ls
import ../../Machine/proofs/host/low.bend as Lo
import ../../tuning.bend as Tun
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as Ac
import ./lanes_block.bend as Bl
import ./lanes_track.bend as Tr
import ./lanes_says.bend as Sy
import ./lanes_ways.bend as Wy
import ./lanes_follow.bend as Fo
import ./lanes_solo.bend as So
import ./lanes_x2.bend as X
import ./lanes_done_parts.bend as Dp
import ./lanes_done_near.bend as Ne
import ./lanes_done_give.bend as Gi
import ./lanes_done_begin.bend as Bg
import ./lanes_done_state.bend as Ds
import ./lanes_done_turn.bend as Du
import ./lanes_done_answer.bend as An
import ./lanes_done_whole.bend as Wh
import ./lanes_done_way.bend as Wa
import ./lanes_done_stand.bend as St
import ./lanes_done_closed.bend as Cl
import ../../../../Shared/proofs/numop.bend as Q
import ../../Machine/proofs/host/mark.bend as Mk
import ./lanes_done_turned.bend as Td
import ./lanes_x2_word.bend as Xw
import ./lanes_done_look.bend as Lk
import ./lanes_done_go.bend as Go
import ../../Model/impl.bend as Sv
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Compiler/Flow/spec.bend as Fs
import ./lanes_solo_goes.bend as Ge
import ./lanes_done_put.bend as Pt
import ./lanes_done_served.bend as Se
import ./lanes_done_input.bend as In
import ./lanes_done_said.bend as Sa
import ./lanes_done_next.bend as Dx
import ./lanes_done_steps.bend as Dn
import ./lane_done_way.bend as Dw
import ../../Machine/proofs/host/model.bend as Md
import ../../Link/proofs/ins.bend as I
import ../../../../Compiler/Native/impl.bend as Nt
import ./lanes_x2_laws.bend as L
import ./lanes_done_grow.bend as Gw
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_done_end.bend as En
import ./lanes_done_join.bend as Jn
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group.bend as Sl
import ./lanes_boots_host.bend as Bh
import ./lanes_done_step.bend as Sp
import ./lanes_done_keeps.bend as Ke
import ./lanes_done_pass.bend as Pa
import ./lanes_done_page.bend as Pg
import ./lanes_done_behind.bend as Bd
import ./lanes_solo_turn.bend as Ot

import ./lanes_done_early.bend as Ea
import ../../Model/proofs/pages.bend as Hp2
import ../../Model/proofs/up.bend as Up
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/first_view.bend as Fw
import ./lanes_echo_touched.bend as Ect

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def MS() -> Data:
  Maybe<&2, Mm.Buffers>

# control is one slice: what the first lane sees of it
def Slice(+z: X.Fixed, +v: Mm.Buffers) -> Data:
  {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(St.Two(z)))} : Mu()}

def slice(+z: X.Fixed, +v: Mm.Buffers, +w: Mm.Buffers, h: Slice(z, v), k: Ke.Kept(v, w)) -> Slice(z, w):
  (s, _) = k
  Equal.trans(Mu(), W.Size(w, 0), W.Size(v, 0), Some{Gr.U(Sl.Slice.size(St.Two(z)))}, s, h)

def Goes(+z: X.Fixed, +s: Fl.Step, +k: Nat) -> B.Later():
  keep => o => xs => y => w => So.Way(k, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, keep, o, xs, y, w)

# after a turn of the lanes
def Roads(+z: X.Fixed, +s: Fl.Step, +k: Nat) -> B.Later():
  keep => o => xs => y => w => B.Road(k, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, keep, o, xs, y, w)

def Later(+v0: Mm.Buffers, +z: X.Fixed, +s: Fl.Step, +k: Nat) -> B.Later():
  Pa.Beside(v0, Goes(z, s, k))

# a whole slice is what the lane 0 sees of it
def same.words(n: Nat, +v: Mm.Buffers) -> Sc.Words.same(n, v, v, Gr.U(0n)):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      ((%Equal.sym(U32, U32.add(Gr.U(0n), Gr.U(p)), Gr.U(p), Fw.zero.add(Gr.U(p))) : {Me.Read(v, 0, Gr.U(p)) == Me.Read(v, 0, _) : Mu()}; {==}), same.words(p, v))

def view.self(+two: Nat, +v: Mm.Buffers, +s: {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}) -> S.View.of(v, 0n, two, v):
  (same.words(Sl.Slice.size(two), v), (s, ({==}, ({==}, {==}))))

# LAW, open (agent ends): the turn of the first lane in the module of many lanes, and all that comes behind it. The way says what comes next in that module (Go with True), and the real lane runs
def Many.law() -> Type:
  @+p: St.Seg -> @+z: X.Fixed -> @+s: Fl.Step -> @+k: Nat -> @+keep: Bool -> @+o: B.Says -> @+xs: X.Bs() -> @+zc: S.Cpu -> @+u: Mm.Buffers -> X.Fixed.fine(z) -> Slice(z, u) -> Lk.Go(p, z, s, 1n+k, True{}, keep, o, xs, zc, u) -> S.Control.is(u, 0, 0) -> B.Road.turn(Roads(z, s, k), St.Two(z), o, xs, zc, u)

# A turn
# ------

def T(+z: X.Fixed, +s: Fl.Step, +k: Nat, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers) -> B.Says -> Type:
  o => So.Way.turn(Goes(z, s, k), St.Two(z), o, xs, zc, u) & B.Road.turn(Roads(z, s, k), St.Two(z), o, xs, zc, u)

def G(+z: X.Fixed, +s: Fl.Step, +k: Nat, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers) -> B.Says -> Type:
  o => B.Road.pages(Goes(z, s, k), X.Fixed.driver(z), o, xs, zc, u)

def C(+z: X.Fixed, +s: Fl.Step, +zc: S.Cpu, +u: Mm.Buffers) -> Type:
  B.Came(True{}, X.Fixed.g(z), X.Fixed.x(z), s, zc, u)

def Turned(+z: X.Fixed, +s: Fl.Step, +k: Nat, +o: B.Says, +xs: X.Bs(), +u: Mm.Buffers, +i: U32, +vs: B.Vars()) -> Type:
  Sigma<B.Vars(), ws => Sigma<S.Cpu, y => Sigma<Mm.Buffers, w => Sigma<U32, q =>
    Gc.And({Me.Code.run(Ma.Turn(), 0, 0, 0, vs, u) == Some{Me.St{ws, w}} : Maybe<&2, Me.St>}, Gc.And(B.Ran(ws, St.Two(z), y, i, q),
      Gc.And(S.Control.is(w, 0, q), Gc.And(S.Words.both(128n, u, 0, Sl.Slice.links(St.Two(z)), w, 0, Sl.Slice.links(St.Two(z))), Gc.And(B.Count.zero(w), So.Five(u, w)))))) & Goes(z, s, k)(Bool.not(U32.is_eq(q, 0)))(o)(xs)(y)(w)>>>>

def turn.of(+p: St.Seg, +v0: Mm.Buffers, +z: X.Fixed, +s: Fl.Step, +k: Nat, +o: B.Says, +xs: X.Bs(), +u: Mm.Buffers, +i: U32, +vs: B.Vars(), +fi: X.Fixed.fine(z), +kp: Ke.Kept(v0, u), go: En.Goes(Later(v0, z, s, k), z, s, k), h: Go.Turn(p, z, s, k, o, xs, u, i, vs)) -> Turned(z, s, k, o, xs, u, i, vs):
  (+ws, (+y, (+w, (+q, ((+run, +may), ((+ran, +pl), ((+five, +st), (+cz, +sd)))))))) = h
  (ws, (y, (w, (q, ((run, (ran, (st, (Ot.words(128n, St.Two(z), Xw.fits(z, fi), vs, u, ws, w, run, may, {==}), (cz, five))))),
    go(p)(Go.NZ(q))(o)(xs)(y)(w)(sd)(Ke.kept.back(v0, u, w, kp, (Ke.turn(Ma.Turn(), vs, u, ws, w, run), Ot.kept(Gr.U(St.Two(z)), vs, u, ws, w, run, may, 52, {==})))))))))

def turn(+p: St.Seg, +v0: Mm.Buffers, +z: X.Fixed, +s: Fl.Step, +k: Nat, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +fi: X.Fixed.fine(z), +kp: Ke.Kept(v0, u), +sl: Slice(z, u), many: Many.law(), go: En.Goes(Later(v0, z, s, k), z, s, k), +gr: Lk.Go(p, z, s, 1n+k, True{}, keep, o, xs, zc, u)) -> Sp.Turns(T(z, s, k, xs, zc, u), p, z, s, k, keep, o, xs, zc, u):
  +g => +e => (+i => +vs => +rn => turn.of(p, v0, z, s, k, o, xs, u, i, vs, fi, kp, go, Go.turn(p, z, s, k, keep, o, xs, zc, u, i, vs, fi, rn, e, g)), many(p)(z)(s)(k)(keep)(o)(xs)(zc)(u)(fi)(sl)(gr)(e))

# An answer with pages
# --------------------

def Paged(+z: X.Fixed, +s: Fl.Step, +k: Nat, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +x: Maybe<&2, Nat>) -> Type:
  Sigma<U32, a => Sigma<U32, n => Sigma<Mm.Buffers, w =>
    Gc.And(Gc.And(Gc.And(S.Yes(U32.is_lt(0, a)), B.Whole(u, a)), B.Asked(u, a, n)), Gc.And({Sv.Spirv.grow(u, a, n, x, X.Fixed.most(z)) == Some{w} : MS()}, B.Count.zero(w))) & Goes(z, s, k)(True{})(o)(xs)(zc)(B.Served(w))>>>

def whole(+u: Mm.Buffers, +a: U32, h: Hp.Ex(U32, p => N.Pages.are(u, a, p))) -> B.Whole(u, a):
  (+p, (l, e)) = h
  (U32.mul(p, 16384), (e, Hp2.paged(p, l)))

def page.of(+p: St.Seg, +v0: Mm.Buffers, +z: X.Fixed, +s: Fl.Step, +k: Nat, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +x: Maybe<&2, Nat>, +kp: Ke.Kept(v0, u), go: En.Goes(Later(v0, z, s, k), z, s, k), h: Pg.Pages(p, z, s, k, o, xs, zc, u, x)) -> Paged(z, s, k, o, xs, zc, u, x):
  (+a, (+n, (+w, (((+a3, +a0), (wh, +ak)), ((+e, +cz), +sd))))) = h
  (a, (n, (w, ((((a0, whole(u, a, wh)), ak), (e, cz)), go(p)(True{})(o)(xs)(zc)(B.Served(w))(sd)(Ke.kept.served(v0, w, Ke.kept.back(v0, u, w, kp, Ke.kept.grow(u, a, a3, Ea.not.zero(U32.is_eq(0, a), a, {==}, a0), n, x, X.Fixed.most(z), w, e))))))))

def page(+p: St.Seg, +v0: Mm.Buffers, +z: X.Fixed, +s: Fl.Step, +k: Nat, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +v: Mm.Buffers, +u: Mm.Buffers, +fi: X.Fixed.fine(z), +nr: So.Near(keep, St.Two(z), v, u), +kp: Ke.Kept(v0, u), go: En.Goes(Later(v0, z, s, k), z, s, k)) -> Sp.Pages(G(z, s, k, xs, zc, u), p, z, s, k, keep, o, xs, zc, u):
  +g => +e => +x => +gv => page.of(p, v0, z, s, k, o, xs, zc, u, x, kp, go, Pg.pages(p, z, s, k, keep, o, xs, zc, v, u, x, fi, gv, e, nr, g))

# The case of the next step
# -------------------------

def To(+z: X.Fixed, +s: Fl.Step, +k: Nat, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +q: Nat, +o: B.Says) -> Type:
  So.Way.at(Goes(z, s, k), Roads(z, s, k), X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, xs, zc, u, q, o)

def At(+z: X.Fixed, +s: Fl.Step, +k: Nat, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +q: Nat, +o: B.Says) -> Type:
  En.At(Goes(z, s, k), C(z, s, zc, u), T(z, s, k, xs, zc, u), G(z, s, k, xs, zc, u), z, s, xs, zc, u, q, o)

def by.zero(o: B.Says, +z: X.Fixed, +s: Fl.Step, +k: Nat, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, h: At(z, s, k, xs, zc, u, 0n, o)) -> To(z, s, k, xs, zc, u, 0n, o):
  match o h:
    case B.Says.wants{} y:
      y
    case B.Says.has{} y:
      y
    case B.Says.gives{+t} y:
      y

def by.one(o: B.Says, +z: X.Fixed, +s: Fl.Step, +k: Nat, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, h: At(z, s, k, xs, zc, u, 1n, o)) -> To(z, s, k, xs, zc, u, 1n, o):
  match o h:
    case B.Says.wants{} y:
      y
    case B.Says.has{} y:
      y
    case B.Says.gives{+t} y:
      y

def by.two(o: B.Says, +z: X.Fixed, +s: Fl.Step, +k: Nat, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, h: At(z, s, k, xs, zc, u, 2n, o)) -> To(z, s, k, xs, zc, u, 2n, o):
  match o h:
    case B.Says.wants{} y:
      y
    case B.Says.has{} y:
      y
    case B.Says.gives{Fs.Turn.halt{+out}} y:
      y
    case B.Says.gives{Fs.Turn.ask{+req, +f}} y:
      y
    case B.Says.gives{Fs.Turn.none{}} y:
      y
    case B.Says.gives{Fs.Turn.wrong{}} y:
      y
    case B.Says.gives{Fs.Turn.more{}} y:
      y

def by.three(o: B.Says, +z: X.Fixed, +s: Fl.Step, +k: Nat, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, h: At(z, s, k, xs, zc, u, 3n, o)) -> To(z, s, k, xs, zc, u, 3n, o):
  match o h:
    case B.Says.wants{} y:
      y
    case B.Says.has{} y:
      y
    case B.Says.gives{Fs.Turn.halt{+out}} y:
      y
    case B.Says.gives{Fs.Turn.ask{+req, +f}} y:
      y
    case B.Says.gives{Fs.Turn.none{}} y:
      y
    case B.Says.gives{Fs.Turn.wrong{}} y:
      y
    case B.Says.gives{Fs.Turn.more{}} y:
      y

def by.four(o: B.Says, +z: X.Fixed, +s: Fl.Step, +k: Nat, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, h: At(z, s, k, xs, zc, u, 4n, o)) -> To(z, s, k, xs, zc, u, 4n, o):
  match o h:
    case B.Says.wants{} y:
      y
    case B.Says.has{} y:
      y
    case B.Says.gives{+t} y:
      y

def by.five(o: B.Says, +z: X.Fixed, +s: Fl.Step, +k: Nat, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, h: At(z, s, k, xs, zc, u, 5n, o)) -> To(z, s, k, xs, zc, u, 5n, o):
  match o h:
    case B.Says.wants{} y:
      y
    case B.Says.has{} y:
      y
    case B.Says.gives{+t} y:
      y

def by.six(o: B.Says, +z: X.Fixed, +s: Fl.Step, +k: Nat, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, h: At(z, s, k, xs, zc, u, 6n, o)) -> To(z, s, k, xs, zc, u, 6n, o):
  match o h:
    case B.Says.wants{} y:
      y
    case B.Says.has{} y:
      y
    case B.Says.gives{Fs.Turn.halt{+out}} y:
      y
    case B.Says.gives{Fs.Turn.ask{+req, +f}} y:
      y
    case B.Says.gives{Fs.Turn.none{}} y:
      y
    case B.Says.gives{Fs.Turn.wrong{}} y:
      y
    case B.Says.gives{Fs.Turn.more{}} y:
      y

def by(q: Nat, +o: B.Says, +z: X.Fixed, +s: Fl.Step, +k: Nat, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, h: At(z, s, k, xs, zc, u, q, o)) -> To(z, s, k, xs, zc, u, q, o):
  match q h:
    case 0n x:
      by.zero(o, z, s, k, xs, zc, u, x)
    case 1n x:
      by.one(o, z, s, k, xs, zc, u, x)
    case 2n x:
      by.two(o, z, s, k, xs, zc, u, x)
    case 3n x:
      by.three(o, z, s, k, xs, zc, u, x)
    case 4n x:
      by.four(o, z, s, k, xs, zc, u, x)
    case 5n x:
      by.five(o, z, s, k, xs, zc, u, x)
    case 6n x:
      by.six(o, z, s, k, xs, zc, u, x)
    case 7n++r x:
      x

# One step
# --------

# the laws that the steps of a run need: a law is a function, and is used once
def Copies(k: Nat) -> Type:
  match k:
    case 0n:
      Unit
    case 1n+p:
      (((St.Laws() & St.Laws()) & (St.Laws() & St.Laws())) & (Ea.Comes.law() & Many.law())) & (Copies(p) & (Copies(p) & Copies(p)))

# a slice has room for a slice, and it is what the lane sees of it
def roomy(+z: X.Fixed, +u: Mm.Buffers, +fi: X.Fixed.fine(z), +sl: Slice(z, u)) -> So.Roomy(St.Two(z), u):
  (Gr.U(Sl.Slice.size(St.Two(z))), (sl, (%Equal.sym(Nat, U32.to_nat(Gr.U(Sl.Slice.size(St.Two(z)))), Sl.Slice.size(St.Two(z)), Ect.number(Sl.Slice.size(St.Two(z)), Ac.size.fits(St.Two(z), Xw.fits(z, fi)))) : Gc.Le(Sl.Slice.size(St.Two(z)), _); K.le.refl(Sl.Slice.size(St.Two(z))))))

def came(+z: X.Fixed, +s: Fl.Step, +zc: S.Cpu, +u: Mm.Buffers, +sl: Slice(z, u), h: So.Early.came(X.Fixed.g(z), X.Fixed.x(z), s, zc, u)) -> C(z, s, zc, u):
  (_, f) = h
  f(u)(view.self(St.Two(z), u, sl))

# the way says what comes in each module. gr: in that of many lanes. Both end the part at the same place
def both(+p: St.Seg, +v0: Mm.Buffers, +z: X.Fixed, +s: Fl.Step, +k: Nat, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +v: Mm.Buffers, +u: Mm.Buffers, +fi: X.Fixed.fine(z), +h: St.Stand(p, z, s, 1n+k, keep, o, xs, zc, v), +nr: So.Near(keep, St.Two(z), v, u), +kp: Ke.Kept(v0, u), +sl: Slice(z, u), g: Lk.Looks(p, z, s, 1n+k, True{}, keep, o, xs, zc, u), l1: St.Laws(), l2: St.Laws(), co: Ea.Comes.law(), many: Many.law(),
  a: En.Goes(Later(v0, z, s, k), z, s, k), b: En.Goes(Later(v0, z, s, k), z, s, k), c: En.Goes(Later(v0, z, s, k), z, s, k)) -> En.To(Later(v0, z, s, k), C(z, s, zc, u), T(z, s, k, xs, zc, u), G(z, s, k, xs, zc, u), z, s, xs, zc, u, o):
  match g:
    case Inl{e}:
      Jn.end(p, Later(v0, z, s, k), C(z, s, zc, u), T(z, s, k, xs, zc, u), G(z, s, k, xs, zc, u), z, s, k, keep, o, xs, zc, u, fi, Jn.high.of(keep, St.Two(z), v, u, nr), e, a, ar => came(z, s, zc, u, sl, co(z)(s)(1n+k)(keep)(xs)(zc)(u)(fi)(roomy(z, u, fi, sl))(ar)))
    case Inr{+gr}:
      Sp.step(p, Later(v0, z, s, k), C(z, s, zc, u), T(z, s, k, xs, zc, u), G(z, s, k, xs, zc, u), z, s, k, keep, o, xs, zc, v, u, fi, h, nr, l1, l2, a, ar => came(z, s, zc, u, sl, co(z)(s)(1n+k)(keep)(xs)(zc)(u)(fi)(roomy(z, u, fi, sl))(ar)),
        turn(p, v0, z, s, k, keep, o, xs, zc, u, fi, kp, sl, many, b, gr), page(p, v0, z, s, k, keep, o, xs, zc, v, u, fi, nr, kp, c))

def step(+p: St.Seg, +v0: Mm.Buffers, +z: X.Fixed, +s: Fl.Step, +k: Nat, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +v: Mm.Buffers, +u: Mm.Buffers, +fi: X.Fixed.fine(z), +h: St.Stand(p, z, s, 1n+k, keep, o, xs, zc, v), +nr: So.Near(keep, St.Two(z), v, u), +s0: Slice(z, v0), +kp: Ke.Kept(v0, v), l1: St.Laws(), l2: St.Laws(), l3: St.Laws(), l4: St.Laws(), co: Ea.Comes.law(), many: Many.law(),
  a: En.Goes(Later(v0, z, s, k), z, s, k), b: En.Goes(Later(v0, z, s, k), z, s, k), c: En.Goes(Later(v0, z, s, k), z, s, k)) -> To(z, s, k, xs, zc, u, B.Status(u), o):
  +ku = {Ke.kept.back(v0, v, u, kp, Ke.kept.near(keep, St.Two(z), v, u, nr)) : Ke.Kept(v0, u)}
  by(B.Status(u), o, z, s, k, xs, zc, u, Pa.by(B.Status(u), o, Goes(z, s, k), C(z, s, zc, u), T(z, s, k, xs, zc, u), G(z, s, k, xs, zc, u), v0, z, s, xs, zc, u, ku,
    both(p, v0, z, s, k, keep, o, xs, zc, v, u, fi, h, nr, ku, slice(z, v0, u, s0, ku), Lk.look(p, z, s, 1n+k, True{}, keep, o, xs, zc, v, u, Xw.fits(z, fi), h, nr, l1, l2), l3, l4, co, many, a, b, c)))

# LEMMA
def way(k: Nat, +p: St.Seg, +z: X.Fixed, +s: Fl.Step, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +v0: Mm.Buffers, +v: Mm.Buffers, +fi: X.Fixed.fine(z), +h: St.Stand(p, z, s, k, keep, o, xs, zc, v), +s0: Slice(z, v0), +kp: Ke.Kept(v0, v), cs: Copies(k)) -> So.Way(k, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, keep, o, xs, zc, v):
  match k h cs:
    case 0n +h0 _:
      Ea.none(p, z, s, keep, o, xs, zc, v, h0)
    case 1n++n +h0 Tuple{Tuple{Tuple{Tuple{l1, l2}, Tuple{l3, l4}}, Tuple{co, many}}, Tuple{c1, Tuple{c2, c3}}}:
      (Ea.placed(p, z, s, 1n+n, keep, o, xs, zc, v, h0), +u => +nr => step(p, v0, z, s, n, keep, o, xs, zc, v, u, fi, h0, nr, s0, kp, l1, l2, l3, l4, co, many,
        +p2 => +keep2 => +o2 => +xs2 => +y => +w => +h2 => +w2 => way(n, p2, z, s, keep2, o2, xs2, y, v0, w, fi, h2, s0, w2, c1),
        +p2 => +keep2 => +o2 => +xs2 => +y => +w => +h2 => +w2 => way(n, p2, z, s, keep2, o2, xs2, y, v0, w, fi, h2, s0, w2, c2),
        +p2 => +keep2 => +o2 => +xs2 => +y => +w => +h2 => +w2 => way(n, p2, z, s, keep2, o2, xs2, y, v0, w, fi, h2, s0, w2, c3)))
