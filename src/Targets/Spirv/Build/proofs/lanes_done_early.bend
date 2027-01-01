# The engine of So.Early: one step of a part before control has the slices
# ========================================================================
#
# Only turns of the first module come, and the word Wait.wide stays 0. It is no part of the way, so each later state says it beside the way (Later).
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

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def MS() -> Data:
  Maybe<&2, Mm.Buffers>

# The program never got the slices
def Wide(+v: Mm.Buffers) -> Data:
  S.Control.is(v, G.Wait.wide(), 0)

# What the engine carries beside the way: v0, where it began, has the word 0 and a slice of the first lane (Alone), and each later state has the same size and the same word (Ke.Kept)
def Alone(+z: X.Fixed, +v: Mm.Buffers) -> Data:
  Gc.And(Wide(v), So.Roomy(St.Two(z), v))

def alone(+z: X.Fixed, +v: Mm.Buffers, +w: Mm.Buffers, h: Alone(z, v), k: Ke.Kept(v, w)) -> Alone(z, w):
  (wi, (+n, (e, l))) = h
  (s, x) = k
  (Equal.trans(Mu(), Me.Read(w, 0, 52), Me.Read(v, 0, 52), Some{0}, x, wi), (n, (Equal.trans(Mu(), W.Size(w, 0), W.Size(v, 0), Some{n}, s, e), l)))

def Goes(+start: Bool, +z: X.Fixed, +s: Fl.Step, +k: Nat) -> B.Later():
  keep => o => xs => y => w => So.Early(k, start, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, keep, o, xs, y, w)

def Later(+start: Bool, +v0: Mm.Buffers, +z: X.Fixed, +s: Fl.Step, +k: Nat) -> B.Later():
  Pa.Beside(v0, Goes(start, z, s, k))

# A turn
# ------

def Turned(+start: Bool, +z: X.Fixed, +s: Fl.Step, +k: Nat, +o: B.Says, +xs: X.Bs(), +u: Mm.Buffers, +i: U32, +vs: B.Vars()) -> Type:
  Sigma<B.Vars(), ws => Sigma<S.Cpu, y => Sigma<Mm.Buffers, w => Sigma<U32, q =>
    Gc.And({Me.Code.run(Ma.Turn(), 0, 0, 0, vs, u) == Some{Me.St{ws, w}} : Maybe<&2, Me.St>}, Gc.And(B.Ran(ws, St.Two(z), y, i, q),
      Gc.And(S.Control.is(w, 0, q), Gc.And(So.Behind.same(St.Two(z), u, w), Gc.And(So.Early.count(w), So.Five(u, w)))))) & So.Early(k, start, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, Bool.not(U32.is_eq(q, 0)), o, xs, y, w)>>>>

def turn.of(+start: Bool, +p: St.Seg, +v0: Mm.Buffers, +z: X.Fixed, +s: Fl.Step, +k: Nat, +o: B.Says, +xs: X.Bs(), +u: Mm.Buffers, +i: U32, +vs: B.Vars(), +fi: X.Fixed.fine(z), +bg: Lo.Big(u), +kp: Ke.Kept(v0, u), go: En.Goes(Later(start, v0, z, s, k), z, s, k), h: Go.Turn(p, z, s, k, o, xs, u, i, vs)) -> Turned(start, z, s, k, o, xs, u, i, vs):
  (+ws, (+y, (+w, (+q, ((+run, +may), ((+ran, +pl), ((+five, +st), (+cz, +sd)))))))) = h
  (ws, (y, (w, (q, ((run, (ran, (st, (Bd.behind(St.Two(z), Xw.fits(z, fi), vs, u, ws, w, run, may, bg), (Inr{cz}, five))))), go(p)(Go.NZ(q))(o)(xs)(y)(w)(sd)(Ke.kept.back(v0, u, w, kp, (Ke.turn(Ma.Turn(), vs, u, ws, w, run), Ot.kept(Gr.U(St.Two(z)), vs, u, ws, w, run, may, 52, {==})))))))))

def big(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +n: Nat, +group: Bool, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, g: Lk.Go(p, z, s, n, group, keep, o, xs, zc, u)) -> Lo.Big(u):
  (+as, (+last, (+m, ((_, +ne), _)))) = g
  Se.bond.big(St.Two(z), keep, last, m, u, K.p2.snd(Gc.And(Ds.Ground(m), Ds.Stage(keep, last, m)), Ne.Bond(St.Two(z), Ds.Base(), keep, last, m, u), Go.near.inv(z, keep, last, as, m, u, ne)))

def turn(+start: Bool, +p: St.Seg, +v0: Mm.Buffers, +z: X.Fixed, +s: Fl.Step, +k: Nat, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +fi: X.Fixed.fine(z), +kp: Ke.Kept(v0, u), go: En.Goes(Later(start, v0, z, s, k), z, s, k)) -> Sp.Turns(o2 => So.Early.turn(Goes(start, z, s, k), St.Two(z), o2, xs, zc, u), p, z, s, k, keep, o, xs, zc, u):
  +g => +e => +i => +vs => +rn => turn.of(start, p, v0, z, s, k, o, xs, u, i, vs, fi, big(p, z, s, 1n+k, False{}, keep, o, xs, zc, u, g), kp, go, Go.turn(p, z, s, k, keep, o, xs, zc, u, i, vs, fi, rn, e, g))

# An answer with pages
# --------------------

def Paged(+start: Bool, +z: X.Fixed, +s: Fl.Step, +k: Nat, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +x: Maybe<&2, Nat>) -> Type:
  Sigma<U32, a => Sigma<U32, n => Sigma<Mm.Buffers, w =>
    Gc.And(Gc.And(S.Yes(U32.is_lt(a, 3)), B.Asked(u, a, n)), Gc.And({Sv.Spirv.grow(u, a, n, x, X.Fixed.most(z)) == Some{w} : MS()}, B.Count.zero(w))) & So.Early(k, start, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, True{}, o, xs, zc, B.Served(w))>>>

def not.zero(c: Bool, +a: U32, +e: {U32.is_eq(0, a) == c : Bool}, h: Yes(U32.is_lt(0, a))) -> {U32.is_eq(0, a) == False{} : Bool}:
  match c:
    case True{}:
      K.ff({U32.is_eq(0, a) == False{} : Bool}, (%Equal.sym(U32, 0, a, Q.eq.of(0, a, e)) : Yes(U32.is_lt(0, _)); h))
    case False{}:
      e

def page.of(+start: Bool, +p: St.Seg, +v0: Mm.Buffers, +z: X.Fixed, +s: Fl.Step, +k: Nat, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +x: Maybe<&2, Nat>, +kp: Ke.Kept(v0, u), go: En.Goes(Later(start, v0, z, s, k), z, s, k), h: Pg.Pages(p, z, s, k, o, xs, zc, u, x)) -> Paged(start, z, s, k, o, xs, zc, u, x):
  (+a, (+n, (+w, (((+a3, +a0), (_, +ak)), ((+e, +cz), +sd))))) = h
  (a, (n, (w, (((a3, ak), (e, cz)), go(p)(True{})(o)(xs)(zc)(B.Served(w))(sd)(Ke.kept.served(v0, w, Ke.kept.back(v0, u, w, kp, Ke.kept.grow(u, a, a3, not.zero(U32.is_eq(0, a), a, {==}, a0), n, x, X.Fixed.most(z), w, e))))))))

def page(+start: Bool, +p: St.Seg, +v0: Mm.Buffers, +z: X.Fixed, +s: Fl.Step, +k: Nat, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +v: Mm.Buffers, +u: Mm.Buffers, +fi: X.Fixed.fine(z), +nr: So.Near(keep, St.Two(z), v, u), +kp: Ke.Kept(v0, u), go: En.Goes(Later(start, v0, z, s, k), z, s, k)) -> Sp.Pages(o2 => So.Early.pages(Goes(start, z, s, k), X.Fixed.driver(z), o2, xs, zc, u), p, z, s, k, keep, o, xs, zc, u):
  +g => +e => +x => +gv => page.of(start, p, v0, z, s, k, o, xs, zc, u, x, kp, go, Pg.pages(p, z, s, k, keep, o, xs, zc, v, u, x, fi, gv, e, nr, g))

# The case of the next step
# -------------------------

def To(+start: Bool, +z: X.Fixed, +s: Fl.Step, +k: Nat, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +q: Nat, +o: B.Says) -> Type:
  So.Early.at(Goes(start, z, s, k), X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, xs, zc, u, q, o)

def At(+start: Bool, +z: X.Fixed, +s: Fl.Step, +k: Nat, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +q: Nat, +o: B.Says) -> Type:
  En.At(Goes(start, z, s, k), So.Early.came(X.Fixed.g(z), X.Fixed.x(z), s, zc, u), o2 => So.Early.turn(Goes(start, z, s, k), St.Two(z), o2, xs, zc, u), o2 => So.Early.pages(Goes(start, z, s, k), X.Fixed.driver(z), o2, xs, zc, u), z, s, xs, zc, u, q, o)

def by.zero(o: B.Says, +start: Bool, +z: X.Fixed, +s: Fl.Step, +k: Nat, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, h: At(start, z, s, k, xs, zc, u, 0n, o)) -> To(start, z, s, k, xs, zc, u, 0n, o):
  match o h:
    case B.Says.wants{} y:
      y
    case B.Says.has{} y:
      y
    case B.Says.gives{+t} y:
      y

def by.one(o: B.Says, +start: Bool, +z: X.Fixed, +s: Fl.Step, +k: Nat, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, h: At(start, z, s, k, xs, zc, u, 1n, o)) -> To(start, z, s, k, xs, zc, u, 1n, o):
  match o h:
    case B.Says.wants{} y:
      y
    case B.Says.has{} y:
      y
    case B.Says.gives{+t} y:
      y

def by.two(o: B.Says, +start: Bool, +z: X.Fixed, +s: Fl.Step, +k: Nat, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, h: At(start, z, s, k, xs, zc, u, 2n, o)) -> To(start, z, s, k, xs, zc, u, 2n, o):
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

def by.three(o: B.Says, +start: Bool, +z: X.Fixed, +s: Fl.Step, +k: Nat, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, h: At(start, z, s, k, xs, zc, u, 3n, o)) -> To(start, z, s, k, xs, zc, u, 3n, o):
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

def by.four(o: B.Says, +start: Bool, +z: X.Fixed, +s: Fl.Step, +k: Nat, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, h: At(start, z, s, k, xs, zc, u, 4n, o)) -> To(start, z, s, k, xs, zc, u, 4n, o):
  match o h:
    case B.Says.wants{} y:
      y
    case B.Says.has{} y:
      y
    case B.Says.gives{+t} y:
      y

def by.five(o: B.Says, +start: Bool, +z: X.Fixed, +s: Fl.Step, +k: Nat, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, h: At(start, z, s, k, xs, zc, u, 5n, o)) -> To(start, z, s, k, xs, zc, u, 5n, o):
  match o h:
    case B.Says.wants{} y:
      y
    case B.Says.has{} y:
      y
    case B.Says.gives{+t} y:
      y

def by.six(o: B.Says, +start: Bool, +z: X.Fixed, +s: Fl.Step, +k: Nat, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, h: At(start, z, s, k, xs, zc, u, 6n, o)) -> To(start, z, s, k, xs, zc, u, 6n, o):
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

def by(q: Nat, +o: B.Says, +start: Bool, +z: X.Fixed, +s: Fl.Step, +k: Nat, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, h: At(start, z, s, k, xs, zc, u, q, o)) -> To(start, z, s, k, xs, zc, u, q, o):
  match q h:
    case 0n x:
      by.zero(o, start, z, s, k, xs, zc, u, x)
    case 1n x:
      by.one(o, start, z, s, k, xs, zc, u, x)
    case 2n x:
      by.two(o, start, z, s, k, xs, zc, u, x)
    case 3n x:
      by.three(o, start, z, s, k, xs, zc, u, x)
    case 4n x:
      by.four(o, start, z, s, k, xs, zc, u, x)
    case 5n x:
      by.five(o, start, z, s, k, xs, zc, u, x)
    case 6n x:
      by.six(o, start, z, s, k, xs, zc, u, x)
    case 7n++r x:
      x

# One step
# --------

# LAW, open: the first lane at the next call, as So.Early says it
def Comes.law() -> Type:
  @+z: X.Fixed -> @+s: Fl.Step -> @+n: Nat -> @+keep: Bool -> @+xs: X.Bs() -> @+zc: S.Cpu -> @+u: Mm.Buffers -> X.Fixed.fine(z) -> So.Roomy(St.Two(z), u) -> Jn.Arrival(z, s, n, keep, xs, zc, u) -> So.Early.came(X.Fixed.g(z), X.Fixed.x(z), s, zc, u)

# the laws that the steps of a run need: a law is a function, and is used once
def Copies(k: Nat) -> Type:
  match k:
    case 0n:
      Unit
    case 1n+p:
      ((St.Laws() & St.Laws()) & Comes.law()) & (Copies(p) & (Copies(p) & Copies(p)))

def step(+start: Bool, +p: St.Seg, +v0: Mm.Buffers, +z: X.Fixed, +s: Fl.Step, +k: Nat, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +v: Mm.Buffers, +u: Mm.Buffers, +fi: X.Fixed.fine(z), +h: St.Stand(p, z, s, 1n+k, keep, o, xs, zc, v), +nr: So.Near(keep, St.Two(z), v, u), +al: Alone(z, v0), +kp: Ke.Kept(v0, v), l1: St.Laws(), l2: St.Laws(), co: Comes.law(),
  a: En.Goes(Later(start, v0, z, s, k), z, s, k), b: En.Goes(Later(start, v0, z, s, k), z, s, k), c: En.Goes(Later(start, v0, z, s, k), z, s, k)) -> To(start, z, s, k, xs, zc, u, B.Status(u), o):
  +ku = {Ke.kept.back(v0, v, u, kp, Ke.kept.near(keep, St.Two(z), v, u, nr)) : Ke.Kept(v0, u)}
  by(B.Status(u), o, start, z, s, k, xs, zc, u, Pa.by(B.Status(u), o, Goes(start, z, s, k), So.Early.came(X.Fixed.g(z), X.Fixed.x(z), s, zc, u), o2 => So.Early.turn(Goes(start, z, s, k), St.Two(z), o2, xs, zc, u), o2 => So.Early.pages(Goes(start, z, s, k), X.Fixed.driver(z), o2, xs, zc, u), v0, z, s, xs, zc, u, ku,
    Sp.step(p, Later(start, v0, z, s, k), So.Early.came(X.Fixed.g(z), X.Fixed.x(z), s, zc, u), o2 => So.Early.turn(Goes(start, z, s, k), St.Two(z), o2, xs, zc, u), o2 => So.Early.pages(Goes(start, z, s, k), X.Fixed.driver(z), o2, xs, zc, u),
      z, s, k, keep, o, xs, zc, v, u, fi, h, nr, l1, l2, a, co(z)(s)(1n+k)(keep)(xs)(zc)(u)(fi)(K.p2.snd(Wide(u), So.Roomy(St.Two(z), u), alone(z, v0, u, al, ku))), turn(start, p, v0, z, s, k, keep, o, xs, zc, u, fi, ku, b), page(start, p, v0, z, s, k, keep, o, xs, zc, v, u, fi, nr, ku, c))))

# no step is left: that is never so on a way
def rest.one(p: St.Seg, +x: Ss.Fix, +xs: X.Bs()) -> Gc.Le(1n, St.Rest(p, x, xs)):
  match p:
    case St.Seg.said{_}:
      K.le.of_zero(Nat.double(Nat.add(Dn.Asks.turns(x), Nat.double(Dn.Takes.turns(x, Dn.First(xs))))))
    case St.Seg.asks{_}:
      K.le.of_zero(Nat.double(Nat.double(Dn.Takes.turns(x, Dn.First(xs)))))
    case St.Seg.takes{_, +i}:
      K.le.of_zero(Nat.double(Dn.Takes.turns(x, Dp.Len(i))))
    case St.Seg.first{_, _}:
      {==}

def none(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +v: Mm.Buffers, h: St.Stand(p, z, s, 0n, keep, o, xs, zc, v)) -> Empty:
  (+as, (+last, (+m, ((_, (+r, (_, +f))), _)))) = h
  +c = St.Rest(p, X.Fixed.x(z), xs)
  +d = Nat.add(Nat.double(r), c)
  K.ff(Empty, K.le.trans(1n, c, 0n, rest.one(p, X.Fixed.x(z), xs), K.le.trans(c, d, 0n, K.le.right(Nat.double(r), c), K.le.trans(d, Nat.add(St.Pend(keep, last), d), 0n, K.le.right(St.Pend(keep, last), d), f))))

def placed(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +n: Nat, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +v: Mm.Buffers, h: St.Stand(p, z, s, n, keep, o, xs, zc, v)) -> S.Placed(zc):
  (+as, (+last, (+m, ((+c, _), _)))) = h
  Go.came.placed(p, z, s, o, xs, as, last, zc, m, c)

# LEMMA
def early(k: Nat, +start: Bool, +p: St.Seg, +z: X.Fixed, +s: Fl.Step, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +v0: Mm.Buffers, +v: Mm.Buffers, +fi: X.Fixed.fine(z), +h: St.Stand(p, z, s, k, keep, o, xs, zc, v), +al: Alone(z, v0), +kp: Ke.Kept(v0, v), cs: Copies(k)) ->
  So.Early(k, start, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, keep, o, xs, zc, v):
  match k h cs:
    case 0n +h0 _:
      none(p, z, s, keep, o, xs, zc, v, h0)
    case 1n++n +h0 Tuple{Tuple{Tuple{l1, l2}, co}, Tuple{c1, Tuple{c2, c3}}}:
      Inr{((K.p2.fst(Wide(v), So.Roomy(St.Two(z), v), alone(z, v0, v, al, kp)), placed(p, z, s, 1n+n, keep, o, xs, zc, v, h0)), +u => nr => step(start, p, v0, z, s, n, keep, o, xs, zc, v, u, fi, h0, So.early.near(keep, St.Two(z), v, u, nr), al, kp, l1, l2, co,
        +p2 => +keep2 => +o2 => +xs2 => +y => +w => +h2 => +w2 => early(n, start, p2, z, s, keep2, o2, xs2, y, v0, w, fi, h2, al, w2, c1),
        +p2 => +keep2 => +o2 => +xs2 => +y => +w => +h2 => +w2 => early(n, start, p2, z, s, keep2, o2, xs2, y, v0, w, fi, h2, al, w2, c2),
        +p2 => +keep2 => +o2 => +xs2 => +y => +w => +h2 => +w2 => early(n, start, p2, z, s, keep2, o2, xs2, y, v0, w, fi, h2, al, w2, c3)))}
