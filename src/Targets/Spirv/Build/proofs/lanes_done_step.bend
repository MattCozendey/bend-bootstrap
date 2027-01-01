# A step of a part, whatever the real lane does
# =============================================
#
# LEMMA step: the lane stands on the way of a part (v), and the buffers are u now. Then the next step is one of the cases of En.To: an end of the part, or a turn (t), or the host's answer with pages (g). What a turn and an answer have to give differs from engine to engine, so each
# brings its own t and g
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

def Turns(T: (B.Says -> Type), +p: St.Seg, +z: X.Fixed, +s: Fl.Step, +k: Nat, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers) -> Type:
  Lk.Go(p, z, s, 1n+k, False{}, keep, o, xs, zc, u) -> S.Control.is(u, 0, 0) -> T(o)

def Pages(G: (B.Says -> Type), +p: St.Seg, +z: X.Fixed, +s: Fl.Step, +k: Nat, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers) -> Type:
  Lk.Go(p, z, s, 1n+k, False{}, keep, o, xs, zc, u) -> S.Control.is(u, 0, 4) -> G(o)

def runs(-P: B.Later(), -C: Type, -T: (B.Says -> Type), -G: (B.Says -> Type), +z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, o: B.Says, x: T(o)) -> En.At(P, C, T, G, z, s, xs, zc, u, 0n, o):
  match o x:
    case B.Says.gives{+y} x0:
      x0
    case B.Says.wants{} x0:
      x0
    case B.Says.has{} x0:
      Inr{x0}

def asks(-P: B.Later(), -C: Type, -T: (B.Says -> Type), -G: (B.Says -> Type), +z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, o: B.Says, x: G(o)) -> En.At(P, C, T, G, z, s, xs, zc, u, 4n, o):
  match o x:
    case B.Says.gives{+y} x0:
      x0
    case B.Says.wants{} x0:
      x0
    case B.Says.has{} x0:
      x0

# the way runs or asks for pages, and the lane too
def Open(+u: Mm.Buffers) -> Data:
  Gc.Alt(S.Control.is(u, 0, 0), S.Control.is(u, 0, 4))

def open.of(+two: Nat, +keep: Bool, +last: Bool, +m: Mm.Buffers, +u: Mm.Buffers, +b: Ne.Bond(two, Ds.Base(), keep, last, m, u), h: N.Status.open(m)) -> Open(u):
  match h:
    case Inl{+e}:
      Inl{Ds.status.same(two, keep, last, Ds.Base(), m, u, 0, e, b)}
    case Inr{+e}:
      Inr{Ds.status.same(two, keep, last, Ds.Base(), m, u, 4, e, b)}

def open(+p: St.Seg, +z: X.Fixed, +s: Fl.Step, +n: Nat, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, g: Lk.Go(p, z, s, n, False{}, keep, o, xs, zc, u)) -> Open(u):
  (+as, (+last, (+m, ((+c, +ne), (_, (_, (_, (_, (_, (_, ((_, (+op, _)), _))))))))))) = g
  open.of(St.Two(z), keep, last, m, u, K.p2.snd(Gc.And(Ds.Ground(m), Ds.Stage(keep, last, m)), Ne.Bond(St.Two(z), Ds.Base(), keep, last, m, u), Go.near.inv(z, keep, last, as, m, u, ne)), op)

def on(+p: St.Seg, -P: B.Later(), -C: Type, -T: (B.Says -> Type), -G: (B.Says -> Type), +z: X.Fixed, +s: Fl.Step, +k: Nat, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, q: Open(u), h: Lk.Go(p, z, s, 1n+k, False{}, keep, o, xs, zc, u),
  t: Turns(T, p, z, s, k, keep, o, xs, zc, u), g: Pages(G, p, z, s, k, keep, o, xs, zc, u)) -> En.To(P, C, T, G, z, s, xs, zc, u, o):
  match q:
    case Inl{+e}:
      En.to.at(P, C, T, G, z, s, xs, zc, u, o, 0, e, runs(P, C, T, G, z, s, xs, zc, u, o, t(h)(e)))
    case Inr{+e}:
      En.to.at(P, C, T, G, z, s, xs, zc, u, o, 4, e, asks(P, C, T, G, z, s, xs, zc, u, o, g(h)(e)))

def by(+p: St.Seg, -P: B.Later(), -C: Type, -T: (B.Says -> Type), -G: (B.Says -> Type), +z: X.Fixed, +s: Fl.Step, +k: Nat, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +fi: X.Fixed.fine(z), +u5: Jn.High(keep, u),
  h: Lk.Looks(p, z, s, 1n+k, False{}, keep, o, xs, zc, u), go: En.Goes(P, z, s, k), c: Jn.Arrival(z, s, 1n+k, keep, xs, zc, u) -> C, t: Turns(T, p, z, s, k, keep, o, xs, zc, u), g: Pages(G, p, z, s, k, keep, o, xs, zc, u)) -> En.To(P, C, T, G, z, s, xs, zc, u, o):
  match h:
    case Inl{e}:
      Jn.end(p, P, C, T, G, z, s, k, keep, o, xs, zc, u, fi, u5, e, go, c)
    case Inr{+r}:
      on(p, P, C, T, G, z, s, k, keep, o, xs, zc, u, open(p, z, s, 1n+k, keep, o, xs, zc, u, r), r, t, g)

# LEMMA
def step(+p: St.Seg, -P: B.Later(), -C: Type, -T: (B.Says -> Type), -G: (B.Says -> Type), +z: X.Fixed, +s: Fl.Step, +k: Nat, +keep: Bool, +o: B.Says, +xs: X.Bs(), +zc: S.Cpu, +v: Mm.Buffers, +u: Mm.Buffers, +fi: X.Fixed.fine(z), h: St.Stand(p, z, s, 1n+k, keep, o, xs, zc, v),
  +nr: So.Near(keep, St.Two(z), v, u), l1: St.Laws(), l2: St.Laws(), go: En.Goes(P, z, s, k), c: Jn.Arrival(z, s, 1n+k, keep, xs, zc, u) -> C, t: Turns(T, p, z, s, k, keep, o, xs, zc, u), g: Pages(G, p, z, s, k, keep, o, xs, zc, u)) -> En.To(P, C, T, G, z, s, xs, zc, u, o):
  by(p, P, C, T, G, z, s, k, keep, o, xs, zc, u, fi, Jn.high.of(keep, St.Two(z), v, u, nr), Lk.look(p, z, s, 1n+k, False{}, keep, o, xs, zc, v, u, Xw.fits(z, fi), h, nr, l1, l2), go, c, t, g)
