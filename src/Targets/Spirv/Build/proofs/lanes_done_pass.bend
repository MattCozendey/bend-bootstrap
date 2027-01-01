# What goes beside a way of the first module
# =========================================
#
# For the engines of So.Early and So.Way. A way does not say that control keeps its size and its word 52, so each later state says it beside the way (Beside). LEMMA by: the case of one step with that is the case without it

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
import ./lanes_done_page.bend as Pg
import ./lanes_done_behind.bend as Bd
import ./lanes_solo_turn.bend as Ot


def MS() -> Data:
  Maybe<&2, Mm.Buffers>

# v0: where the way began
def Beside(+v0: Mm.Buffers, P: B.Later()) -> B.Later():
  keep => o => xs => y => w => Ke.Kept(v0, w) -> P(keep)(o)(xs)(y)(w)

def InputP(-P: B.Later(), +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +x: Dp.Bytes(), +rest: X.Bs()) -> Type:
  Sigma<U32, a => Sigma<U32, n => Sigma<Mm.Buffers, w => Gc.And(B.Asked(u, a, n), Gc.And({Sv.Spirv.put(u, a, n, x) == Some{w} : MS()}, B.Count.zero(w))) & P(True{}, B.Wants(x, n), B.Inputs(x, n, rest), zc, B.Served(w))>>>

def put.of(-P: B.Later(), +v0: Mm.Buffers, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +x: Dp.Bytes(), +rest: X.Bs(), +kp: Ke.Kept(v0, u), h: InputP(Beside(v0, P), xs, zc, u, x, rest)) -> InputP(P, xs, zc, u, x, rest):
  (+a, (+n, (+w, ((+ak, (+e, +cz)), f)))) = h
  (a, (n, (w, ((ak, (e, cz)), f(Ke.kept.served(v0, w, Ke.kept.back(v0, u, w, kp, Ke.kept.put(u, a, n, x, w, e))))))))

def input(xs: X.Bs(), -P: B.Later(), +v0: Mm.Buffers, +zc: S.Cpu, +u: Mm.Buffers, +kp: Ke.Kept(v0, u), h: B.Road.input(Beside(v0, P), xs, zc, u)) -> B.Road.input(P, xs, zc, u):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} f:
      e => put.of(P, v0, Con{x, rest}, zc, u, x, rest, kp, f(e))

def by.zero(o: B.Says, -P: B.Later(), -C: Type, -T: (B.Says -> Type), -G: (B.Says -> Type), +v0: Mm.Buffers, +z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +kp: Ke.Kept(v0, u), h: En.At(Beside(v0, P), C, T, G, z, s, xs, zc, u, 0n, o)) -> En.At(P, C, T, G, z, s, xs, zc, u, 0n, o):
  match o h:
    case B.Says.wants{} y:
      y
    case B.Says.has{} y:
      y
    case B.Says.gives{+t} y:
      y

def by.one(o: B.Says, -P: B.Later(), -C: Type, -T: (B.Says -> Type), -G: (B.Says -> Type), +v0: Mm.Buffers, +z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +kp: Ke.Kept(v0, u), h: En.At(Beside(v0, P), C, T, G, z, s, xs, zc, u, 1n, o)) -> En.At(P, C, T, G, z, s, xs, zc, u, 1n, o):
  match o h:
    case B.Says.wants{} f:
      input(xs, P, v0, zc, u, kp, f)
    case B.Says.has{} y:
      y
    case B.Says.gives{+t} y:
      y

def by.two(o: B.Says, -P: B.Later(), -C: Type, -T: (B.Says -> Type), -G: (B.Says -> Type), +v0: Mm.Buffers, +z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +kp: Ke.Kept(v0, u), h: En.At(Beside(v0, P), C, T, G, z, s, xs, zc, u, 2n, o)) -> En.At(P, C, T, G, z, s, xs, zc, u, 2n, o):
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

def by.three(o: B.Says, -P: B.Later(), -C: Type, -T: (B.Says -> Type), -G: (B.Says -> Type), +v0: Mm.Buffers, +z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +kp: Ke.Kept(v0, u), h: En.At(Beside(v0, P), C, T, G, z, s, xs, zc, u, 3n, o)) -> En.At(P, C, T, G, z, s, xs, zc, u, 3n, o):
  match o h:
    case B.Says.wants{} y:
      y
    case B.Says.has{} y:
      y
    case B.Says.gives{Fs.Turn.halt{+out}} y:
      y
    case B.Says.gives{Fs.Turn.ask{+req, +f}} Tuple{y, f2}:
      (y, f2(Ke.kept.served(v0, u, kp)))
    case B.Says.gives{Fs.Turn.none{}} y:
      y
    case B.Says.gives{Fs.Turn.wrong{}} y:
      y
    case B.Says.gives{Fs.Turn.more{}} y:
      y

def by.four(o: B.Says, -P: B.Later(), -C: Type, -T: (B.Says -> Type), -G: (B.Says -> Type), +v0: Mm.Buffers, +z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +kp: Ke.Kept(v0, u), h: En.At(Beside(v0, P), C, T, G, z, s, xs, zc, u, 4n, o)) -> En.At(P, C, T, G, z, s, xs, zc, u, 4n, o):
  match o h:
    case B.Says.wants{} y:
      y
    case B.Says.has{} y:
      y
    case B.Says.gives{+t} y:
      y

def by.five(o: B.Says, -P: B.Later(), -C: Type, -T: (B.Says -> Type), -G: (B.Says -> Type), +v0: Mm.Buffers, +z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +kp: Ke.Kept(v0, u), h: En.At(Beside(v0, P), C, T, G, z, s, xs, zc, u, 5n, o)) -> En.At(P, C, T, G, z, s, xs, zc, u, 5n, o):
  match o h:
    case B.Says.wants{} y:
      y
    case B.Says.has{} y:
      y
    case B.Says.gives{+t} y:
      y

def by.six(o: B.Says, -P: B.Later(), -C: Type, -T: (B.Says -> Type), -G: (B.Says -> Type), +v0: Mm.Buffers, +z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +kp: Ke.Kept(v0, u), h: En.At(Beside(v0, P), C, T, G, z, s, xs, zc, u, 6n, o)) -> En.At(P, C, T, G, z, s, xs, zc, u, 6n, o):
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

# LEMMA
def by(q: Nat, +o: B.Says, -P: B.Later(), -C: Type, -T: (B.Says -> Type), -G: (B.Says -> Type), +v0: Mm.Buffers, +z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +kp: Ke.Kept(v0, u), h: En.At(Beside(v0, P), C, T, G, z, s, xs, zc, u, q, o)) -> En.At(P, C, T, G, z, s, xs, zc, u, q, o):
  match q h:
    case 0n x:
      by.zero(o, P, C, T, G, v0, z, s, xs, zc, u, kp, x)
    case 1n x:
      by.one(o, P, C, T, G, v0, z, s, xs, zc, u, kp, x)
    case 2n x:
      by.two(o, P, C, T, G, v0, z, s, xs, zc, u, kp, x)
    case 3n x:
      by.three(o, P, C, T, G, v0, z, s, xs, zc, u, kp, x)
    case 4n x:
      by.four(o, P, C, T, G, v0, z, s, xs, zc, u, kp, x)
    case 5n x:
      by.five(o, P, C, T, G, v0, z, s, xs, zc, u, kp, x)
    case 6n x:
      by.six(o, P, C, T, G, v0, z, s, xs, zc, u, kp, x)
    case 7n++r x:
      x
