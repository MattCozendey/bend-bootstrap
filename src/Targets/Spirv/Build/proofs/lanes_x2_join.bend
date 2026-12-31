# X2: a whole run of the module with lanes, from the laws of the tracks
# ====================================================================
#
# Laws: all that the other tracks give, once. dispatch, host: the two laws of lanes_x2.bend from it, in all three places. safe, ends: any number of steps ends well or is not done, and with a number of dispatches that
# is known one number of steps is enough (lanes_loop.bend). A proof can be used once, so a run of f dispatches takes the laws 1 + f times. The laws are closed when they are proven, so there are as many as one wants.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Drive/proofs/run_steps.bend as Rs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../shared/outcome.bend as Oc
import ../../../shared/target.bend as T
import ../../../shared/roles/proofs/turns_flow.bend as F
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/dispatch.bend as Ds
import ../../Model/shared/proofs/order.bend as Od
import ../../Machine/proofs/host/one.bend as On
import ../../Machine/proofs/host/settle.bend as Se
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_boots.bend as Br
import ./lanes_loop.bend as Lo
import ./lanes_x2.bend as X
import ./lanes_x2_laws.bend as L

import ./lanes_x2_step.bend as St
import ./lanes_x2_works.bend as Wk
import ./lanes_x2_boots.bend as Bo
import ./lanes_x2_session.bend as Sn
import ./lanes_x2_host.bend as Ho
import ./lanes_x2_serve.bend as Se2

# The first module
# ----------------

# LAW, lanesorder with lanesslice: a dispatch of the first module
def First.law() -> Type:
  @+z: X.Fixed -> @+o: Br.Says -> @+i: Nat -> @+c: Maybe<&2, Nat> -> @+t: Nat -> @+n: Nat -> @+us: X.Bs() -> @+asked: X.Bs() -> @+k: F.Fn() -> @+j: T.Bytes() -> @+s: Fl.Step -> @+xs: X.Bs() -> @+qs: X.Bs() -> @+odd: Bool -> @+e: U32 -> @+w0: Nat -> @+left: Maybe<&2, Nat> -> @+order: List<&2, Nat> -> @+ts: X.Rounds() -> @+gs: X.Grows() -> @+bs: Mm.Buffers -> X.Held(True{}, z, X.Pos{X.Place.first{o, i, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, On.Fresh(bs, Sv.Spirv.turn(ts))) -> X.Dispatched(z, X.Pos{X.Place.first{o, i, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, order, ts, gs, X.Goes(z, X.Pos{X.Place.first{o, i, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, order, ts, gs, bs))

# LAW, lanesorder with lanesslice: the host after it
def First.host.law() -> Type:
  @+z: X.Fixed -> @+o: Br.Says -> @+i: Nat -> @+c: Maybe<&2, Nat> -> @+t: Nat -> @+n: Nat -> @+us: X.Bs() -> @+asked: X.Bs() -> @+k: F.Fn() -> @+j: T.Bytes() -> @+s: Fl.Step -> @+xs: X.Bs() -> @+qs: X.Bs() -> @+odd: Bool -> @+e: U32 -> @+w0: Nat -> @+left: Maybe<&2, Nat> -> @+order: List<&2, Nat> -> @+ts: X.Rounds() -> @+gs: X.Grows() -> @+ds: Mm.Buffers -> X.Grants(X.Run.free(X.Fixed.run(z)), gs) -> X.Held(False{}, z, X.Pos{X.Place.first{o, i, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, Mm.Buffers.settle(ds)) -> X.Hosted.any(z, X.Pos{X.Place.first{o, i, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, X.Serves(z, X.Pos{X.Place.first{o, i, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, order, ts, gs, ds))

# The laws of the tracks
# ----------------------

def Dispatches() -> Type:
  First.law() & L.Module.law() & L.Works.law() & L.Boots.law() & L.Done.law()

def Hosts() -> Type:
  First.host.law() & L.Fit.law() & L.Module.law() & L.Works.host.law() & L.Boots.host.law()

def dispatch.at(+z: X.Fixed, w: X.Pos, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +bs: Mm.Buffers, l: Dispatches(), h: X.Held(True{}, z, w, On.Fresh(bs, Sv.Spirv.turn(ts)))) -> X.Dispatched(z, w, order, ts, gs, X.Goes(z, w, order, ts, gs, bs)):
  match w l:
    case X.Pos{X.Place.first{+o, +i, +c}, +t, +n, +us, +asked, +k, +j, +s, +xs, +qs, +odd, +e, +w0, +left} Tuple{first, _}:
      first(z)(o)(i)(c)(t)(n)(us)(asked)(k)(j)(s)(xs)(qs)(odd)(e)(w0)(left)(order)(ts)(gs)(bs)(h)
    case X.Pos{X.Place.boots{+o, +i}, +t, +n, +us, +asked, +k, +j, +s, +xs, +qs, +odd, +e, +w0, +left} Tuple{_, Tuple{module, Tuple{_, Tuple{boots, done}}}}:
      Bo.dispatch(module, boots, +z0 => +w1 => +f => wh => Sn.legal(z0, w1, f, wh), done, z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, o, i, left, order, ts, gs, bs, h)
    case X.Pos{X.Place.works{+c}, +t, +n, +us, +asked, +k, +j, +s, +xs, +qs, +odd, +e, +w0, +left} Tuple{_, Tuple{module, Tuple{works, Tuple{_, done}}}}:
      Wk.dispatch(module, works, done, z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, c, left, order, ts, gs, bs, h)

def host.at(+z: X.Fixed, w: X.Pos, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +ds: Mm.Buffers, l: Hosts(), +gr: X.Grants(X.Run.free(X.Fixed.run(z)), gs), h: X.Held(False{}, z, w, Mm.Buffers.settle(ds))) -> X.Hosted.any(z, w, X.Serves(z, w, order, ts, gs, ds)):
  match w l:
    case X.Pos{X.Place.first{+o, +i, +c}, +t, +n, +us, +asked, +k, +j, +s, +xs, +qs, +odd, +e, +w0, +left} Tuple{first, _}:
      first(z)(o)(i)(c)(t)(n)(us)(asked)(k)(j)(s)(xs)(qs)(odd)(e)(w0)(left)(order)(ts)(gs)(ds)(gr)(h)
    case X.Pos{X.Place.boots{+o, +i}, +t, +n, +us, +asked, +k, +j, +s, +xs, +qs, +odd, +e, +w0, +left} Tuple{_, Tuple{fl, Tuple{module, Tuple{_, boots}}}}:
      Inl{Se2.host(fl, module, boots, z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, o, i, left, order, ts, gs, ds, gr, h)}
    case X.Pos{X.Place.works{+c}, +t, +n, +us, +asked, +k, +j, +s, +xs, +qs, +odd, +e, +w0, +left} Tuple{_, Tuple{_, Tuple{module, Tuple{works, _}}}}:
      Inl{Ho.host(module, works, z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, c, left, order, ts, gs, ds, gr, h)}

# LAW: Dispatch.law of lanes_x2.bend
def dispatch(l: Dispatches()) -> X.Dispatch.law():
  +z => +w => +order => +ts => +gs => +bs => h => dispatch.at(z, w, order, ts, gs, bs, l, h)

# LAW: Host.law of lanes_x2.bend
def host(l: Hosts()) -> X.Host.law():
  +z => +w => +order => +ts => +gs => +ds => +gr => h => host.at(z, w, order, ts, gs, ds, l, gr, h)

# A run
# -----

def Laws(n: Nat) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+m:
      Dispatches() & Hosts() & Laws(m)

def Said(+z: X.Fixed, +o: Oc.Outcome) -> Type:
  Lo.Said(~X.Fixed, ~X.Good, z, o)

def step(d: Dispatches(), g: Hosts(), +z: X.Fixed, +h: Sv.Spirv.Host, +b: Nat, +w: X.Pos, +x: Sv.Spirv.Next, i: X.Inv(z, h, b, w, x)) -> Lo.Step(~X.Fixed, ~X.Pos, ~X.Inv, ~X.Left, ~X.Good, z, h, b, w, x):
  St.step.at(z, h, b, w, x, dispatch(d), host(g), i)

# LAW: after any number of steps
def safe(f: Nat, l: Laws(1n+f), +z: X.Fixed, +h: Sv.Spirv.Host, +b: Nat, +w: X.Pos, +x: Sv.Spirv.Next, i: X.Inv(z, h, b, w, x)) -> Said(z, Sv.Spirv.go(f, x, h)):
  match f l:
    case 0n Tuple{d, Tuple{g, _}}:
      Lo.zero.step(~X.Fixed, ~X.Pos, ~X.Inv, ~X.Left, ~X.Good, z, h, b, w, x, step(d, g, z, h, b, w, x, i))
    case 1n+(+p) Tuple{d, Tuple{g, more}}:
      Lo.next.step(~X.Fixed, ~X.Pos, ~X.Inv, ~X.Left, ~X.Good, z, h, b, p, w, x, step(d, g, z, h, b, w, x, i), +w2 => +y => q => safe(p, more, z, h, b, w2, y, q))

def later(k: Nat, l: Laws(k), +z: X.Fixed, +h: Sv.Spirv.Host, +b: Nat) -> Lo.Later(~X.Fixed, ~X.Pos, ~X.Inv, ~X.Left, ~X.Good, z, h, b, k):
  match k l:
    case 0n _:
      Unit{}
    case 1n+(+j) Tuple{d, Tuple{g, more}}:
      +w => +y => +f => i => q => Lo.ends.step(~X.Fixed, ~X.Pos, ~X.Inv, ~X.Left, ~X.Good, z, h, b, j, f, w, y, step(d, g, z, h, b, w, y, i), q, later(j, more, z, h, b))

# LAW: with at most k dispatches left after the next one, so many steps are enough
def ends(+k: Nat, l: Laws(1n+k), +z: X.Fixed, +h: Sv.Spirv.Host, +b: Nat, +f: Nat, +w: X.Pos, +x: Sv.Spirv.Next, i: X.Inv(z, h, b, w, x), +q: X.Left(z, k, w)) -> X.Good(z, Sv.Spirv.go(Nat.add(Lo.Enough(b, k), f), x, h)):
  match l:
    case Tuple{d, Tuple{g, more}}:
      Lo.ends.step(~X.Fixed, ~X.Pos, ~X.Inv, ~X.Left, ~X.Good, z, h, b, k, f, w, x, step(d, g, z, h, b, w, x, i), q, later(k, more, z, h, b))
