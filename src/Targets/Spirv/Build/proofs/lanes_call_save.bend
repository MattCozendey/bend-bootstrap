# The save of the lane at the call: what the buffers say then
# ===========================================================
#
# bs: the buffers at the start of the turn, ds: where the lane is at the call (it sees w there, with the variables vs), us: behind its save. The lane writes only its own slice, and there only its registers and six links.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/block.bend as Lb
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_idle_after.bend as Af
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as Ac
import ./lanes_boots_pass.bend as Bp
import ./lanes_boots_halt.bend as Hl
import ./lanes_boots_mid.bend as Md
import ./lanes_first_turn.bend as Ft
import ./lanes_first_saves.bend as Fs
import ./lanes_save_sees.bend as Sv
import ./lanes_saves_on.bend as So
import ./lanes_start_saved.bend as Sa
import ./lanes_next_call.bend as Nx
import ./lanes_still_loaded.bend as Ld
import ./lanes_solo_call.bend as Ca
import ./lanes_solo_serve.bend as Ss2
import ./lanes_rides.bend as Ri
import ./lanes_unasked.bend as Qu
import ./lanes_call_kept.bend as Kp
import ./lanes_call_goes.bend as Cg
import ./lanes_call_open.bend as Cp

def Vs() -> Data:
  List<&2, U32>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

# the save runs, and writes only the slice of the lane
def saved(+two: Nat, +vs: Vs(), +w: Mm.Buffers, +ds: Mm.Buffers, +f: Ac.Fits(two), +base: Sc.Based(vs, Gr.U(0n)), +vw: S.View.of(ds, 0n, two, w), +q: So.Quiet(two, vs, w, 0)) ->
  Bp.Both(two, Me.Code.run(G.Group.slice(L.Save.code()), 0, 0, 0, vs, ds), ds, So.Out.vars(two, vs, w), So.Out(two, vs, w)):
  Bp.both(L.Save.code(), two, vs, w, ds, So.Out.vars(two, vs, w), So.Out(two, vs, w), f, {==}, base, vw, So.runs(two, vs, w, 0, q))

# a link that the save does not write
def link(+two: Nat, +vs: Vs(), +w: Mm.Buffers, +us: Mm.Buffers, +i: Nat, +x: U32, +sz: So.Sized(two, w), +hi: Gc.Le(1n+i, 128n), o: Sv.Other(Gr.U(i)), +uw: S.View.of(us, 0n, two, So.Out(two, vs, w)), h: S.Link.is(w, two, Gr.U(i), x)) -> S.Link.is(us, two, Gr.U(i), x):
  Hl.of.view(two, So.Out(two, vs, w), us, i, x, hi, uw, Sa.on(two, vs, w, Gr.U(i), x, Sa.stays(two, vs, w, i, sz, hi, o), h))

# a word of the lane that the save does not write
def control(+two: Nat, +vs: Vs(), +w: Mm.Buffers, +us: Mm.Buffers, +i: Nat, +x: U32, +e: {Me.Read(w, 0, Gr.U(i)) == Me.Read(So.Out(two, vs, w), 0, Gr.U(i)) : Maybe<&2, U32>}, +lt: {Nat.is_lt(i, 128n) == True{} : Bool}, +uw: S.View.of(us, 0n, two, So.Out(two, vs, w)), h: S.Control.is(w, Gr.U(i), x)) -> S.Control.is(us, Gr.U(i), x):
  +v = So.Out(two, vs, w)
  %Ft.inside(v, us, Sl.Slice.size(two), i, K.lt.le.lt(i, 128n, Sl.Slice.size(two), lt, {==}), uw) : {_ == Some{x} : Maybe<&2, U32>}
  %e : {_ == Some{x} : Maybe<&2, U32>}
  h

def quiet(+two: Nat, +e: U32, +vs: Vs(), +w: Mm.Buffers, +bs: Mm.Buffers, +us: Mm.Buffers, +md: U32, +ca: Hl.Carried(Kp.Links(), two, bs, us), +uw: S.View.of(us, 0n, two, So.Out(two, vs, w)), +hm: S.Link.is(us, two, 49, md), +cm: B.Calm.mode(md), b: Cg.Blank(two, So.Out(two, vs, w)), h: B.Root.quiet(two, e, bs)) -> B.Root.quiet(two, e, us):
  match b h:
    case Tuple{+b20, Tuple{+b21, Tuple{+b44, Tuple{+b45, _}}}} Tuple{Tuple{+h17, _}, Tuple{Tuple{Tuple{+h119, +h104}, Tuple{_, Tuple{+h47, +lt}}}, Tuple{Tuple{+cl, Tuple{+h100, +c4}}, Tuple{+h124, Tuple{+h125, Tuple{+h127, Tuple{+h80, Tuple{+h84, Tuple{+ln, Tuple{+h57, +l6}}}}}}}}}}:
      +v = So.Out(two, vs, w)
      ((Kp.carry(two, bs, us, 17n, 0, {==}, ca, h17), (Hl.of.view(two, v, us, 20n, 0, {==}, uw, b20), (Hl.of.view(two, v, us, 21n, 0, {==}, uw, b21), (Hl.of.view(two, v, us, 44n, 0, {==}, uw, b44), Hl.of.view(two, v, us, 45n, 0, {==}, uw, b45))))),
        (((Kp.carry(two, bs, us, 119n, 0, {==}, ca, h119), Kp.carry(two, bs, us, 104n, 0, {==}, ca, h104)), ((md, (hm, cm)), (Kp.carry(two, bs, us, 47n, e, {==}, ca, h47), lt))),
          ((cl, (Kp.carry(two, bs, us, 100n, cl, {==}, ca, h100), c4)), (Kp.carry(two, bs, us, 124n, 0, {==}, ca, h124), (Kp.carry(two, bs, us, 125n, 0, {==}, ca, h125), (Kp.carry(two, bs, us, 127n, 0, {==}, ca, h127), (Kp.carry(two, bs, us, 80n, 0, {==}, ca, h80), (Kp.carry(two, bs, us, 84n, 0, {==}, ca, h84), (ln, (Kp.carry(two, bs, us, 57n, ln, {==}, ca, h57), l6))))))))))

def status(+two: Nat, +vs: Vs(), +w: Mm.Buffers, +us: Mm.Buffers, +sz: So.Sized(two, w), +uw: S.View.of(us, 0n, two, So.Out(two, vs, w)), +h0: S.Control.is(w, 0, 0)) -> S.Control.is(us, 0, 0):
  control(two, vs, w, us, 0n, 0, Cg.low(two, vs, w, 0n, sz, {==}, {==}), {==}, uw, h0)

def third(+two: Nat, +vs: Vs(), +w: Mm.Buffers, +us: Mm.Buffers, +sz: So.Sized(two, w), +uw: S.View.of(us, 0n, two, So.Out(two, vs, w)), x: Hp.Ex(U32, x => {Me.Read(w, 0, 3) == Some{x} : Maybe<&2, U32>})) -> Hp.Ex(U32, x => S.Control.is(us, 3, x)):
  match x:
    case Tuple{+x, +hx}:
      (x, control(two, vs, w, us, 3n, x, Cg.low(two, vs, w, 3n, sz, {==}, {==}), {==}, uw, hx))

def asks(+two: Nat, +vs: Vs(), +w: Mm.Buffers, +us: Mm.Buffers, +sz: So.Sized(two, w), +uw: S.View.of(us, 0n, two, So.Out(two, vs, w)), +ha: S.Link.is(w, two, G.At.asks(), 0)) -> S.Link.is(us, two, G.At.asks(), 0):
  link(two, vs, w, us, 123n, 0, sz, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), uw, ha)

def short(+two: Nat, +vs: Vs(), +w: Mm.Buffers, +us: Mm.Buffers, +sh: U32, +sz: So.Sized(two, w), +uw: S.View.of(us, 0n, two, So.Out(two, vs, w)), +hs: S.Link.is(w, two, G.At.short(), sh)) -> S.Link.is(us, two, G.At.short(), sh):
  link(two, vs, w, us, 89n, sh, sz, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), uw, hs)

def calm.of(+two: Nat, +vs: Vs(), +w: Mm.Buffers, +us: Mm.Buffers, +sh: U32, +sz: So.Sized(two, w), +uw: S.View.of(us, 0n, two, So.Out(two, vs, w)), +h0: S.Control.is(w, 0, 0), +ha: S.Link.is(w, two, G.At.asks(), 0), +hs: S.Link.is(w, two, G.At.short(), sh), +ns: {U32.is_eq(sh, 2) == False{} : Bool}, +xs: Gc.Alt({U32.is_eq(sh, 1) == False{} : Bool}, N.Pages.exact(us)), x: Hp.Ex(U32, x => {Me.Read(w, 0, 3) == Some{x} : Maybe<&2, U32>})) -> Cp.Calm(two, us):
  (status(two, vs, w, us, sz, uw, h0), (third(two, vs, w, us, sz, uw, x), (asks(two, vs, w, us, sz, uw, ha), (sh, (short(two, vs, w, us, sh, sz, uw, hs), (ns, xs))))))

def calm(+two: Nat, +vs: Vs(), +w: Mm.Buffers, +us: Mm.Buffers, +sh: U32, +sz: So.Sized(two, w), +uw: S.View.of(us, 0n, two, So.Out(two, vs, w)), +h0: S.Control.is(w, 0, 0), +ha: S.Link.is(w, two, G.At.asks(), 0), +hs: S.Link.is(w, two, G.At.short(), sh), +ns: {U32.is_eq(sh, 2) == False{} : Bool}, +xs: Gc.Alt({U32.is_eq(sh, 1) == False{} : Bool}, N.Pages.exact(us))) -> Cp.Calm(two, us):
  calm.of(two, vs, w, us, sh, sz, uw, h0, ha, hs, ns, xs, Fs.in.read(w, 3, So.low.at(two, w, 3n, sz, {==})))

# The buffers 1, 2 and 3 are the same
# -----------------------------------

def Same(+ds: Mm.Buffers, +us: Mm.Buffers) -> Data:
  Gc.And({Mm.Buffers.at(ds, 1) == Mm.Buffers.at(us, 1) : Mb()}, Gc.And({Mm.Buffers.at(ds, 2) == Mm.Buffers.at(us, 2) : Mb()}, {Mm.Buffers.at(ds, 3) == Mm.Buffers.at(us, 3) : Mb()}))

def one(+b1: Mb(), +b2: Mb(), +b3: Mb(), +b4: Mb(), +a: {b2 == b1 : Mb()}, +b: {b2 == b3 : Mb()}, +c: {b3 == b4 : Mb()}) -> {b1 == b4 : Mb()}:
  Equal.trans(Mb(), b1, b2, b4, Equal.sym(Mb(), b2, b1, a), Equal.trans(Mb(), b2, b3, b4, b, c))

def shared.of(+ds: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +us: Mm.Buffers, a: Sc.Shared.same(w, ds), b: Gc.And(Sc.Buffer.same(w, v, 1), Gc.And(Sc.Buffer.same(w, v, 2), Sc.Buffer.same(w, v, 3))), c: Sc.Shared.same(v, us)) -> Same(ds, us):
  match a b c:
    case Tuple{+a1, Tuple{+a2, +a3}} Tuple{+b1, Tuple{+b2, +b3}} Tuple{+c1, Tuple{+c2, +c3}}:
      (one(Mm.Buffers.at(ds, 1), Mm.Buffers.at(w, 1), Mm.Buffers.at(v, 1), Mm.Buffers.at(us, 1), a1, b1, c1), (one(Mm.Buffers.at(ds, 2), Mm.Buffers.at(w, 2), Mm.Buffers.at(v, 2), Mm.Buffers.at(us, 2), a2, b2, c2), one(Mm.Buffers.at(ds, 3), Mm.Buffers.at(w, 3), Mm.Buffers.at(v, 3), Mm.Buffers.at(us, 3), a3, b3, c3)))

def three.of(+ds: Mm.Buffers, +us: Mm.Buffers, +d1: Mm.Buffer, +d2: Mm.Buffer, +d3: Mm.Buffer, a: Same(ds, us), t: Md.Three(ds, d1, d2, d3)) -> Md.Three(us, d1, d2, d3):
  match a t:
    case Tuple{+a1, Tuple{+a2, +a3}} Tuple{+t1, Tuple{+t2, +t3}}:
      ((%a1 : {_ == Some{d1} : Mb()}; t1), ((%a2 : {_ == Some{d2} : Mb()}; t2), (%a3 : {_ == Some{d3} : Mb()}; t3)))
