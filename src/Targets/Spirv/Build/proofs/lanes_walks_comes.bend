# One turn less before the call
# =============================
#
# Comes.law of ./lanes_inside_ahead.bend. LEMMA comes: it holds for each kind of the turn, from one premise:
#
#   First.law   the same law when no turn is left before the call (j is 0): then the turn is the first one of the program, and no longer one of the way back

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ../../Shader/proofs/code.bend as C
import ./lanes_main.bend as M
import ./lanes_lane.bend as L
import ./lanes_known_on.bend as Ko
import ./lanes_watch.bend as Wa
import ./lanes_due_places.bend as Dp
import ./lanes_inside_law.bend as I
import ./lanes_inside_busy.bend as Bu
import ./lanes_inside_step.bend as St
import ./lanes_inside_view.bend as Iv
import ./lanes_inside_ran.bend as Rn
import ./lanes_saves_on.bend as So
import ../../Machine/proofs/lets.bend as Le
import ./lanes_quits_saves.bend as Qs
import ./lanes_stay_kind.bend as Sk
import ./lanes_inside_stay.bend as Sy
import ./lanes_inside_plain.bend as Pl
import ./lanes_inside_goes.bend as Go
import ./lanes_behind_facts.bend as Bh
import ./lanes_behind_task.bend as Bt
import ./lanes_inside_ahead.bend as Ah
import ../../Machine/impl.bend as Ma
import ./lanes_walk_more.bend as Wm
import ./lanes_walks_puts.bend as Pu
import ./lanes_walks_view.bend as Vw
import ./lanes_walks_loads.bend as Wl
import ./lanes_walks_place.bend as Wp

def Vs() -> Data:
  List<&2, U32>

# The slice
# ---------

def wide(+two: Nat, +e: {Nm.fits(Nu.n30(), Sl.Slice.size(two)) == True{} : Bool}) -> Pu.Fits(Nat.add(Sl.Slice.links(two), 128n)):
  Nm.fits.more(Nu.n30(), 2n, Nat.add(Sl.Slice.links(two), 128n), (%K.add.comm(128n, Sl.Slice.links(two)) : {Nm.fits(Nu.n30(), _) == True{} : Bool}; e))

def room.of(+l: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +us: Mm.Buffers, +z: Gc.And(Gc.And(Le.Room(vs), So.Sized(two, v)), S.View.of(us, l, two, So.Out(two, vs, v))), g: Hp.Ex(Nat, q => Gc.And(Dp.Small(q), Wa.Pages(us, q)))) -> Hp.Ex(Nat, q => Wl.Room(two, v, q)):
  match z g:
    case Tuple{Tuple{_, Tuple{+e, +sz}}, +vw} Tuple{+q, Tuple{+sm, +pg}}:
      (q, ((sz, (e, wide(two, e))), (Dp.small.fits(q, sm), Bt.pages.slice(l, two, vs, v, us, q, (e, sz), vw, pg))))

# The turn
# --------

def base(+g: N.Prog, +c: Ss.Call, +k: Nt.Wd, +cs: S.Cells, +s: S.Space, +j: Nat, +x: S.Cpu, +u: Mm.Buffers, +vs: Vs(), +v: Mm.Buffers, +z: S.Control.is(v, 0, 0), on: Ah.Comes.on(g, c, k, cs, s, j, x, u, vs, v)) -> Wl.Base(g, cs, u, v):
  match g on:
    case N.Prog{_, _, _, _, _, _} Tuple{Tuple{_, Tuple{+a, Tuple{+b, +d}}}, Tuple{+e, _}}:
      ((a, (b, d)), (e, z))

def turn.at(g: N.Prog, +p: Nat, +c: Ss.Call, +k: Nt.Wd, cs: S.Cells, +s: S.Space, +x: S.Cpu, +u: Mm.Buffers, +vs: Vs(), +more: Vs(), +v: Mm.Buffers, +q: Nat, +ba: Wl.Base(g, cs, u, v), +ful: Gt.Full(vs), +tw: Wm.Two.is(vs, Gr.U(N.Prog.two(g))), on: Ah.Comes.on(g, c, k, cs, s, 1n+p, x, u, vs, v), +rm: Wl.Room(N.Prog.two(g), v, q)) -> Ah.Came(1n+p, g, c, k, cs, s, x, u, vs, more, v):
  match g cs ba tw on rm:
    case N.Prog{+bs, +nn, +y, +tp, +two, +ms} S.Cells{+m, +shown, +ns, +ss} +ba +tw Tuple{Tuple{Tuple{+cx, _}, _}, Tuple{_, +way}} +rm:
      Wp.turned(bs, nn, y, tp, two, ms, c, k, m, shown, ns, ss, s, x, vs, more, u, v, q, p, rm, ba, Vw.row(vs, x, Gr.U(two), v, ful, cx, tw), way)

def turn(+g: N.Prog, +p: Nat, +c: Ss.Call, +k: Nt.Wd, +cs: S.Cells, +s: S.Space, +x: S.Cpu, +u: Mm.Buffers, +vs: Vs(), +more: Vs(), +v: Mm.Buffers, +z: S.Control.is(v, 0, 0), +ful: Gt.Full(vs), +tw: Wm.Two.is(vs, Gr.U(N.Prog.two(g))), +on: Ah.Comes.on(g, c, k, cs, s, 1n+p, x, u, vs, v), rm: Hp.Ex(Nat, q => Wl.Room(N.Prog.two(g), v, q))) -> Ah.Came(1n+p, g, c, k, cs, s, x, u, vs, more, v):
  match rm:
    case Tuple{+q, +rm}:
      turn.at(g, p, c, k, cs, s, x, u, vs, more, v, q, base(g, c, k, cs, s, 1n+p, x, u, vs, v, z, on), ful, tw, on, rm)

# What the state says
# -------------------

def two.of(+two: Nat, +vs: Vs(), +vm: Vs(), +more: Vs(), +bs: Mm.Buffers, +cu: Ah.Cut(vs, vm, more), h: S.Vars.has(vs, Ma.Two(), Gr.U(two))) -> Wm.Two.is(vm, Gr.U(two)):
  match cu:
    case Tuple{+e, +f}:
      Sy.two.vm(vm, more, Gr.U(two), bs, f, (%e : S.Vars.has(_, Ma.Two(), Gr.U(two)); h))

def full.of(+vs: Vs(), +vm: Vs(), +more: Vs(), cu: Ah.Cut(vs, vm, more)) -> Gt.Full(vm):
  (_, f) = cu
  f

def came(+q0: L.Deed, h: L.Here, x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +c: Ss.Call, +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, +p: Nat, +y: S.Cpu, +t: Mm.Buffers, be: Ah.Before(q0, h, x, u, a, i, cs, xs, ys, None{}, c, Nil{}), +cu: Ah.Cut(C.St.vs(x), vm, more),
  +on: Ah.Comes.on(St.Prog(I.Tn(h)), c, k, cs, s, 1n+p, y, t, vm, Ah.V(h, x))) -> Ah.Came(1n+p, St.Prog(I.Tn(h)), c, k, cs, s, y, t, vm, more, Ah.V(h, x)):
  match h x be cu on:
    case L.Here{N.Turn{+g, +q, +sp, +r, +e, +wd}, +d, +l, +w0, +most, +b, +j0, +b0} Me.St{+vs, +bs} Tuple{Tuple{Tuple{_, +wi}, _}, Tuple{Tuple{+wk, +sv}, Tuple{Tuple{+old, _}, _}}} +cu +on:
      +h = {St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0) : L.Here}
      +two = N.Prog.two(g)
      +v = Qs.At(l, two, bs)
      +bo = {St.bounds(h, a, i, C.St.bs(u), old) : Gc.And({U32.is_lt(r, 2) == True{} : Bool}, Gc.Le(wd, 64n))}
      +hr = {K.p2.fst({U32.is_lt(r, 2) == True{} : Bool}, Gc.Le(wd, 64n), bo) : {U32.is_lt(r, 2) == True{} : Bool}}
      +hl = {Rn.few(l, wd, wi, K.p2.snd({U32.is_lt(r, 2) == True{} : Bool}, Gc.Le(wd, 64n), bo)) : Gc.Le(1n+l, 64n)}
      +ft = {St.fits(h, a, i, C.St.bs(u), old) : M.Fits(d, two, wd, C.St.bs(u))}
      +la = {Iv.lane(h, Me.St{vs, bs}, u, hl, hr, ft, sv, wk) : Iv.Lane(l, two, vs, bs, v, C.St.bs(u))}
      turn(g, p, c, k, cs, s, y, t, vm, more, v, Go.control(l, two, vs, bs, v, C.St.bs(u), la), full.of(vs, vm, more, cu), two.of(two, vs, vm, more, bs, cu, Sy.two.has(l, two, vs, bs, v, C.St.bs(u), la)), on,
        room.of(l, two, vs, v, C.St.bs(u), Pl.size.of(l, two, vs, bs, C.St.bs(u), la), Bh.pages(d, two, wd, C.St.bs(u), ft)))

# The law
# -------

# PREMISE. Comes.law with j = 0: the lane is at the start of the call
def First.law(+q: L.Deed) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+cs: S.Cells -> @+xs: St.Ts() -> @+ys: St.Ts() -> @+c: Ss.Call -> @+vm: Vs() -> @+more: Vs() -> @+s: S.Space -> @+k: Nt.Wd -> @+y: S.Cpu -> @+t: Mm.Buffers ->
    {L.Here.l(h) == 0n : Nat} -> M.Right(I.Tn(h)) -> N.Means(I.Tn(h), a) -> Ah.Before(q, h, x, u, a, N.Far.to{0n}, cs, xs, ys, None{}, c, Nil{}) -> Ah.Cut(C.St.vs(x), vm, more) -> Ah.Space.is(0n, cs, s) ->
      Ah.Comes.on(St.Prog(I.Tn(h)), c, k, cs, s, 0n, y, t, vm, Ah.V(h, x)) -> L.OneOf(N.Means(I.Tn(h), a) & Ah.Came(0n, St.Prog(I.Tn(h)), c, k, cs, s, y, t, vm, more, Ah.V(h, x)), Sk.Goes(h, x, u, a, Some{cs}))

def comes.at(j: Nat, +q: L.Deed, first: First.law(q), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +c: Ss.Call, +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, +y: S.Cpu, +t: Mm.Buffers, +l0: {L.Here.l(h) == 0n : Nat}, right: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +be: Ah.Before(q, h, x, u, a, N.Far.to{j}, cs, xs, ys, None{}, c, Nil{}), +cu: Ah.Cut(C.St.vs(x), vm, more), +sa: Ah.Space.is(0n, cs, s), +on: Ah.Comes.on(St.Prog(I.Tn(h)), c, k, cs, s, j, y, t, vm, Ah.V(h, x))) -> L.OneOf(N.Means(I.Tn(h), a) & Ah.Came(j, St.Prog(I.Tn(h)), c, k, cs, s, y, t, vm, more, Ah.V(h, x)), Sk.Goes(h, x, u, a, Some{cs})):
  match j be on:
    case 0n +be +on:
      first(h)(x)(u)(a)(cs)(xs)(ys)(c)(vm)(more)(s)(k)(y)(t)(l0)(right)(me)(be)(cu)(sa)(on)
    case 1n+(+p) +be +on:
      Inl{(me, came(q, h, x, u, a, N.Far.to{1n+p}, cs, xs, ys, c, vm, more, s, k, p, y, t, be, cu, on))}

# LEMMA
def comes(+q: L.Deed, first: First.law(q)) -> Ah.Comes.law(q):
  +h => +x => +u => +a => +cs => +xs => +ys => +c => +vm => +more => +s => +k => +j => +y => +t => +l0 => right => me => +be => +cu => +sa => +on =>
    comes.at(j, q, first, h, x, u, a, cs, xs, ys, c, vm, more, s, k, y, t, l0, right, me, be, cu, sa, on)
