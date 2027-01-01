# What is known of a lane in a stop, for the head of its turn
# ============================================================
#
# LEMMA stood: from what Kind.law of ./lanes_halt_laws.bend is told, the lane as ./lanes_inside_kind.bend wants it, its variables at the machine of the walk, and the words that the head of a turn reads.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_rest.bend as Re
import ./lanes_bulk.bend as Bk
import ./lanes_inside_law.bend as I
import ./lanes_inside_ahead.bend as Ah
import ./lanes_inside_step.bend as St
import ./lanes_track.bend as Tr
import ./lanes_says.bend as Ys
import ./lanes_halt_turn.bend as Ht
import ../../../../Shared/proofs/kit.bend as K
import ./lanes_quits_saves.bend as Qs
import ./lanes_inside_view.bend as Iv
import ./lanes_behind_ground.bend as Bg
import ./lanes_inside_quit.bend as Qi
import ./lanes_inside_marked.bend as Md
import ./lanes_halt_laws.bend as Lw2
import ./lanes_inside_kind.bend as Ki

def Vs() -> Data:
  List<&2, U32>

def Vm(+y: Me.St) -> Vs():
  Bk.Of.machine(C.St.vs(y))

def More(+y: Me.St) -> Vs():
  Bk.Of.lane(C.St.vs(y))

# what is known of a lane in a stop: the lane, its variables, and the code and the first words of its slice
def Stood(+q0: L.Deed, +h: L.Here, +y: Me.St, +z: S.Cpu, +t: Mm.Buffers) -> Data:
  Gc.And(Ki.Lane(h, y, q0, Vm(y), More(y)), Gc.And(Tr.From(Bg.Two(h), Vm(y), z), Md.Alike(Bg.Two(h), t, Bg.V0(h, y))))

def alike(+two: Nat, +t: Mm.Buffers, +v: Mm.Buffers, h: S.View.same(0n, t, v, two)) -> Md.Alike(two, t, v):
  ((_, (_, e)), w) = h
  (e, w)

def from(+h: L.Here, +y: Me.St, +q0: L.Deed, +z: S.Cpu, +cu: Ah.Cut(C.St.vs(y), Vm(y), More(y)), +m: Ah.Machine(z, Vm(y)), l: Ki.Lane(h, y, q0, Vm(y), More(y))) -> Tr.From(Bg.Two(h), Vm(y), z):
  (c, _) = m
  ((_, (f, w)), _) = l
  (f, (c, w))

def lane(h: L.Here, +y: Me.St, +us: Me.St, +q0: L.Deed, +a: S.All, +i: N.Far, +el: {L.Here.l(h) == 0n : Nat}, +bf: Ht.Before(q0, h, y, us, a, i), +cu: Ah.Cut(C.St.vs(y), Vm(y), More(y))) -> Ki.Lane(h, y, q0, Vm(y), More(y)):
  match h y us el bf cu:
    case L.Here{N.Turn{+g, +q, +sp, +r, +e, +wd}, +d, +l, +w0, +most, +b, +j0, +b0} Me.St{+vs, +bs} Me.St{+yv, +yb} +el Tuple{Tuple{_, Tuple{_, +dq}}, Tuple{Tuple{+wk, +rn}, Tuple{Tuple{+old, _}, _}}} +cu:
      +h1 = {L.Here{N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0} : L.Here}
      +bo = {St.bounds(h1, a, i, yb, old) : Gc.And({U32.is_lt(r, 2) == True{} : Bool}, Gc.Le(wd, 64n))}
      +hl = {(%Equal.sym(Nat, l, 0n, el) : Gc.Le(1n+_, 64n); {==}) : Gc.Le(1n+l, 64n)}
      Ki.lane.of(h1, Me.St{vs, bs}, Me.St{yv, yb}, q0, Vm(Me.St{vs, bs}), More(Me.St{vs, bs}), dq, cu,
        ((cu, Ht.known(h1, Me.St{vs, bs}, wk)), (Iv.lane(h1, Me.St{vs, bs}, Me.St{yv, yb}, hl, K.p2.fst({U32.is_lt(r, 2) == True{} : Bool}, Gc.Le(wd, 64n), bo), St.fits(h1, a, i, yb, old), rn, wk), (wk, rn))))

def viewed(h: L.Here, +y: Me.St, +t: Mm.Buffers, +el: {L.Here.l(h) == 0n : Nat}, vw: S.View.same(0n, t, Ah.V(h, y), N.Prog.two(St.Prog(I.Tn(h))))) -> Md.Alike(Bg.Two(h), t, Bg.V0(h, y)):
  match h vw:
    case L.Here{N.Turn{+g, +q, +sp, +r, +e, +wd}, +d, +l, +w0, +most, +b, +j0, +b0} vw:
      alike(N.Prog.two(g), t, Qs.At(l, N.Prog.two(g), C.St.bs(y)), vw)

# LEMMA
def stood(+q0: L.Deed, +h: L.Here, +y: Me.St, +us: Me.St, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +x: S.Cpu, +z: S.Cpu, +u: Mm.Buffers, +t: Mm.Buffers, +j: Nat, +last: Bool, +ps: Re.Spots(), ar: Lw2.Args(q0, h, y, us, c, ck, x, z, u, t, j, last, ps)) -> Stood(q0, h, y, z, t):
  match ar:
    case Tuple{Tuple{+el, +bf}, Tuple{+cu, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{+m, _}, Tuple{+vw, _}}}}}}}:
      +la = lane(h, y, us, q0, N.Alone(c, ck), N.Far.on{j, last}, el, bf, cu)
      +aw = {viewed(h, y, t, el, vw) : Md.Alike(Bg.Two(h), t, Bg.V0(h, y))}
      (la, (from(h, y, q0, z, cu, m, la), aw))

def kind(h: L.Here, +y: Me.St, +q0: L.Deed, +go: Qi.Goes(q0), la: Ki.Lane(h, y, q0, Vm(y), More(y)), m: Md.Marked(Vm(y), Bg.V0(h, y))) -> {q0 == L.Deed.bulk{} : L.Deed}:
  match h la:
    case L.Here{N.Turn{+g, +q, +sp, +r, +e, +wd}, +d, +l, +w0, +most, +b, +j0, +b0} Tuple{Tuple{Tuple{+ow, +dq}, _}, _}:
      Ki.kind(l, N.Prog.two(g), wd, q0, Vm(y), More(y), C.St.bs(y), Qs.At(l, N.Prog.two(g), C.St.bs(y)), go, ow, dq, m)

def marked(+q0: L.Deed, +h: L.Here, +y: Me.St, +z: S.Cpu, +t: Mm.Buffers, +go: Qi.Goes(q0), st: Stood(q0, h, y, z, t), +vs: Vs(), +ws: Vs(), +u1: Mm.Buffers, +f: Tr.From(Bg.Two(h), vs, z), +ce: Ys.Step.cells(Bg.Two(h), z, t), +bu: N.Bulk(Bg.Two(h), vs, t, ws, u1)) -> {q0 == L.Deed.bulk{} : L.Deed}:
  (la, (+m, +al)) = st
  kind(h, y, q0, go, la, Md.cells(Bg.Two(h), z, t, Bg.V0(h, y), Vm(y), m, al, ce, Md.mine(Bg.Two(h), z, t, vs, Vm(y), f, m, Md.walk(Bg.Two(h), t, vs, ws, u1, Md.full.of(Bg.Two(h), vs, z, f), bu))))

# LEMMA. A turn with a mark is one of the kind bulk
def bulk(+q0: L.Deed, +h: L.Here, +y: Me.St, +us: Me.St, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +x: S.Cpu, +z: S.Cpu, +u: Mm.Buffers, +t: Mm.Buffers, +j: Nat, +last: Bool, +ps: Re.Spots(), +go: Qi.Goes(q0), +ar: Lw2.Args(q0, h, y, us, c, ck, x, z, u, t, j, last, ps), b: Lw2.Bulks(Bg.Two(h), z, t)) -> {q0 == L.Deed.bulk{} : L.Deed}:
  (+vs, (+z1, (+ws, (+u1, (_, ((+f, +ce), ((+bu, _), _))))))) = b
  marked(q0, h, y, z, t, go, stood(q0, h, y, us, c, ck, x, z, u, t, j, last, ps, ar), vs, ws, u1, f, ce, bu)
