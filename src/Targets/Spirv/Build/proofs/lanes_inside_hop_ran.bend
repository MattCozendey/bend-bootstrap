# The pass of a lane at the turn to the next call, in the walk
# ============================================================
#
# As the end of ./lanes_inside_stay.bend, for the place call of ./lanes_inside_case.bend. LEMMA turn, from one premise: what this turn touches and leaves, as More.law there says it of the turns that stay in the call

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_own_notes.bend as On
import ./lanes_own_rule.bend as Os
import ./lanes_block.bend as Bl
import ./lanes_kept_rule.bend as Kr
import ./lanes_track.bend as Tr
import ./lanes_inside_store.bend as Sr
import ./lanes_inside_more.bend as Mr
import ./lanes_inside_mute.bend as Mu
import ./lanes_inside_ahead.bend as Ah
import ./lanes_lane.bend as L
import ./lanes_known_on.bend as Ko
import ./lanes_rest.bend as Re
import ./lanes_inside_stays.bend as Sy
import ./lanes_inside_counts.bend as Ct
import ./lanes_behind_here.bend as Bh
import ./lanes_inside_goes.bend as Go
import ./lanes_meets.bend as Mt
import ./lanes_inside_law.bend as I
import ./lanes_inside_step.bend as Ist
import ./lanes_behind_ground.bend as Bg
import ./lanes_host_starts.bend as Hs
import ./lanes_inside_onward.bend as Onw
import ./lanes_inside_stood.bend as Sta
import ./lanes_inside_case.bend as Cas
import ./lanes_says.bend as Lss
import ./lanes_behind_start.bend as Bst
import ./lanes_next_means.bend as Nxm
import ./lanes_main.bend as Lms
import ./lanes_inside_stay.bend as Isy
import ./lanes_inside_hop_pass.bend as Hpa

# PREMISE, a fact of the turn to the next call
def More.call.law(+q: L.Deed) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> @+cs: S.Cells -> @+xs: Ist.Ts() -> @+ys: Ist.Ts() -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: Isy.Es() -> @+vm: Isy.Vs() -> @+more: Isy.Vs() -> @+s: S.Space -> @+k: Nt.Wd -> @+at: Ah.At -> @+j: Nat -> @+z: S.Cpu -> @+w: Mm.Buffers -> @+t: Mm.Buffers -> @+last: Bool -> @+pg: Nat -> @+d: Mt.Pose -> @+p: Bl.Where -> @+n: Nat -> @+goes: Bool -> @+z1: S.Cpu -> @+u1: Mm.Buffers -> @+gs: N.Halfs() ->
    Go.Told(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, Ah.Now{j, z, w, t, last}) -> Nxm.Low(own, es, Bl.Call.below(c)) -> Go.Past.call(h, own, c, es, s, k, at, Ah.Now{j, z, w, t, last}, pg, d, p, n) -> Cas.Made(goes, last, Kr.Rule(Hs.Word.count(), Go.Fx(h, pg), p), Ist.Prog(I.Tn(h)), z, w, z1, u1, gs) -> Cas.Site.is(Cas.Site.call{}, goes, Ist.Prog(I.Tn(h)), Go.Fx(h, pg), L.Here.l(h), d, S.Cells.with(Go.Cells.of(L.Here.l(h), s, at), Mt.Pose.mem(d)), z, w, z1, u1) ->
      @+vs: Isy.Vs() -> @+ws: Isy.Vs() -> Tr.From(Go.Two(h), vs, z) -> N.Turned(Go.Two(h), vs, w, ws, u1) -> S.Vars.cpu(ws, z1) -> Isy.More.says(own, es, at, L.Here.l(h), Go.Two(h), Kr.Rule(Hs.Word.count(), Go.Fx(h, pg), p), s, vs, w, ws, u1) & Sy.Ends(L.Here.l(h), w, u1)

# the turn of the machine, and the pass
def Ran(+h: L.Here, +x: Me.St, +own: Maybe<&2, S.Own>, +es: Isy.Es(), +cs: S.Cells, +s: S.Space, at: Ah.At, +vm: Isy.Vs(), +more: Isy.Vs(), +z: S.Cpu, +w: Mm.Buffers, +z1: S.Cpu, +u1: Mm.Buffers) -> Type:
  match at:
    case Ah.At{_, _, _, +ks, _, +ns, +ms}:
      Sigma<&2, &1, Isy.Vs(), vs => Sigma<&2, &1, Isy.Vs(), ws => Gc.And(Tr.From(Go.Two(h), vs, z), Gc.And(N.Turned(Go.Two(h), vs, w, ws, u1), S.Vars.cpu(ws, z1))) & Hpa.Passed(Ist.Prog(I.Tn(h)), L.Here.l(h), own, cs, s, ks, ms, N.Task.count(own, es, ns), vm, more, Bg.V0(h, x), ws, u1)>>

def went(+h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: Ist.Ts(), +ys: Ist.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Isy.Es(), +vm: Isy.Vs(), +more: Isy.Vs(), +s: S.Space, +k: Nt.Wd, +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +pg: Nat, +d: Mt.Pose, +p: Bl.Where, +n: Nat, +goes: Bool, +z1: S.Cpu, +u1: Mm.Buffers, +gs: N.Halfs(), +x0: S.Cpu, +u0: Mm.Buffers, +m: Os.Words(), +ks: Os.Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ms: N.Halfs(), +vs: Isy.Vs(), +ws: Isy.Vs(), +la: Isy.Lane(h, x, vm, more), +sd: Gc.And(Sr.Stand(Hs.Word.count(), Ist.Prog(I.Tn(h)), Go.Fx(h, pg), L.Here.l(h), cs, Bh.Mem(L.Here.l(h), m), ks, s, p), Ct.Near(s, p)), +sr: Ah.Start.is(Ist.Prog(I.Tn(h)), L.Here.l(h), own, c, es, k, cs, s, Ah.At{x0, u0, m, ks, hs, ns, ms}), +on: Ah.Goes.on(Ist.Prog(I.Tn(h)), L.Here.l(h), own, es, cs, s, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}, vm, Bg.V0(h, x)),
  +fr: Tr.From(Go.Two(h), vs, z), +tu: N.Turned(Go.Two(h), vs, w, ws, u1), +cy: S.Vars.cpu(ws, z1), +says: Lss.Step.says(Tr.Act.turn{}, False{}, goes, last, Kr.Rule(Hs.Word.count(), Go.Fx(h, pg), p), Go.Two(h), z, w, z1, u1), +q1: S.Control.is(u1, 0, 0),
  hm: Gc.And(Mr.More(L.Here.l(h), Go.Two(h), Kr.Rule(Hs.Word.count(), Go.Fx(h, pg), p), On.Notes(ms, N.Task.count(own, es, ns), s), vs, w, ws, u1), Isy.Count(L.Here.l(h), s, w, u1)) & Sy.Ends(L.Here.l(h), w, u1), +pa: Isy.Parked(L.Here.l(h), own, more)) -> Hpa.Passed(Ist.Prog(I.Tn(h)), L.Here.l(h), own, cs, s, ks, ms, N.Task.count(own, es, ns), vm, more, Bg.V0(h, x), ws, u1):
  (+mi, ((+fm, +tm), (+z0, +sv))) = la
  (mr, ed) = hm
  +g = Ist.Prog(I.Tn(h))
  +l = L.Here.l(h)
  +v = {Bg.V0(h, x) : Mm.Buffers}
  Hpa.passed(g, Go.Fx(h, pg), l, cs, Bh.Mem(l, m), ks, s, p, ms, last, z, vs, vm, w, t, v, own, es, ns, x0, u0, m, hs, j, more, C.St.bs(x), Ko.Start(l, Go.Two(h)), Ko.Size(Go.Two(h)), Gr.U(Lms.Turn.w(I.Tn(h))), Gr.U(l), ws, u1, z1, goes, sd,
    Isy.start.size(g, l, cs, s, x0, u0, m, ks, hs, ms, N.Task.count(own, es, ns), j, z, w, t, last, vm, v, c, k, sv, Onw.open(g, l, own, es, cs, s, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}, vm, v, on), Bst.called(g, l, own, c, es, k, cs, s, x0, u0, m, ks, hs, ns, ms, sr)),
    mi, fm, tm, z0, q1, fr, tu, cy, says, mr, ed, pa, on)

# LEMMA. The pass of the lane at the turn to the next call, with the turn itself
def turn(+q: L.Deed, +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: Ist.Ts(), +ys: Ist.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Isy.Es(), +vm: Isy.Vs(), +more: Isy.Vs(), +s: S.Space, +k: Nt.Wd, +at: Ah.At, +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +pg: Nat, +d: Mt.Pose, +p: Bl.Where, +n: Nat, +goes: Bool, +z1: S.Cpu, +u1: Mm.Buffers, +gs: N.Halfs(), +mu: Mu.Mute(q), rule: More.call.law(q), +q1: S.Control.is(u1, 0, 0), +pa: Isy.Parked(L.Here.l(h), own, more), +to: Go.Told(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, Ah.Now{j, z, w, t, last}), +lo: Nxm.Low(own, es, Bl.Call.below(c)), +pc: Go.Past.call(h, own, c, es, s, k, at, Ah.Now{j, z, w, t, last}, pg, d, p, n), +mk: Cas.Made(goes, last, Kr.Rule(Hs.Word.count(), Go.Fx(h, pg), p), Ist.Prog(I.Tn(h)), z, w, z1, u1, gs), +si: Cas.Site.is(Cas.Site.call{}, goes, Ist.Prog(I.Tn(h)), Go.Fx(h, pg), L.Here.l(h), d, S.Cells.with(Go.Cells.of(L.Here.l(h), s, at), Mt.Pose.mem(d)), z, w, z1, u1)) -> Ran(h, x, own, es, cs, s, at, vm, more, z, w, z1, u1):
  match h at to pc mk si:
    case L.Here{N.Turn{+g0, +fq0, +sp0, +r0, +e0, +wd0}, +d0, +l0, +w0, +most0, +b0, +j0, +bs0} Ah.At{+x0, +u0, +m, +ks, +hs, +ns, +ms} Tuple{+kn, Tuple{Tuple{+sr, +ci}, Tuple{+on, +wo}}} +pc Tuple{Tuple{+vs, Tuple{+ws, Tuple{+fr, Tuple{+tu, Tuple{+cy, +eg}}}}}, +says} +si:
      +h = {L.Here{N.Turn{g0, fq0, sp0, r0, e0, wd0}, d0, l0, w0, most0, b0, j0, bs0} : L.Here}
      +at = {Ah.At{x0, u0, m, ks, hs, ns, ms} : Ah.At}
      +to = {(kn, ((sr, ci), (on, wo))) : Go.Told(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, Ah.Now{j, z, w, t, last})}
      +mk = {((vs, (ws, (fr, (tu, (cy, eg))))), says) : Cas.Made(goes, last, Kr.Rule(Hs.Word.count(), Go.Fx(h, pg), p), Ist.Prog(I.Tn(h)), z, w, z1, u1, gs)}
      +kw = {Isy.stay.known(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, j, z, w, t, last, pg, d, p, n, goes, z1, u1, gs, mu, to) : Gc.And(Isy.Lane(h, x, vm, more), Gc.And(Gc.Le(1n+L.Here.l(h), 64n), Re.Room(Go.Two(h))))}
      +kx = {K.p2.snd(Isy.Lane(h, x, vm, more), Gc.And(Gc.Le(1n+L.Here.l(h), 64n), Re.Room(Go.Two(h))), kw) : Gc.And(Gc.Le(1n+L.Here.l(h), 64n), Re.Room(Go.Two(h)))}
      (vs, (ws, ((fr, (tu, cy)), went(h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, j, z, w, t, last, pg, d, p, n, goes, z1, u1, gs, x0, u0, m, ks, hs, ns, ms, vs, ws, K.p2.fst(Isy.Lane(h, x, vm, more), Gc.And(Gc.Le(1n+L.Here.l(h), 64n), Re.Room(Go.Two(h))), kw),
        Sta.stood(h, own, c, es, cs, s, k, at, Ah.Now{j, z, w, t, last}, pg, d, p, n, Isy.space.of(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, kn), K.p2.fst(Gc.Le(1n+L.Here.l(h), 64n), Re.Room(Go.Two(h)), kx), K.p2.snd(Gc.Le(1n+L.Here.l(h), 64n), Re.Room(Go.Two(h)), kx), pc),
        sr, on, fr, tu, cy, says, q1, rule(h)(x)(u)(a)(i)(cs)(xs)(ys)(own)(c)(es)(vm)(more)(s)(k)(at)(j)(z)(w)(t)(last)(pg)(d)(p)(n)(goes)(z1)(u1)(gs)(to)(lo)(pc)(mk)(si)(vs)(ws)(fr)(tu)(cy), pa))))
