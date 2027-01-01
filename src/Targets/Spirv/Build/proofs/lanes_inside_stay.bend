# One turn more of a lane that stays in its call
# ==============================================
#
# Site.law of ./lanes_inside_case.bend for the place stay. LEMMA stay, for the kinds whose pass is one turn of the machine, from three premises:
#
#   More.law     what each turn of a walk in its call touches and leaves
#   Ends.law     the walks from the call come to an end
#   Parked.law   a first lane that works for an offer has the place of the program

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/may_loose.bend as Ls
import ./lanes_state.bend as S
import ./lanes_keeps.bend as Kp
import ./lanes_now.bend as N
import ./lanes_own_notes.bend as On
import ./lanes_own_rule.bend as Os
import ./lanes_block.bend as Bl
import ./lanes_kept_rule.bend as Kr
import ./lanes_track.bend as Tr
import ./lanes_walk_more.bend as Wm
import ./lanes_behind_sees.bend as Be
import ./lanes_inside_store.bend as Sr
import ./lanes_inside_more.bend as Mr
import ./lanes_inside_mute.bend as Mu
import ./lanes_inside_ended.bend as En
import ./lanes_inside_ahead.bend as Ah
import ./lanes_lane.bend as L
import ./lanes_inside_slice.bend as Is
import ./lanes_known_on.bend as Ko
import ./lanes_sees.bend as Lse
import ./lanes_rest.bend as Re
import ../../Link/proofs/state.bend as Lst
import ./lanes_inside_stays.bend as Sy
import ./lanes_inside_counts.bend as Ct
import ./lanes_inside_lent.bend as Ln2
import ./lanes_inside_did.bend as Did
import ./lanes_behind_here.bend as Bh
import ./lanes_inside_goes.bend as Go
import ./lanes_meets.bend as Mt
import ./lanes_inside_law.bend as I
import ./lanes_inside_step.bend as Ist
import ./lanes_behind_ground.bend as Bg
import ./lanes_host_starts.bend as Hs
import ./lanes_inside_onward.bend as Onw
import ./lanes_inside_run.bend as Rui
import ./lanes_inside_stood.bend as Sta
import ./lanes_on_view.bend as V2
import ./lanes_inside_view.bend as Iv
import ./lanes_quits_saves.bend as Qs
import ./lanes_turn_last.bend as Ltl
import ./lanes_since_size.bend as Ssz
import ./lanes_inside_case.bend as Cas
import ./lanes_says.bend as Lss
import ./lanes_behind_start.bend as Bst
import ./lanes_solo_turn.bend as Sot
import ./lanes_next_means.bend as Nxm
import ./lanes_main.bend as Lms
import ../../Machine/proofs/status_frame.bend as Msf
import ../../Machine/proofs/host/rule.bend as Rhu
import ../../Machine/proofs/status_turn.bend as Mst
import ../../Machine/proofs/like_same.bend as Las
import ./lanes_end_other.bend as Eo2
import ./lanes_inside_turn.bend as Itn
import ./lanes_end_lanes.bend as Enl

def Vs() -> Data:
  List<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# The premises
# ------------

# the high half of the word that counts the watched frames: the first lane leaves it, or it is 0
def Count(l: Nat, +s: S.Space, +w: Mm.Buffers, +u1: Mm.Buffers) -> Data:
  match l:
    case 0n:
      Is.Kept.zero(w, u1, U32.add(Lst.At(Nat.sub(S.Space.watch(s, 0n), 1n)), 1))
    case 1n+_:
      Unit

# what one turn leaves: the count of the first lane, and what says where the room of the lane is
def Left(+l: Nat, +s: S.Space, +w: Mm.Buffers, +u1: Mm.Buffers) -> Data:
  Gc.And(Count(l, s, w, u1), Kp.Keeps(l, w, u1))

def More.says(+own: Maybe<&2, S.Own>, +es: Es(), at: Ah.At, +l: Nat, +two: Nat, +q: Ck.Rule, +s: S.Space, +vs: Vs(), +w: Mm.Buffers, +ws: Vs(), +u1: Mm.Buffers) -> Data:
  match at:
    case Ah.At{_, _, _, _, _, +ns, +ms}:
      Gc.And(Mr.More(l, two, q, On.Notes(ms, N.Task.count(own, es, ns), s), vs, w, ws, u1), Left(l, s, w, u1))

# PREMISE, a fact of each turn of a walk that stays in its call: what ./lanes_inside_more.bend names, the word of the count, and the end of the memory of the first lane
def More.law(+q: L.Deed) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> @+cs: S.Cells -> @+xs: Ist.Ts() -> @+ys: Ist.Ts() -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: Es() -> @+vm: Vs() -> @+more: Vs() -> @+s: S.Space -> @+k: Nt.Wd -> @+at: Ah.At -> @+j: Nat -> @+z: S.Cpu -> @+w: Mm.Buffers -> @+t: Mm.Buffers -> @+last: Bool -> @+pg: Nat -> @+d: Mt.Pose -> @+p: Bl.Where -> @+n: Nat -> @+goes: Bool -> @+z1: S.Cpu -> @+u1: Mm.Buffers -> @+gs: N.Halfs() ->
    Go.Told(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, Ah.Now{j, z, w, t, last}) -> Nxm.Low(own, es, Bl.Call.below(c)) -> Go.Past.call(h, own, c, es, s, k, at, Ah.Now{j, z, w, t, last}, pg, d, p, n) -> Cas.Made(goes, last, Kr.Rule(Hs.Word.count(), Go.Fx(h, pg), p), Ist.Prog(I.Tn(h)), z, w, z1, u1, gs) -> Cas.Site.is(Cas.Site.stay{}, goes, Ist.Prog(I.Tn(h)), Go.Fx(h, pg), L.Here.l(h), d, S.Cells.with(Go.Cells.of(L.Here.l(h), s, at), Mt.Pose.mem(d)), z, w, z1, u1) ->
      @+vs: Vs() -> @+ws: Vs() -> Tr.From(Go.Two(h), vs, z) -> N.Turned(Go.Two(h), vs, w, ws, u1) -> S.Vars.cpu(ws, z1) -> More.says(own, es, at, L.Here.l(h), Go.Two(h), Kr.Rule(Hs.Word.count(), Go.Fx(h, pg), p), s, vs, w, ws, u1) & Sy.Ends(L.Here.l(h), w, u1)

# PREMISE: the walks from the call come to an end
def Ends.law(+q: L.Deed) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> @+cs: S.Cells -> @+xs: Ist.Ts() -> @+ys: Ist.Ts() -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: Es() -> @+vm: Vs() -> @+more: Vs() -> @+s: S.Space -> @+k: Nt.Wd -> @+at: Ah.At -> @+j: Nat -> @+z: S.Cpu -> @+w: Mm.Buffers -> @+t: Mm.Buffers -> @+last: Bool -> @+pg: Nat -> @+d: Mt.Pose -> @+p: Bl.Where -> @+n: Nat -> @+goes: Bool -> @+z1: S.Cpu -> @+u1: Mm.Buffers -> @+gs: N.Halfs() ->
    Go.Told(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, Ah.Now{j, z, w, t, last}) -> Nxm.Low(own, es, Bl.Call.below(c)) -> Go.Past.call(h, own, c, es, s, k, at, Ah.Now{j, z, w, t, last}, pg, d, p, n) -> Cas.Made(goes, last, Kr.Rule(Hs.Word.count(), Go.Fx(h, pg), p), Ist.Prog(I.Tn(h)), z, w, z1, u1, gs) -> Cas.Site.is(Cas.Site.stay{}, goes, Ist.Prog(I.Tn(h)), Go.Fx(h, pg), L.Here.l(h), d, S.Cells.with(Go.Cells.of(L.Here.l(h), s, at), Mt.Pose.mem(d)), z, w, z1, u1) -> Ah.Start.stops(Go.Two(h), at)

# the first lane works for an offer: then the program is parked, and the place is no 0
def Parked(l: Nat, own: Maybe<&2, S.Own>, +more: Vs()) -> Data:
  match l own:
    case 0n Some{_}:
      Hp.Ex(U32, a => Ln2.Away(more, a))
    case _ _:
      Unit

# PREMISE, on the state: a first lane with an offer has the program parked
def Parked.law(+q: L.Deed) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> @+cs: S.Cells -> @+xs: Ist.Ts() -> @+ys: Ist.Ts() -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: Es() -> @+vm: Vs() -> @+more: Vs() -> @+s: S.Space ->
    N.Means(I.Tn(h), a) -> Go.Known(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s) -> N.Means(I.Tn(h), a) & Parked(L.Here.l(h), own, more)

def Rules(+q: L.Deed) -> Type:
  More.law(q) & Ends.law(q) & Parked.law(q)

# The lane
# --------

def two.vm(+vm: Vs(), +more: Vs(), +t: U32, +bs: Mm.Buffers, +f: Gt.Full(vm), h: S.Vars.has(Gt.Lane.vars(vm, more), Ma.Two(), t)) -> Wm.Two.is(vm, t):
  Wm.two.back(vm, more, bs, t, h, Ts.some(vm, Ma.Two(), 0, (%Equal.sym(Vs(), Gt.Shape(vm), Gt.First(), f) : Ts.Yes(Gt.Has(_, Ma.Two(), 0)); {==})))

# what the lane has, for any of its variables
def Has(+l: Nat, +two: Nat, +wd: Nat, +q: L.Deed, +bs: Mm.Buffers, +v: Mm.Buffers, +vs: Vs()) -> Data:
  Gc.And(Gc.And(Rui.Has(l, two, wd, vs, bs), V2.Sees(vs, v, bs, Ko.Start(l, two), Ko.Size(two))), Gc.And(Gc.And(Ltl.Long(Me.St{vs, bs}), S.Vars.has(vs, Ma.Two(), Gr.U(two))), {L.Deed.of(Gr.U(l), Me.St{vs, bs}) == q : L.Deed}))

def num(l: Nat, h: Gc.Le(1n+l, 64n)) -> En.Num.of(l, Gr.U(l)):
  match l h:
    case 0n _:
      {==}
    case 1n+(+i) +h:
      Eo2.nonzero(i, Enl.number(i, h))

def mine.of(+l: Nat, +two: Nat, +wd: Nat, +q: L.Deed, +vm: Vs(), +more: Vs(), +bs: Mm.Buffers, +v: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +f: Gt.Full(vm), +mu: Mu.Mute(q), h: Has(l, two, wd, q, bs, v, Gt.Lane.vars(vm, more))) -> Gc.And(Itn.Mine(l, vm, more, v, Gr.U(l), bs, Ko.Start(l, two), Ko.Size(two), Gr.U(wd), Gr.U(l)), Wm.Two.is(vm, Gr.U(two))):
  ((+ha, +se), ((+ln, +tw), +dq)) = h
  ((((se, ln), (f, Rui.mine(vm, more, f, l, two, wd, bs, ha))), ((%Equal.sym(L.Deed, L.Deed.of(Gr.U(l), Me.St{Gt.Lane.vars(vm, more), bs}), q, dq) : Mu.Mute(_); mu), num(l, hl))), two.vm(vm, more, Gr.U(two), bs, f, tw))

def mine.cut(+l: Nat, +two: Nat, +wd: Nat, +q: L.Deed, +vs: Vs(), +vm: Vs(), +more: Vs(), +bs: Mm.Buffers, +v: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), cu: Ah.Cut(vs, vm, more), +mu: Mu.Mute(q), +h: Has(l, two, wd, q, bs, v, vs)) -> Gc.And(Itn.Mine(l, vm, more, v, Gr.U(l), bs, Ko.Start(l, two), Ko.Size(two), Gr.U(wd), Gr.U(l)), Gc.And(Gt.Full(vm), Wm.Two.is(vm, Gr.U(two)))):
  (+ev, +f) = cu
  +r = {mine.of(l, two, wd, q, vm, more, bs, v, hl, f, mu, (%ev : Has(l, two, wd, q, bs, v, _); h)) : Gc.And(Itn.Mine(l, vm, more, v, Gr.U(l), bs, Ko.Start(l, two), Ko.Size(two), Gr.U(wd), Gr.U(l)), Wm.Two.is(vm, Gr.U(two)))}
  (K.p2.fst(Itn.Mine(l, vm, more, v, Gr.U(l), bs, Ko.Start(l, two), Ko.Size(two), Gr.U(wd), Gr.U(l)), Wm.Two.is(vm, Gr.U(two)), r), (f, K.p2.snd(Itn.Mine(l, vm, more, v, Gr.U(l), bs, Ko.Start(l, two), Ko.Size(two), Gr.U(wd), Gr.U(l)), Wm.Two.is(vm, Gr.U(two)), r)))

def two.has(+l: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +v: Mm.Buffers, +us: Mm.Buffers, h: Iv.Lane(l, two, vs, bs, v, us)) -> S.Vars.has(vs, Ma.Two(), Gr.U(two)):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+a, _}}}}}}}}}:
      a

def size.has(+l: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +v: Mm.Buffers, +us: Mm.Buffers, h: Iv.Lane(l, two, vs, bs, v, us)) -> {W.Size(v, 0) == Some{Gr.U(Ko.Size(two))} : Maybe<&2, U32>}:
  match h:
    case Tuple{_, Tuple{Tuple{_, Tuple{_, +a}}, _}}:
      a

# what ./lanes_inside_turn.bend asks of the lane
def Lane(+h: L.Here, +x: Me.St, +vm: Vs(), +more: Vs()) -> Data:
  Gc.And(Itn.Mine(L.Here.l(h), vm, more, Bg.V0(h, x), Gr.U(L.Here.l(h)), C.St.bs(x), Ko.Start(L.Here.l(h), Go.Two(h)), Ko.Size(Go.Two(h)), Gr.U(Lms.Turn.w(I.Tn(h))), Gr.U(L.Here.l(h))),
    Gc.And(Gc.And(Gt.Full(vm), Wm.Two.is(vm, Gr.U(Go.Two(h)))), Gc.And(S.Control.is(Bg.V0(h, x), 0, 0), {W.Size(Bg.V0(h, x), 0) == Some{Gr.U(Ko.Size(Go.Two(h)))} : Maybe<&2, U32>})))

def lane(h: L.Here, x: Me.St, +u: Me.St, +q: L.Deed, +vm: Vs(), +more: Vs(), +mu: Mu.Mute(q), +hl: Gc.Le(1n+L.Here.l(h), 64n), +dq: {L.Deed.of(L.Here.n(h), x) == q : L.Deed}, +cu: Ah.Cut(C.St.vs(x), vm, more), +la: Bg.Lane(h, x, u)) -> Lane(h, x, vm, more):
  match h x hl dq cu la:
    case L.Here{N.Turn{+g, +fq, +sp, +r, +e, +wd}, +d, +l, +w0, +most, +b, +j0, +b0} Me.St{+vs, +bs} +hl +dq +cu Tuple{Tuple{_, +ln}, Tuple{+iv, Tuple{+wk, _}}}:
      +h = {L.Here{N.Turn{g, fq, sp, r, e, wd}, d, l, w0, most, b, j0, b0} : L.Here}
      +two = N.Prog.two(g)
      +v = Qs.At(l, two, bs)
      +m = {mine.cut(l, two, wd, q, vs, vm, more, bs, v, hl, cu, mu, ((Rui.has(h, Me.St{vs, bs}, two, bs, C.St.bs(u), wk, iv), Rui.sees(l, two, vs, bs, v, C.St.bs(u), iv)), ((ln, two.has(l, two, vs, bs, v, C.St.bs(u), iv)), dq)))
        : Gc.And(Itn.Mine(l, vm, more, v, Gr.U(l), bs, Ko.Start(l, two), Ko.Size(two), Gr.U(wd), Gr.U(l)), Gc.And(Gt.Full(vm), Wm.Two.is(vm, Gr.U(two))))}
      (K.p2.fst(Itn.Mine(l, vm, more, v, Gr.U(l), bs, Ko.Start(l, two), Ko.Size(two), Gr.U(wd), Gr.U(l)), Gc.And(Gt.Full(vm), Wm.Two.is(vm, Gr.U(two))), m), (K.p2.snd(Itn.Mine(l, vm, more, v, Gr.U(l), bs, Ko.Start(l, two), Ko.Size(two), Gr.U(wd), Gr.U(l)), Gc.And(Gt.Full(vm), Wm.Two.is(vm, Gr.U(two))), m),
        (Go.control(l, two, vs, bs, v, C.St.bs(u), iv), size.has(l, two, vs, bs, v, C.St.bs(u), iv))))

# The turn
# --------

def lent(l: Nat, own: Maybe<&2, S.Own>, +s: S.Space, +p: Bl.Where, +more: Vs(), +w: Mm.Buffers, +u1: Mm.Buffers, +ne: Ct.Near(s, p), co: Count(l, s, w, u1), pa: Parked(l, own, more)) -> Did.Lent(l, own, s, p, more, w, u1):
  match l own co pa:
    case 0n Some{_} co pa:
      ((ne, co), pa)
    case 0n None{} _ _:
      Unit{}
    case 1n+_ _ _ _:
      Unit{}

def start.size(+g: N.Prog, +l: Nat, +cs: S.Cells, +s: S.Space, +x0: S.Cpu, +u0: Mm.Buffers, +m: Os.Words(), +ks: Os.Spots(), +hs: N.Halfs(), +ys: N.Halfs(), +n: Nat, +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +vm: Vs(), +v: Mm.Buffers, +c: Ss.Call, +k: Nt.Wd, +sv: {W.Size(v, 0) == Some{Gr.U(Ko.Size(N.Prog.two(g)))} : Maybe<&2, U32>}, h: Onw.Told(g, l, cs, s, x0, u0, m, ks, hs, ys, n, j, z, w, t, last, vm, v),
  ca: Gc.And(Gc.And(N.Calls.in(u0, N.Prog.two(g)), N.Helper.far(l, N.Prog.layout(g), u0, ks, s)), N.Prog.calls(g, l, c, k, x0, u0, Lse.Cells.seen(cs, m, ks), s))) -> {W.Size(v, 0) == W.Size(w, 0) : Maybe<&2, U32>}:
  (+si, _) = h
  (((_, +su), _), _) = ca
  Equal.trans(Maybe<&2, U32>, W.Size(v, 0), Some{Gr.U(Ko.Size(N.Prog.two(g)))}, W.Size(w, 0), sv, Equal.sym(Maybe<&2, U32>, W.Size(w, 0), Some{Gr.U(Ko.Size(N.Prog.two(g)))}, Equal.trans(Maybe<&2, U32>, W.Size(w, 0), W.Size(u0, 0), Some{Gr.U(Ko.Size(N.Prog.two(g)))}, Ssz.since(j, l, g, x0, u0, z, w, last, hs, si), su)))

def status(+g: N.Prog, +l: Nat, +cs: S.Cells, +s: S.Space, +x0: S.Cpu, +u0: Mm.Buffers, +m: Os.Words(), +ks: Os.Spots(), +hs: N.Halfs(), +ys: N.Halfs(), +n: Nat, +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +vm: Vs(), +v: Mm.Buffers, +z0: S.Control.is(v, 0, 0), h: Onw.Told(g, l, cs, s, x0, u0, m, ks, hs, ys, n, j, z, w, t, last, vm, v)) -> Gc.And(S.Control.is(w, 0, 0), S.Placed(z)):
  (_, (((_, +pl), ((+sn, _), _)), _)) = h
  (Go.status(l, N.Prog.two(g), w, v, z0, sn), pl)

# the frame of the machine is above the bottom one
def placed(+two: Nat, +goes: Bool, +last: Bool, +q: Ck.Rule, +vs: Vs(), +z: S.Cpu, +w: Mm.Buffers, +ws: Vs(), +z1: S.Cpu, +u1: Mm.Buffers, +fr: Tr.From(two, vs, z), +run: Gt.Runs(Ma.Turn(), 0, 0, vs, w, ws, u1), +cy: S.Vars.cpu(ws, z1), +z0: S.Control.is(w, 0, 0), +q1: S.Control.is(u1, 0, 0), +pl: S.Placed(z), +lo: Yes(Ls.Touches.may(Gr.U(two), Be.Touched(vs, w))), st: Lss.Step.says(Tr.Act.turn{}, False{}, goes, last, q, two, z, w, z1, u1)) -> S.Placed(z1):
  (_, (+cz, _)) = fr
  (+sa, _) = st
  Sot.placed(z1, z, 0, goes, vs, ws, Me.Read(u1, 0, 3), Me.Read(u1, 0, 5), cz, cy, pl, (%q1 : Yes(Lss.Status.of(_, goes, Rhu.Asks.of(_, Some{Lss.Cpu.fp(z1)}, Me.Read(u1, 0, 3), Me.Read(u1, 0, 5)))); sa), (%q1 : Las.Alt(Yes(Mst.Nope(_)), {Mst.At(ws, Ma.Fp()) == Mst.At(vs, Ma.Fp()) : Maybe<&2, U32>}); Msf.stays(Gr.U(two), vs, w, ws, u1, z0, lo, run)))

def made(+g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m1: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ms: N.Halfs(), +last: Bool, +z: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +own: Maybe<&2, S.Own>, +es: Es(), +ns: List<&2, S.Noted>, +x0: S.Cpu, +u0: Mm.Buffers, +m0: Os.Words(), +hs: N.Halfs(), +j: Nat, +more: Vs(), +bs: Mm.Buffers, +start: U32, +size: Nat, +wd: U32, +me: U32, +ws: Vs(), +u1: Mm.Buffers, +z1: S.Cpu, +goes: Bool, +sd: Gc.And(Sr.Stand(Hs.Word.count(), g, x, l, cs, m1, ks, s, p), Ct.Near(s, p)),
  +sz: {W.Size(v, 0) == W.Size(w, 0) : Maybe<&2, U32>}, +mi: Itn.Mine(l, vm, more, v, Gr.U(l), bs, start, size, wd, me), +fm: Gt.Full(vm), +tm: Wm.Two.is(vm, Gr.U(N.Prog.two(g))), +z0: S.Control.is(v, 0, 0), +q1: S.Control.is(u1, 0, 0), +re: N.Rests(g, z1, u1), +fr: Tr.From(N.Prog.two(g), vs, z), +tu: N.Turned(N.Prog.two(g), vs, w, ws, u1), +cy: S.Vars.cpu(ws, z1), +says: Lss.Step.says(Tr.Act.turn{}, False{}, goes, last, Kr.Rule(Hs.Word.count(), x, p), N.Prog.two(g), z, w, z1, u1),
  hm: Gc.And(Mr.More(l, N.Prog.two(g), Kr.Rule(Hs.Word.count(), x, p), On.Notes(ms, N.Task.count(own, es, ns), s), vs, w, ws, u1), Left(l, s, w, u1)), ed: Sy.Ends(l, w, u1), +pa: Parked(l, own, more), +on: Ah.Goes.on(g, l, own, es, cs, s, Ah.At{x0, u0, m0, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}, vm, v), stop: Ah.Stops(N.Prog.two(g), x0, u0)) -> Ah.Went(g, l, own, es, cs, s, Ah.At{x0, u0, m0, ks, hs, ns, ms}, j, vm, more, v):
  (+st, +ne) = sd
  (+mr, (+co, +kk)) = hm
  +two = N.Prog.two(g)
  +cn = N.Task.count(own, es, ns)
  +ru = Kr.Rule(Hs.Word.count(), x, p)
  +to = {Onw.open(g, l, own, es, cs, s, Ah.At{x0, u0, m0, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}, vm, v, on) : Onw.Told(g, l, cs, s, x0, u0, m0, ks, hs, ms, cn, j, z, w, t, last, vm, v)}
  +rn = {Onw.run.of(g, vs, w, ws, u1, tu) : Gt.Runs(Ma.Turn(), 0, 0, vs, w, ws, u1)}
  +sa = {Itn.says(goes, last, ru, two, z, w, z1, u1, vs, ws, fr, rn, says) : Itn.Says(two, last, ru, Be.Touched(vs, w))}
  +lo = {Itn.low.of(two, last, ru, Be.Touched(vs, w), sa) : Yes(Ls.Touches.may(Gr.U(two), Be.Touched(vs, w)))}
  +sp = {status(g, l, cs, s, x0, u0, m0, ks, hs, ms, cn, j, z, w, t, last, vm, v, z0, to) : Gc.And(S.Control.is(w, 0, 0), S.Placed(z))}
  Itn.turn(Hs.Word.count(), g, x, l, cs, m1, ks, s, p, ms, cn, last, z, vs, vm, w, t, v, own, es, ns, x0, u0, m0, hs, j, Gr.U(l), more, bs, start, size, wd, me, ws, u1, z1, {==},
    Itn.facts(Hs.Word.count(), g, x, l, cs, m1, ks, s, p, ms, cn, last, z, vs, vm, w, t, v, x0, u0, m0, hs, j, ws, u1, sz, st, sa, mr, fr, fm, tm, to), mr, mi,
    (((tu, cy), (placed(two, goes, last, ru, vs, z, w, ws, z1, u1, fr, rn, cy, K.p2.fst(S.Control.is(w, 0, 0), S.Placed(z), sp), q1, K.p2.snd(S.Control.is(w, 0, 0), S.Placed(z), sp), lo, says), re)), ((z0, q1), (((ne, kk), lo), lent(l, own, s, p, more, w, u1, ne, co, pa)))), on, stop, ed)

# The law
# -------

def went(+h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: Ist.Ts(), +ys: Ist.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +pg: Nat, +d: Mt.Pose, +p: Bl.Where, +n: Nat, +goes: Bool, +z1: S.Cpu, +u1: Mm.Buffers, +gs: N.Halfs(), +x0: S.Cpu, +u0: Mm.Buffers, +m: Os.Words(), +ks: Os.Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ms: N.Halfs(), +vs: Vs(), +ws: Vs(), +la: Lane(h, x, vm, more), +sd: Gc.And(Sr.Stand(Hs.Word.count(), Ist.Prog(I.Tn(h)), Go.Fx(h, pg), L.Here.l(h), cs, Bh.Mem(L.Here.l(h), m), ks, s, p), Ct.Near(s, p)), +sr: Ah.Start.is(Ist.Prog(I.Tn(h)), L.Here.l(h), own, c, es, k, cs, s, Ah.At{x0, u0, m, ks, hs, ns, ms}), +on: Ah.Goes.on(Ist.Prog(I.Tn(h)), L.Here.l(h), own, es, cs, s, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}, vm, Bg.V0(h, x)),
  +fr: Tr.From(Go.Two(h), vs, z), +tu: N.Turned(Go.Two(h), vs, w, ws, u1), +cy: S.Vars.cpu(ws, z1), +says: Lss.Step.says(Tr.Act.turn{}, False{}, goes, last, Kr.Rule(Hs.Word.count(), Go.Fx(h, pg), p), Go.Two(h), z, w, z1, u1), si: Gc.And(S.Control.is(u1, 0, 0), N.Rests(Ist.Prog(I.Tn(h)), z1, u1)),
  hm: Gc.And(Mr.More(L.Here.l(h), Go.Two(h), Kr.Rule(Hs.Word.count(), Go.Fx(h, pg), p), On.Notes(ms, N.Task.count(own, es, ns), s), vs, w, ws, u1), Left(L.Here.l(h), s, w, u1)) & Sy.Ends(L.Here.l(h), w, u1), +pa: Parked(L.Here.l(h), own, more), stop: Ah.Stops(Go.Two(h), x0, u0)) -> Ah.Went(Ist.Prog(I.Tn(h)), L.Here.l(h), own, es, cs, s, Ah.At{x0, u0, m, ks, hs, ns, ms}, j, vm, more, Bg.V0(h, x)):
  (+mi, ((+fm, +tm), (+z0, +sv))) = la
  (+q1, +re) = si
  (mr, ed) = hm
  +g = Ist.Prog(I.Tn(h))
  +l = L.Here.l(h)
  +v = {Bg.V0(h, x) : Mm.Buffers}
  made(g, Go.Fx(h, pg), l, cs, Bh.Mem(l, m), ks, s, p, ms, last, z, vs, vm, w, t, v, own, es, ns, x0, u0, m, hs, j, more, C.St.bs(x), Ko.Start(l, Go.Two(h)), Ko.Size(Go.Two(h)), Gr.U(Lms.Turn.w(I.Tn(h))), Gr.U(l), ws, u1, z1, goes, sd,
    start.size(g, l, cs, s, x0, u0, m, ks, hs, ms, N.Task.count(own, es, ns), j, z, w, t, last, vm, v, c, k, sv, Onw.open(g, l, own, es, cs, s, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}, vm, v, on), Bst.called(g, l, own, c, es, k, cs, s, x0, u0, m, ks, hs, ns, ms, sr)),
    mi, fm, tm, z0, q1, re, fr, tu, cy, says, mr, ed, pa, on, stop)

def stay.known(+q: L.Deed, +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: Ist.Ts(), +ys: Ist.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, +at: Ah.At, +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +pg: Nat, +d: Mt.Pose, +p: Bl.Where, +n: Nat, +goes: Bool, +z1: S.Cpu, +u1: Mm.Buffers, +gs: N.Halfs(), +mu: Mu.Mute(q), to: Go.Told(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, Ah.Now{j, z, w, t, last})) -> Gc.And(Lane(h, x, vm, more), Gc.And(Gc.Le(1n+L.Here.l(h), 64n), Re.Room(Go.Two(h)))):
  match to:
    case Tuple{Tuple{Tuple{Tuple{Tuple{_, Tuple{_, +dq}}, _}, Tuple{+cu, _}}, Tuple{Tuple{Tuple{Tuple{+hl, +ro}, _}, _}, Tuple{+la, _}}}, _}:
      (lane(h, x, u, q, vm, more, mu, hl, dq, cu, la), (hl, ro))

def space.of(+q: L.Deed, +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: Ist.Ts(), +ys: Ist.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, kn: Go.Known(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s)) -> Ah.Space.is(L.Here.l(h), cs, s):
  ((_, (_, b)), _) = kn
  b

def stay.at(+q: L.Deed, +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: Ist.Ts(), +ys: Ist.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, +at: Ah.At, +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +pg: Nat, +d: Mt.Pose, +p: Bl.Where, +n: Nat, +goes: Bool, +z1: S.Cpu, +u1: Mm.Buffers, +gs: N.Halfs(), +mu: Mu.Mute(q), rules: More.law(q) & Ends.law(q), +pa: Parked(L.Here.l(h), own, more), +to: Go.Told(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, Ah.Now{j, z, w, t, last}), +lo: Nxm.Low(own, es, Bl.Call.below(c)), +pc: Go.Past.call(h, own, c, es, s, k, at, Ah.Now{j, z, w, t, last}, pg, d, p, n), +mk: Cas.Made(goes, last, Kr.Rule(Hs.Word.count(), Go.Fx(h, pg), p), Ist.Prog(I.Tn(h)), z, w, z1, u1, gs), +si: Cas.Site.is(Cas.Site.stay{}, goes, Ist.Prog(I.Tn(h)), Go.Fx(h, pg), L.Here.l(h), d, S.Cells.with(Go.Cells.of(L.Here.l(h), s, at), Mt.Pose.mem(d)), z, w, z1, u1)) -> Ah.Went(Ist.Prog(I.Tn(h)), L.Here.l(h), own, es, cs, s, at, j, vm, more, Bg.V0(h, x)):
  match h at rules to pc mk si:
    case L.Here{N.Turn{+g0, +fq0, +sp0, +r0, +e0, +wd0}, +d0, +l0, +w0, +most0, +b0, +j0, +bs0} Ah.At{+x0, +u0, +m, +ks, +hs, +ns, +ms} Tuple{mr, en} Tuple{+kn, Tuple{Tuple{+sr, +ci}, Tuple{+on, +wo}}} +pc Tuple{Tuple{+vs, Tuple{+ws, Tuple{+fr, Tuple{+tu, Tuple{+cy, +eg}}}}}, +says} +si:
      +h = {L.Here{N.Turn{g0, fq0, sp0, r0, e0, wd0}, d0, l0, w0, most0, b0, j0, bs0} : L.Here}
      +at = {Ah.At{x0, u0, m, ks, hs, ns, ms} : Ah.At}
      +to = {(kn, ((sr, ci), (on, wo))) : Go.Told(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, Ah.Now{j, z, w, t, last})}
      +mk = {((vs, (ws, (fr, (tu, (cy, eg))))), says) : Cas.Made(goes, last, Kr.Rule(Hs.Word.count(), Go.Fx(h, pg), p), Ist.Prog(I.Tn(h)), z, w, z1, u1, gs)}
      +kw = {stay.known(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, j, z, w, t, last, pg, d, p, n, goes, z1, u1, gs, mu, to) : Gc.And(Lane(h, x, vm, more), Gc.And(Gc.Le(1n+L.Here.l(h), 64n), Re.Room(Go.Two(h))))}
      +kx = {K.p2.snd(Lane(h, x, vm, more), Gc.And(Gc.Le(1n+L.Here.l(h), 64n), Re.Room(Go.Two(h))), kw) : Gc.And(Gc.Le(1n+L.Here.l(h), 64n), Re.Room(Go.Two(h)))}
      went(h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, j, z, w, t, last, pg, d, p, n, goes, z1, u1, gs, x0, u0, m, ks, hs, ns, ms, vs, ws, K.p2.fst(Lane(h, x, vm, more), Gc.And(Gc.Le(1n+L.Here.l(h), 64n), Re.Room(Go.Two(h))), kw),
        Sta.stood(h, own, c, es, cs, s, k, at, Ah.Now{j, z, w, t, last}, pg, d, p, n, space.of(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, kn), K.p2.fst(Gc.Le(1n+L.Here.l(h), 64n), Re.Room(Go.Two(h)), kx), K.p2.snd(Gc.Le(1n+L.Here.l(h), 64n), Re.Room(Go.Two(h)), kx), pc),
        sr, on, fr, tu, cy, says, si, mr(h)(x)(u)(a)(i)(cs)(xs)(ys)(own)(c)(es)(vm)(more)(s)(k)(at)(j)(z)(w)(t)(last)(pg)(d)(p)(n)(goes)(z1)(u1)(gs)(to)(lo)(pc)(mk)(si)(vs)(ws)(fr)(tu)(cy), pa, en(h)(x)(u)(a)(i)(cs)(xs)(ys)(own)(c)(es)(vm)(more)(s)(k)(at)(j)(z)(w)(t)(last)(pg)(d)(p)(n)(goes)(z1)(u1)(gs)(to)(lo)(pc)(mk)(si))

def stay.out(+q: L.Deed, +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: Ist.Ts(), +ys: Ist.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, +at: Ah.At, +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +pg: Nat, +d: Mt.Pose, +p: Bl.Where, +n: Nat, +goes: Bool, +z1: S.Cpu, +u1: Mm.Buffers, +gs: N.Halfs(), +mu: Mu.Mute(q), rules: More.law(q) & Ends.law(q), me: N.Means(I.Tn(h), a) & Parked(L.Here.l(h), own, more), +to: Go.Told(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, Ah.Now{j, z, w, t, last}), +lo: Nxm.Low(own, es, Bl.Call.below(c)), +pc: Go.Past.call(h, own, c, es, s, k, at, Ah.Now{j, z, w, t, last}, pg, d, p, n), +mk: Cas.Made(goes, last, Kr.Rule(Hs.Word.count(), Go.Fx(h, pg), p), Ist.Prog(I.Tn(h)), z, w, z1, u1, gs), +si: Cas.Site.is(Cas.Site.stay{}, goes, Ist.Prog(I.Tn(h)), Go.Fx(h, pg), L.Here.l(h), d, S.Cells.with(Go.Cells.of(L.Here.l(h), s, at), Mt.Pose.mem(d)), z, w, z1, u1)) -> Go.Ends(h, x, u, a, cs, own, es, vm, more, s, at, Ah.Now{j, z, w, t, last}):
  match h me to lo pc mk si:
    case L.Here{N.Turn{+g0, +fq0, +sp0, +r0, +e0, +wd0}, +d0, +l0, +w0, +most0, +b0, +j0, +bs0} Tuple{me1, +pa} +to +lo +pc +mk +si:
      +h = {L.Here{N.Turn{g0, fq0, sp0, r0, e0, wd0}, d0, l0, w0, most0, b0, j0, bs0} : L.Here}
      Inl{(me1, stay.at(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, j, z, w, t, last, pg, d, p, n, goes, z1, u1, gs, mu, rules, pa, to, lo, pc, mk, si))}

def known.of(+q: L.Deed, +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: Ist.Ts(), +ys: Ist.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, +at: Ah.At, +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +pg: Nat, +d: Mt.Pose, +p: Bl.Where, +n: Nat, +goes: Bool, +z1: S.Cpu, +u1: Mm.Buffers, +gs: N.Halfs(), to: Go.Told(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, Ah.Now{j, z, w, t, last})) -> Go.Known(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s):
  (a1, _) = to
  a1

# LEMMA. Site.law of ./lanes_inside_case.bend for the place in the call, for the kinds whose pass is one turn of the machine (Mute of ./lanes_inside_mute.bend)
def stay(+q: L.Deed, +mu: Mu.Mute(q), rules: Rules(q)) -> Cas.Site.law(Cas.Site.stay{}, q):
  (mr, (en, pk)) = rules
  +h => +x => +u => +a => +i => +cs => +xs => +ys => +own => +c => +es => +vm => +more => +s => +k => +at => +j => +z => +w => +t => +last => +pg => +d => +p => +n => +goes => +z1 => +u1 => +gs => right => me => +to => +lo => +pc => +mk => +si =>
    stay.out(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, j, z, w, t, last, pg, d, p, n, goes, z1, u1, gs, mu, (mr, en), pk(h)(x)(u)(a)(i)(cs)(xs)(ys)(own)(c)(es)(vm)(more)(s)(me)(known.of(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, j, z, w, t, last, pg, d, p, n, goes, z1, u1, gs, to)), to, lo, pc, mk, si)
