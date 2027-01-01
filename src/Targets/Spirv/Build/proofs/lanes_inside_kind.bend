# The lane of a turn that goes, of any kind
# ==========================================
#
# LEMMA lane: what ./lanes_inside_quit.bend asks of the lane, for a kind that does not fail (./lanes_inside_stay.bend has it for a kind that is mute). LEMMA alike: the code and the control of the walk are those of the lane.
# LEMMA at.mark: where the walk has a mark, the kind is bulk.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_own_rule.bend as Os
import ./lanes_track.bend as Tr
import ./lanes_walk_more.bend as Wm
import ./lanes_inside_ahead.bend as Ah
import ./lanes_lane.bend as L
import ./lanes_known_on.bend as Ko
import ./lanes_inside_goes.bend as Go
import ./lanes_inside_law.bend as I
import ./lanes_inside_step.bend as Ist
import ./lanes_behind_ground.bend as Bg
import ./lanes_inside_onward.bend as Onw
import ./lanes_inside_run.bend as Rui
import ./lanes_quits_saves.bend as Qs
import ./lanes_says.bend as Lss
import ./lanes_main.bend as Lms
import ./lanes_inside_stay.bend as Is2
import ./lanes_inside_quit.bend as Qi
import ./lanes_inside_marks.bend as Mk
import ./lanes_inside_marked.bend as Md
import ./lanes_next_joined.bend as Jo
import ./lanes_walk_turn.bend as Wk
import ./lanes_scan_view.bend as Sv
import ./lanes_own_view.bend as O

def Vs() -> Data:
  List<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

def Mu32() -> Data:
  Maybe<&2, U32>

# The lane
# --------

# for the numbers of the lane. q: the kind of its pass
def Own(+l: Nat, +two: Nat, +wd: Nat, +q: L.Deed, +vm: Vs(), +more: Vs(), +bs: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Qi.Lane(vm, more, v, bs, Ko.Start(l, two), Ko.Size(two), Gr.U(wd), Gr.U(l)), {L.Deed.of(Gr.U(l), Me.St{Gt.Lane.vars(vm, more), bs}) == q : L.Deed}), Gc.And(Gt.Full(vm), Wm.Two.is(vm, Gr.U(two))))

def own.of(+l: Nat, +two: Nat, +wd: Nat, +q: L.Deed, +vm: Vs(), +more: Vs(), +bs: Mm.Buffers, +v: Mm.Buffers, +f: Gt.Full(vm), h: Is2.Has(l, two, wd, q, bs, v, Gt.Lane.vars(vm, more))) -> Own(l, two, wd, q, vm, more, bs, v):
  ((+ha, +se), ((+ln, +tw), +dq)) = h
  ((((se, ln), (f, Rui.mine(vm, more, f, l, two, wd, bs, ha))), dq), (f, Is2.two.vm(vm, more, Gr.U(two), bs, f, tw)))

def own.cut(+l: Nat, +two: Nat, +wd: Nat, +q: L.Deed, +vs: Vs(), +vm: Vs(), +more: Vs(), +bs: Mm.Buffers, +v: Mm.Buffers, cu: Ah.Cut(vs, vm, more), +h: Is2.Has(l, two, wd, q, bs, v, vs)) -> Own(l, two, wd, q, vm, more, bs, v):
  (+ev, +f) = cu
  own.of(l, two, wd, q, vm, more, bs, v, f, (%ev : Is2.Has(l, two, wd, q, bs, v, _); h))

def Lane(+h: L.Here, +x: Me.St, +q: L.Deed, +vm: Vs(), +more: Vs()) -> Data:
  Gc.And(Own(L.Here.l(h), Go.Two(h), Lms.Turn.w(I.Tn(h)), q, vm, more, C.St.bs(x), Bg.V0(h, x)), Gc.And(S.Control.is(Bg.V0(h, x), 0, 0), {W.Size(Bg.V0(h, x), 0) == Some{Gr.U(Ko.Size(Go.Two(h)))} : Maybe<&2, U32>}))

def lane.of(h: L.Here, x: Me.St, +u: Me.St, +q: L.Deed, +vm: Vs(), +more: Vs(), +dq: {L.Deed.of(L.Here.n(h), x) == q : L.Deed}, +cu: Ah.Cut(C.St.vs(x), vm, more), +la: Bg.Lane(h, x, u)) -> Lane(h, x, q, vm, more):
  match h x dq cu la:
    case L.Here{N.Turn{+g, +fq, +sp, +r, +e, +wd}, +d, +l, +w0, +most, +b, +j0, +b0} Me.St{+vs, +bs} +dq +cu Tuple{Tuple{_, +ln}, Tuple{+iv, Tuple{+wk, _}}}:
      +h = {L.Here{N.Turn{g, fq, sp, r, e, wd}, d, l, w0, most, b, j0, b0} : L.Here}
      +two = N.Prog.two(g)
      +v = Qs.At(l, two, bs)
      (own.cut(l, two, wd, q, vs, vm, more, bs, v, cu, ((Rui.has(h, Me.St{vs, bs}, two, bs, C.St.bs(u), wk, iv), Rui.sees(l, two, vs, bs, v, C.St.bs(u), iv)), ((ln, Is2.two.has(l, two, vs, bs, v, C.St.bs(u), iv)), dq))),
        (Go.control(l, two, vs, bs, v, C.St.bs(u), iv), Is2.size.has(l, two, vs, bs, v, C.St.bs(u), iv)))

# LEMMA
def lane(+q: L.Deed, +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: Ist.Ts(), +ys: Ist.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, +at: Ah.At, +now: Ah.Now, to: Go.Told(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, now)) -> Gc.And(Lane(h, x, q, vm, more), Gc.Le(1n+L.Here.l(h), 64n)):
  match to:
    case Tuple{Tuple{Tuple{Tuple{Tuple{_, Tuple{_, +dq}}, _}, Tuple{+cu, _}}, Tuple{Tuple{Tuple{Tuple{+hl, _}, _}, _}, Tuple{+la, _}}}, _}:
      (lane.of(h, x, u, q, vm, more, dq, cu, la), hl)

# LEMMA. The kind does not fail
def goes.of(q: L.Deed, h: {I.Among(q) == True{} : Bool}) -> Qi.Goes(q):
  match q h:
    case L.Deed.plain{} _:
      {==}
    case L.Deed.arrays{} _:
      {==}
    case L.Deed.bulk{} _:
      {==}
    case L.Deed.pushes{} _:
      {==}
    case L.Deed.inner{} _:
      {==}
    case L.Deed.fails{} h:
      K.ff(Qi.Goes(L.Deed.fails{}), h)
    case L.Deed.asks{} h:
      K.ff(Qi.Goes(L.Deed.asks{}), h)
    case L.Deed.again{} h:
      K.ff(Qi.Goes(L.Deed.again{}), h)
    case L.Deed.returns{} h:
      K.ff(Qi.Goes(L.Deed.returns{}), h)
    case L.Deed.collected{} h:
      K.ff(Qi.Goes(L.Deed.collected{}), h)
    case L.Deed.last{} h:
      K.ff(Qi.Goes(L.Deed.last{}), h)
    case L.Deed.calls{} h:
      K.ff(Qi.Goes(L.Deed.calls{}), h)
    case L.Deed.notes{} h:
      K.ff(Qi.Goes(L.Deed.notes{}), h)
    case L.Deed.skips{} h:
      K.ff(Qi.Goes(L.Deed.skips{}), h)
    case L.Deed.joins{} h:
      K.ff(Qi.Goes(L.Deed.joins{}), h)
    case L.Deed.says{} h:
      K.ff(Qi.Goes(L.Deed.says{}), h)
    case L.Deed.adopts{} h:
      K.ff(Qi.Goes(L.Deed.adopts{}), h)
    case L.Deed.pops{} h:
      K.ff(Qi.Goes(L.Deed.pops{}), h)
    case L.Deed.gets{} h:
      K.ff(Qi.Goes(L.Deed.gets{}), h)
    case L.Deed.leaves{} h:
      K.ff(Qi.Goes(L.Deed.leaves{}), h)
    case L.Deed.parks{} h:
      K.ff(Qi.Goes(L.Deed.parks{}), h)
    case L.Deed.beside{} h:
      K.ff(Qi.Goes(L.Deed.beside{}), h)
    case L.Deed.learns{} h:
      K.ff(Qi.Goes(L.Deed.learns{}), h)
    case L.Deed.lates{} h:
      K.ff(Qi.Goes(L.Deed.lates{}), h)
    case L.Deed.halts{} h:
      K.ff(Qi.Goes(L.Deed.halts{}), h)
    case L.Deed.wants{} h:
      K.ff(Qi.Goes(L.Deed.wants{}), h)
    case L.Deed.shows{} h:
      K.ff(Qi.Goes(L.Deed.shows{}), h)

def among(+q: L.Deed, +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: Ist.Ts(), +ys: Ist.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, +at: Ah.At, +now: Ah.Now, to: Go.Told(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, now)) -> {I.Among(q) == True{} : Bool}:
  match to:
    case Tuple{Tuple{Tuple{Tuple{Tuple{Tuple{+am, _}, _}, _}, _}, _}, _}:
      am

# The walk and the lane
# ---------------------

def read.same(+w: Mm.Buffers, +t: Mm.Buffers, +i: U32, +e: {Mm.Buffers.at(t, 0) == Mm.Buffers.at(w, 0) : Maybe<&2, Mm.Buffer>}) -> {Me.Read(t, 0, i) == Me.Read(w, 0, i) : Mu32()}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Mu32(), m => Md.read(m, i), Mm.Buffers.at(t, 0), Mm.Buffers.at(w, 0), e)

def both.on(n: Nat, +i: Nat, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +e: {Mm.Buffers.at(t, 0) == Mm.Buffers.at(w, 0) : Maybe<&2, Mm.Buffer>}, h: S.Words.both(n, t, 0, i, v, 0, i)) -> S.Words.both(n, w, 0, i, v, 0, i):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{+a, +q}:
      (Equal.trans(Mu32(), Me.Read(w, 0, Gr.U(Nat.add(i, p))), Me.Read(t, 0, Gr.U(Nat.add(i, p))), Me.Read(v, 0, Gr.U(Nat.add(i, p))), Equal.sym(Mu32(), Me.Read(t, 0, Gr.U(Nat.add(i, p))), Me.Read(w, 0, Gr.U(Nat.add(i, p))), read.same(w, t, Gr.U(Nat.add(i, p)), e)), a), both.on(p, i, w, t, v, e, q))

def noted(+b: U32, +ys: N.Halfs(), +n: Nat, +s: S.Space, +w: Mm.Buffers, +t: Mm.Buffers, +nb: {U32.is_eq(b, 1) == False{} : Bool}, h: Hp.Ex(O.Ps(), ps => Gc.And(Wk.Kept(ys, n, s, ps), {O.Puts(ps, w) == Some{t} : O.Ms()}))) -> {Mm.Buffers.at(t, b) == Mm.Buffers.at(w, b) : Maybe<&2, Mm.Buffer>}:
  match h:
    case Tuple{+ps, Tuple{+k, +e}}:
      Jo.puts(ps, w, t, b, nb, e, Jo.ones.kept(ys, n, s, ps, k))

# LEMMA
def alike(+g: N.Prog, +l: Nat, +cs: S.Cells, +s: S.Space, +x0: S.Cpu, +u0: Mm.Buffers, +m: Os.Words(), +ks: Os.Spots(), +hs: N.Halfs(), +ys: N.Halfs(), +n: Nat, +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +vm: Vs(), +v: Mm.Buffers, h: Onw.Told(g, l, cs, s, x0, u0, m, ks, hs, ys, n, j, z, w, t, last, vm, v)) -> Gc.And(S.Vars.cpu(vm, z), Md.Alike(N.Prog.two(g), w, v)):
  match h:
    case Tuple{_, Tuple{Tuple{Tuple{+c, _}, _}, Tuple{+kp, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+e, +cw}}}}}, _}}}}:
      +pu = Wk.kept.to(ys, n, s, w, t, kp)
      (c, (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(w, 3), Mm.Buffers.at(t, 3), Mm.Buffers.at(v, 3), Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(t, 3), Mm.Buffers.at(w, 3), noted(3, ys, n, s, w, t, {==}, pu)), e), both.on(Sv.Room(N.Prog.two(g)), 16n, w, t, v, noted(0, ys, n, s, w, t, {==}, pu), cw)))

# A mark
# ------

# what the walk shows there: Next.Bulk of ./lanes_next_turn.bend, and the instruction
def Mark(+two: Nat, now: Ah.Now) -> Data:
  match now:
    case Ah.Now{_, +z, +w, _, _}:
      Gc.And(Lss.Step.cells(two, z, w), Hp.Ex(S.Cpu, d3 => Hp.Ex(Mm.Buffers, w3 => Hp.Ex(S.Cpu, z1 => Hp.Ex(Mm.Buffers, u1 => Hp.Ex(N.Halfs(), gs => Tr.Step(Tr.Act.bulk{d3, w3}, two, z, w, z1, u1, gs)))))))

def marked(+two: Nat, +z: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +j: Nat, +last: Bool, +v: Mm.Buffers, +vm: Vs(), +fm: Gt.Full(vm), +tm: Wm.Two.is(vm, Gr.U(two)), +c: S.Vars.cpu(vm, z), +al: Md.Alike(two, w, v), h: Mark(two, Ah.Now{j, z, w, t, last})) -> Md.Marked(vm, v):
  match h:
    case Tuple{+ce, Tuple{+d3, Tuple{+w3, Tuple{+z1, Tuple{+u1, Tuple{+gs, +st}}}}}}:
      Md.head(two, z, w, v, vm, d3, w3, z1, u1, gs, (fm, (c, tm)), al, ce, st)

def kind(+l: Nat, +two: Nat, +wd: Nat, +q: L.Deed, +vm: Vs(), +more: Vs(), +bs: Mm.Buffers, +v: Mm.Buffers, +go: Qi.Goes(q), +la: Qi.Lane(vm, more, v, bs, Ko.Start(l, two), Ko.Size(two), Gr.U(wd), Gr.U(l)), +dq: {L.Deed.of(Gr.U(l), Me.St{Gt.Lane.vars(vm, more), bs}) == q : L.Deed}, m: Md.Marked(vm, v)) -> {q == L.Deed.bulk{} : L.Deed}:
  match m:
    case Tuple{+us, Tuple{+y, Tuple{+r, Tuple{+a, +f}}}}:
      %dq : {_ == L.Deed.bulk{} : L.Deed}
      Mk.bulk(Gr.U(l), vm, more, v, bs, Ko.Start(l, two), Ko.Size(two), Gr.U(wd), Gr.U(l), us, y, la, r, a, f, (%Equal.sym(L.Deed, L.Deed.of(Gr.U(l), Me.St{Gt.Lane.vars(vm, more), bs}), q, dq) : Qi.Goes(_); go))

def at.both(+g: N.Prog, +l: Nat, +wd: Nat, +q: L.Deed, +bs: Mm.Buffers, +cs: S.Cells, +s: S.Space, +own: Maybe<&2, S.Own>, +es: Es(), +vm: Vs(), +more: Vs(), +v: Mm.Buffers, at: Ah.At, now: Ah.Now, +go: Qi.Goes(q), +ow: Own(l, N.Prog.two(g), wd, q, vm, more, bs, v), +on: Ah.Goes.on(g, l, own, es, cs, s, at, now, vm, v), +mk: Mark(N.Prog.two(g), now)) -> {q == L.Deed.bulk{} : L.Deed}:
  match at now ow on mk:
    case Ah.At{+x0, +u0, +m, +ks, +hs, +ns, +ms} Ah.Now{+j, +z, +w, +t, +last} Tuple{Tuple{+la, +dq}, Tuple{+fm, +tm}} +on +mk:
      +al = {alike(g, l, cs, s, x0, u0, m, ks, hs, ms, N.Task.count(own, es, ns), j, z, w, t, last, vm, v, Onw.open(g, l, own, es, cs, s, Ah.At{x0, u0, m, ks, hs, ns, ms}, Ah.Now{j, z, w, t, last}, vm, v, on)) : Gc.And(S.Vars.cpu(vm, z), Md.Alike(N.Prog.two(g), w, v))}
      kind(l, N.Prog.two(g), wd, q, vm, more, bs, v, go, la, dq, marked(N.Prog.two(g), z, w, t, j, last, v, vm, fm, tm, K.p2.fst(S.Vars.cpu(vm, z), Md.Alike(N.Prog.two(g), w, v), al), K.p2.snd(S.Vars.cpu(vm, z), Md.Alike(N.Prog.two(g), w, v), al), mk))

def owned(+h: L.Here, +x: Me.St, +q: L.Deed, +vm: Vs(), +more: Vs(), la: Gc.And(Lane(h, x, q, vm, more), Gc.Le(1n+L.Here.l(h), 64n))) -> Own(L.Here.l(h), Go.Two(h), Lms.Turn.w(I.Tn(h)), q, vm, more, C.St.bs(x), Bg.V0(h, x)):
  ((a, _), _) = la
  a

def goes.on(+q: L.Deed, h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: Ist.Ts(), +ys: Ist.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, +at: Ah.At, +now: Ah.Now, to: Go.Told(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, now)) -> Ah.Goes.on(Ist.Prog(I.Tn(h)), L.Here.l(h), own, es, cs, s, at, now, vm, Bg.V0(h, x)):
  match h to:
    case L.Here{N.Turn{_, _, _, _, _, _}, _, _, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{+on, _}}}:
      on

# LEMMA
def at.mark(+q: L.Deed, +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: Ist.Ts(), +ys: Ist.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, +at: Ah.At, +now: Ah.Now, +to: Go.Told(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, now), +mk: Mark(Go.Two(h), now)) -> {q == L.Deed.bulk{} : L.Deed}:
  at.both(Ist.Prog(I.Tn(h)), L.Here.l(h), Lms.Turn.w(I.Tn(h)), q, C.St.bs(x), cs, s, own, es, vm, more, Bg.V0(h, x), at, now, goes.of(q, among(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, now, to)),
    owned(h, x, q, vm, more, lane(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, now, to)), goes.on(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, now, to), mk)
