import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/rule.bend as Qr
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/turns.bend as Tu
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_track.bend as Tr
import ./lanes_follow.bend as F
import ./lanes_follow_swells.bend as Sw
import ./lanes_follow_paged.bend as Pd
import ./lanes_follow_way.bend as Fw
import ./lanes_follow_law.bend as Fl
import ./lanes_follow_start.bend as Fs
import ./lanes_follow_cut.bend as Cu

# Follow.cut.law
# ==============
#
# The induction of ./lanes_follow_way.bend, where the model goes j steps, and not k and more. The proofs are those of that file

# j steps are in the way, or go on behind it
def Far(+gr: Bool, +k: Nat, +j: Nat, +a: Md.Cfg, +two: Nat, +most: U32, +waits: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers) -> Data:
  Gc.Alt(Cu.Cuts.at(j, a, two, most, waits, as, d, v), Hp.Ex(Nat, i => Gc.And({j == Nat.add(k, 1n+i) : Nat}, Fw.Goes(gr, k, 1n+i, a, two, most, waits, as, d, v, d2, w))))

def cut.nil(+gr: Bool, +k: Nat, +c: Md.Cfg, +two: Nat, +most: U32, +waits: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +me: F.Meets(two, most, waits, c, d, v)) -> Cu.Cuts.at(0n, c, two, most, waits, as, d, v):
  (Nil{}, (as, (waits, (d, (v, (({==}, {==}), (Unit{}, (me, ({==}, ({==}, ({==}, {==})))))))))))

def split(+gr: Bool, +k: Nat, j: Nat, +c: Md.Cfg, +two: Nat, +most: U32, +waits: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +me: F.Meets(two, most, waits, c, d, v), +q: Qr.Rule, ok: Fw.Good(Qr.Steps(q, j, c, most)),
  f: @+j2: Nat -> Fw.Good(Qr.Steps(q, 1n+j2, c, most)) -> Far(gr, k, 1n+j2, c, two, most, waits, as, d, v, d2, w)) -> Far(gr, k, j, c, two, most, waits, as, d, v, d2, w):
  match j ok:
    case 0n _:
      Inl{cut.nil(gr, k, c, two, most, waits, as, d, v, d2, w, me)}
    case 1n+j2 o:
      f(j2)(o)

def step.far(+gr: Bool, +k: Nat, +j: Nat, +c: Md.Cfg, +c2: Md.Cfg, +two: Nat, +most: U32, +waits: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, e: {Mk.Step(c, most) == c2 : Md.Cfg}, h: Far(gr, k, j, c2, two, most, waits, as, d, v, d2, w)) -> Far(gr, k, j, Mk.Step(c, most), two, most, waits, as, d, v, d2, w):
  %Equal.sym(Md.Cfg, Mk.Step(c, most), c2, e) : Far(gr, k, j, _, two, most, waits, as, d, v, d2, w)
  h

def far.act(+gr: Bool, +s: F.Side, +x: Tr.Act, +k: Nat, +j: Nat, +c: Md.Cfg, +two: Nat, +most: U32, +waits: Bool, +wt: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +y: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers,
  la: @+ss: F.Sides() -> Fw.Acts.eq(F.Lane.acts(Con{s, ss}), Con{x, F.Lane.acts(ss)}), ls: @+ss: F.Sides() -> {F.Model.steps(Con{s, ss}) == 1n+F.Model.steps(ss) : Nat}, so: @+ss: F.Sides() -> Cu.Solid(ss) -> Cu.Solid(Con{s, ss}),
  pa: @+ss: F.Sides() -> @+last: Bool -> @+c2: Md.Cfg -> @+d2: S.Cpu -> @+w: Mm.Buffers -> F.Par(ss, two, most, wt, last, Mk.Step(c, most), d1, y, c2, d2, w) -> F.Par(Con{s, ss}, two, most, waits, last, c, d, v, c2, d2, w),
  ho: @+bs: Tr.Acts() -> F.Hosted(bs, wt, most, two, d1, y) -> F.Hosted(Con{x, bs}, waits, most, two, d, v), h: Far(gr, k, j, Mk.Step(c, most), two, most, wt, as, d1, y, d2, w)) -> Far(gr, 1n+k, 1n+j, c, two, most, waits, Con{x, as}, d, v, d2, w):
  match h:
    case Inl{Tuple{+ss, Tuple{+as2, Tuple{+last, Tuple{+d3, Tuple{+u, Tuple{Tuple{+ea, +es}, Tuple{sl, pr}}}}}}}}:
      Inl{(Con{s, ss}, (as2, (last, (d3, (u, ((Equal.trans(Tr.Acts(), List.append(&2, Tr.Act, F.Lane.acts(Con{s, ss}), as2), Con{x, List.append(&2, Tr.Act, F.Lane.acts(ss), as2)}, Con{x, as}, Equal.cong(Tr.Acts(), Tr.Acts(), z => List.append(&2, Tr.Act, z, as2), F.Lane.acts(Con{s, ss}), Con{x, F.Lane.acts(ss)}, la(ss)), Equal.cong(Tr.Acts(), Tr.Acts(), z => Con{x, z}, List.append(&2, Tr.Act, F.Lane.acts(ss), as2), as, ea)),
        Equal.trans(Nat, F.Model.steps(Con{s, ss}), 1n+F.Model.steps(ss), 1n+j, ls(ss), Equal.cong(Nat, Nat, z => 1n+z, F.Model.steps(ss), j, es))), (so(ss)(sl), pa(ss)(last)(Mk.Steps(j, Mk.Step(c, most), most))(d3)(u)(pr))))))))}
    case Inr{Tuple{+i, Tuple{+e, g}}}:
      Inr{(i, (Equal.cong(Nat, Nat, z => 1n+z, j, Nat.add(k, 1n+i), e), Fw.push.act(gr, s, x, k, 1n+i, c, two, most, waits, wt, as, d, v, d1, y, d2, w, la, ls, +ss => +last => +c2 => p => pa(ss)(last)(c2)(d2)(w)(p), ho, g)))}

def far.end(+gr: Bool, +k: Nat, +j: Nat, +c: Md.Cfg, +two: Nat, +most: U32, +waits: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +me: F.Meets(two, most, waits, c, d, v), +ov: F.Over(c, 0), +wf: {waits == False{} : Bool}, h: Far(gr, k, j, Mk.Step(c, most), two, most, waits, as, d, v, d2, w)) -> Far(gr, 1n+k, 1n+j, c, two, most, waits, as, d, v, d2, w):
  match h:
    case Inl{Tuple{+ss, Tuple{+as2, Tuple{+last, Tuple{+d3, Tuple{+u, Tuple{Tuple{+ea, +es}, Tuple{sl, pr}}}}}}}}:
      Inl{(Con{F.Side.end{}, ss}, (as2, (last, (d3, (u, ((ea, Equal.cong(Nat, Nat, z => 1n+z, F.Model.steps(ss), j, es)), (sl, Sw.end(ss, two, most, waits, last, c, d, v, Mk.Steps(1n+j, c, most), d3, u, me, ov, wf, pr))))))))}
    case Inr{Tuple{+i, Tuple{+e, g}}}:
      Inr{(i, (Equal.cong(Nat, Nat, z => 1n+z, j, Nat.add(k, 1n+i), e), Fw.push.end(gr, k, 1n+i, c, two, most, waits, as, d, v, d2, w, me, ov, wf, g)))}

# a side of the host stands in front only when a step of the model comes behind it
def cut.rest(+ss: F.Sides(), +j: Nat, +c: Md.Cfg, +two: Nat, +most: U32, +waits: Bool, +as: Tr.Acts(), +as2: Tr.Acts(), +last: Bool, +d: S.Cpu, +v: Mm.Buffers, +y: Mm.Buffers, +d3: S.Cpu, +u: Mm.Buffers, +me: F.Meets(two, most, waits, c, d, v), +cl: S.Control.is(v, 0, 0), +bp: N.Break.puts(v, y, two),
  +ea: {List.append(&2, Tr.Act, F.Lane.acts(ss), as2) == as : Tr.Acts()}, +es: {F.Model.steps(ss) == j : Nat}, sl: Cu.Solid(ss), pr: F.Par(ss, two, most, waits, last, c, d, y, Mk.Steps(j, c, most), d3, u)) -> Cu.Cuts.at(j, c, two, most, waits, Con{Tr.Act.host{y}, as}, d, v):
  match ss ea es sl pr:
    case Nil{} _ ez _ _:
      (%ez : Cu.Cuts.at(_, c, two, most, waits, Con{Tr.Act.host{y}, as}, d, v); cut.nil(False{}, 0n, c, two, most, waits, Con{Tr.Act.host{y}, as}, d, v, d, v, me))
    case Con{+s, +r} ea1 es1 sl1 pr1:
      (Con{F.Side.rest{y}, Con{s, r}}, (as2, (last, (d3, (u, ((Equal.cong(Tr.Acts(), Tr.Acts(), z => Con{Tr.Act.host{y}, z}, List.append(&2, Tr.Act, F.Lane.acts(Con{s, r}), as2), as, ea1), es1), (sl1, (me, (cl, (bp, pr1))))))))))

def far.rest(+gr: Bool, +k: Nat, +j: Nat, +c: Md.Cfg, +two: Nat, +most: U32, +waits: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +y: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +me: F.Meets(two, most, waits, c, d, v), +cl: S.Control.is(v, 0, 0), +bp: N.Break.puts(v, y, two), +nx: N.Break.next(waits, v, y, waits),
  +an: F.Puts(Md.Has.host(most), most, v, y), h: Far(gr, k, j, c, two, most, waits, as, d, y, d2, w)) -> Far(gr, k, j, c, two, most, waits, Con{Tr.Act.host{y}, as}, d, v, d2, w):
  match h:
    case Inl{Tuple{+ss, Tuple{+as2, Tuple{+last, Tuple{+d3, Tuple{+u, Tuple{Tuple{+ea, +es}, Tuple{sl, pr}}}}}}}}:
      Inl{cut.rest(ss, j, c, two, most, waits, as, as2, last, d, v, y, d3, u, me, cl, bp, ea, es, sl, pr)}
    case Inr{Tuple{+i, Tuple{+e, g}}}:
      Inr{(i, (e, Fw.push.rest(gr, k, 1n+i, c, two, most, waits, as, d, v, y, d2, w, me, cl, bp, nx, an, g)))}

def far.nil(+gr: Bool, +j: Nat, +c: Md.Cfg, +two: Nat, +most: U32, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +a: {d2 == d : S.Cpu}, +b: {w == v : Mm.Buffers}, +me: F.Meets(two, most, waits, c, d, v), t: Fw.Tail(gr, two, most, j, waits, c, d, v)) -> Far(gr, 0n, j, c, two, most, waits, Nil{}, d, v, d2, w):
  match j t:
    case 0n _:
      Inl{cut.nil(gr, 0n, c, two, most, waits, Nil{}, d, v, d2, w, me)}
    case 1n+i t1:
      Inr{(i, ({==}, Fw.goes.nil(gr, 1n+i, c, two, most, waits, d, v, d2, w, a, b, me, t1)))}

def Way.ready(+gr: Bool, +as: Tr.Acts(), +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers) -> Type:
  Sigma<&2, &1, Nat, k => Sigma<&2, &1, Fw.Rs(), ts => Sigma<&2, &1, Fw.Grants(), gs => Sigma<&2, &1, Md.Bytes(), xs => @+q: Qr.Rule -> @+j: Nat -> @+us: Fw.Vs() -> @+m: Mm.Buffers -> Fw.Ready(two, most, n, waits, Fw.Hosts(as), us, m, d, v) ->
    Fw.Good(Qr.Steps(q, j, Fw.On(us, m, 1n, ts, gs, xs, Con{x, qs}), most)) -> Far(gr, k, j, Fw.On(us, m, 1n, ts, gs, xs, Con{x, qs}), two, most, waits, as, d, v, d2, w)>>>>

def Way.stopped(+gr: Bool, +as: Tr.Acts(), +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers) -> Type:
  Sigma<&2, &1, Nat, k => Sigma<&2, &1, Fw.Rs(), ts => Sigma<&2, &1, Fw.Grants(), gs => Sigma<&2, &1, Md.Bytes(), xs => @+q: Qr.Rule -> @+j: Nat -> @+us: Fw.Vs() -> @+m: Mm.Buffers -> @+g: Word(16n) -> @+b: Bool -> Fw.Stopped(two, most, n, Fw.Hosts(as), us, m, d, v) ->
    Fw.Good(Qr.Steps(q, j, Fw.On(us, m, 0n, Con{Fw.Rd(g, b), ts}, gs, xs, Con{x, qs}), most)) -> Far(gr, k, j, Fw.On(us, m, 0n, Con{Fw.Rd(g, b), ts}, gs, xs, Con{x, qs}), two, most, False{}, as, d, v, d2, w)>>>>

def turn.step(+gr: Bool, +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +as: Tr.Acts(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +k: Nat, +j: Nat, +q: Qr.Rule, +ts: Fw.Rs(), +gs: Fw.Grants(), +xs: Md.Bytes(), +us: Fw.Vs(), +m: Mm.Buffers, +g: Word(16n), +ks: N.Halfs(), +tr: Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, ks), +rdy: Fw.Ready(two, most, n, waits, Fw.Hosts(as), us, m, d, v), +ok: Fw.Good(Qr.Steps(q, 1n+j, Fw.On(us, m, 1n, Con{Fw.Rd(g, False{}), ts}, gs, xs, Con{x, qs}), most)),
  l: K.P2(Fw.Same(q, Fw.On(us, m, 1n, Con{Fw.Rd(g, False{}), ts}, gs, xs, Con{x, qs}), most), K.P2(F.Turn.both(two, most, Fw.On(us, m, 1n, Con{Fw.Rd(g, False{}), ts}, gs, xs, Con{x, qs}), d, v, d1, u), Fw.To.stopped(two, most, n, Fw.Hosts(as), Fw.On(us, m, 1n, Con{Fw.Rd(g, False{}), ts}, gs, xs, Con{x, qs}), Con{Fw.Rd(g, False{}), ts}, gs, xs, Con{x, qs}, d1, u))),
  f: @+us: Fw.Vs() -> @+m: Mm.Buffers -> @+g: Word(16n) -> @+b: Bool -> Fw.Stopped(two, most, n, Fw.Hosts(as), us, m, d1, u) -> Fw.Good(Qr.Steps(q, j, Fw.On(us, m, 0n, Con{Fw.Rd(g, b), ts}, gs, xs, Con{x, qs}), most)) -> Far(gr, k, j, Fw.On(us, m, 0n, Con{Fw.Rd(g, b), ts}, gs, xs, Con{x, qs}), two, most, False{}, as, d1, u, d2, w)) -> Far(gr, 1n+k, 1n+j, Fw.On(us, m, 1n, Con{Fw.Rd(g, False{}), ts}, gs, xs, Con{x, qs}), two, most, waits, Con{Tr.Act.turn{}, as}, d, v, d2, w):
  (+sm, l1) = l
  (+bo, l2) = l1
  (+us2, l3) = l2
  (+m2, l4) = l3
  (+e, +st) = l4
  +me = {Fw.ready.meets(two, most, n, waits, Fw.Hosts(as), us, m, d, v, 1n, Md.Rest{Con{Fw.Rd(g, False{}), ts}, gs, xs, Con{x, qs}}, rdy) : F.Meets(two, most, waits, Fw.On(us, m, 1n, Con{Fw.Rd(g, False{}), ts}, gs, xs, Con{x, qs}), d, v)}
  +hd = {Fw.ready.heeds(two, most, n, waits, Fw.Hosts(as), us, m, d, v, 1n, Md.Rest{Con{Fw.Rd(g, False{}), ts}, gs, xs, Con{x, qs}}, rdy, {==}) : F.Heeds(waits, Fw.On(us, m, 1n, Con{Fw.Rd(g, False{}), ts}, gs, xs, Con{x, qs}))}
  far.act(gr, F.Side.turn{}, Tr.Act.turn{}, k, j, Fw.On(us, m, 1n, Con{Fw.Rd(g, False{}), ts}, gs, xs, Con{x, qs}), two, most, waits, False{}, as, d, v, d1, u, d2, w, +ss => {==}, +ss => {==}, +ss => so => so, +ss => +last => +c3 => +d5 => +w5 => p => Sw.turn(ss, two, most, waits, last, Fw.On(us, m, 1n, Con{Fw.Rd(g, False{}), ts}, gs, xs, Con{x, qs}), d, v, d1, u, c3, d5, w5, me, bo, hd, p), +bs => h => (d1, (u, (ks, (tr, h)))),
    step.far(gr, k, j, Fw.On(us, m, 1n, Con{Fw.Rd(g, False{}), ts}, gs, xs, Con{x, qs}), Fw.On(us2, m2, 0n, Con{Fw.Rd(g, False{}), ts}, gs, xs, Con{x, qs}), two, most, False{}, as, d1, u, d2, w, e, f(us2)(m2)(g)(False{})(st)(Fw.good.next(q, j, Fw.On(us, m, 1n, Con{Fw.Rd(g, False{}), ts}, gs, xs, Con{x, qs}), Fw.On(us2, m2, 0n, Con{Fw.Rd(g, False{}), ts}, gs, xs, Con{x, qs}), most, sm, e, ok))))

def front.step(+gr: Bool, +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +as: Tr.Acts(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +k: Nat, +j: Nat, +q: Qr.Rule, +ts: Fw.Rs(), +gs: Fw.Grants(), +xs: Md.Bytes(), +us: Fw.Vs(), +m: Mm.Buffers, +g: Word(16n), +sy: F.Stays(v, d, d1), +rdy: Fw.Ready(two, most, n, waits, Fw.Hosts(as), us, m, d, v), +ok: Fw.Good(Qr.Steps(q, 1n+j, Fw.On(us, m, 1n, Con{Fw.Rd(g, False{}), ts}, gs, xs, Con{x, qs}), most)),
  l: K.P2(Fw.Same(q, Fw.On(us, m, 1n, Con{Fw.Rd(g, False{}), ts}, gs, xs, Con{x, qs}), most), K.P2(F.Front.both(two, most, Fw.On(us, m, 1n, Con{Fw.Rd(g, False{}), ts}, gs, xs, Con{x, qs}), d, v, d1, u), Fw.To.stopped(two, most, n, Fw.Hosts(as), Fw.On(us, m, 1n, Con{Fw.Rd(g, False{}), ts}, gs, xs, Con{x, qs}), Con{Fw.Rd(g, False{}), ts}, gs, xs, Con{x, qs}, d1, u))),
  f: @+us: Fw.Vs() -> @+m: Mm.Buffers -> @+g: Word(16n) -> @+b: Bool -> Fw.Stopped(two, most, n, Fw.Hosts(as), us, m, d1, u) -> Fw.Good(Qr.Steps(q, j, Fw.On(us, m, 0n, Con{Fw.Rd(g, b), ts}, gs, xs, Con{x, qs}), most)) -> Far(gr, k, j, Fw.On(us, m, 0n, Con{Fw.Rd(g, b), ts}, gs, xs, Con{x, qs}), two, most, False{}, as, d1, u, d2, w)) -> Far(gr, 1n+k, 1n+j, Fw.On(us, m, 1n, Con{Fw.Rd(g, False{}), ts}, gs, xs, Con{x, qs}), two, most, waits, Con{Tr.Act.bulk{d1, u}, as}, d, v, d2, w):
  (+sm, l1) = l
  (+bo, l2) = l1
  (+us2, l3) = l2
  (+m2, l4) = l3
  (+e, +st) = l4
  +me = {Fw.ready.meets(two, most, n, waits, Fw.Hosts(as), us, m, d, v, 1n, Md.Rest{Con{Fw.Rd(g, False{}), ts}, gs, xs, Con{x, qs}}, rdy) : F.Meets(two, most, waits, Fw.On(us, m, 1n, Con{Fw.Rd(g, False{}), ts}, gs, xs, Con{x, qs}), d, v)}
  far.act(gr, F.Side.front{d1, u}, Tr.Act.bulk{d1, u}, k, j, Fw.On(us, m, 1n, Con{Fw.Rd(g, False{}), ts}, gs, xs, Con{x, qs}), two, most, waits, False{}, as, d, v, d1, u, d2, w, +ss => {==}, +ss => {==}, +ss => so => so, +ss => +last => +c3 => +d5 => +w5 => p => Sw.front(ss, two, most, waits, last, Fw.On(us, m, 1n, Con{Fw.Rd(g, False{}), ts}, gs, xs, Con{x, qs}), d, v, d1, u, c3, d5, w5, me, bo, p), +bs => h => (sy, h),
    step.far(gr, k, j, Fw.On(us, m, 1n, Con{Fw.Rd(g, False{}), ts}, gs, xs, Con{x, qs}), Fw.On(us2, m2, 0n, Con{Fw.Rd(g, False{}), ts}, gs, xs, Con{x, qs}), two, most, False{}, as, d1, u, d2, w, e, f(us2)(m2)(g)(False{})(st)(Fw.good.next(q, j, Fw.On(us, m, 1n, Con{Fw.Rd(g, False{}), ts}, gs, xs, Con{x, qs}), Fw.On(us2, m2, 0n, Con{Fw.Rd(g, False{}), ts}, gs, xs, Con{x, qs}), most, sm, e, ok))))

def bulk.step(+gr: Bool, +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +as: Tr.Acts(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +k: Nat, +j: Nat, +q: Qr.Rule, +ts: Fw.Rs(), +gs: Fw.Grants(), +xs: Md.Bytes(), +us: Fw.Vs(), +m: Mm.Buffers, +sy: F.Stays(v, d, d1), +rdy: Fw.Ready(two, most, n, waits, Fw.Hosts(as), us, m, d, v), +ok: Fw.Good(Qr.Steps(q, 1n+j, Fw.On(us, m, 1n, Con{Fw.Rd(Fw.Nought(), True{}), ts}, gs, xs, Con{x, qs}), most)),
  l: K.P2(Fw.Same(q, Fw.On(us, m, 1n, Con{Fw.Rd(Fw.Nought(), True{}), ts}, gs, xs, Con{x, qs}), most), K.P2(F.Bulk.both(two, most, Fw.On(us, m, 1n, Con{Fw.Rd(Fw.Nought(), True{}), ts}, gs, xs, Con{x, qs}), d, v, d1, u), Fw.To.ready(two, most, n, False{}, Fw.Hosts(as), Fw.On(us, m, 1n, Con{Fw.Rd(Fw.Nought(), True{}), ts}, gs, xs, Con{x, qs}), ts, gs, xs, Con{x, qs}, d1, u))),
  f: @+us: Fw.Vs() -> @+m: Mm.Buffers -> Fw.Ready(two, most, n, False{}, Fw.Hosts(as), us, m, d1, u) -> Fw.Good(Qr.Steps(q, j, Fw.On(us, m, 1n, ts, gs, xs, Con{x, qs}), most)) -> Far(gr, k, j, Fw.On(us, m, 1n, ts, gs, xs, Con{x, qs}), two, most, False{}, as, d1, u, d2, w)) -> Far(gr, 1n+k, 1n+j, Fw.On(us, m, 1n, Con{Fw.Rd(Fw.Nought(), True{}), ts}, gs, xs, Con{x, qs}), two, most, waits, Con{Tr.Act.bulk{d1, u}, as}, d, v, d2, w):
  (+sm, l1) = l
  (+bo, l2) = l1
  (+us2, l3) = l2
  (+m2, l4) = l3
  (+e, +st) = l4
  +me = {Fw.ready.meets(two, most, n, waits, Fw.Hosts(as), us, m, d, v, 1n, Md.Rest{Con{Fw.Rd(Fw.Nought(), True{}), ts}, gs, xs, Con{x, qs}}, rdy) : F.Meets(two, most, waits, Fw.On(us, m, 1n, Con{Fw.Rd(Fw.Nought(), True{}), ts}, gs, xs, Con{x, qs}), d, v)}
  far.act(gr, F.Side.bulk{d1, u}, Tr.Act.bulk{d1, u}, k, j, Fw.On(us, m, 1n, Con{Fw.Rd(Fw.Nought(), True{}), ts}, gs, xs, Con{x, qs}), two, most, waits, False{}, as, d, v, d1, u, d2, w, +ss => {==}, +ss => {==}, +ss => so => so, +ss => +last => +c3 => +d5 => +w5 => p => Sw.bulk(ss, two, most, waits, last, Fw.On(us, m, 1n, Con{Fw.Rd(Fw.Nought(), True{}), ts}, gs, xs, Con{x, qs}), d, v, d1, u, c3, d5, w5, me, bo, p), +bs => h => (sy, h),
    step.far(gr, k, j, Fw.On(us, m, 1n, Con{Fw.Rd(Fw.Nought(), True{}), ts}, gs, xs, Con{x, qs}), Fw.On(us2, m2, 1n, ts, gs, xs, Con{x, qs}), two, most, False{}, as, d1, u, d2, w, e, f(us2)(m2)(st)(Fw.good.next(q, j, Fw.On(us, m, 1n, Con{Fw.Rd(Fw.Nought(), True{}), ts}, gs, xs, Con{x, qs}), Fw.On(us2, m2, 1n, ts, gs, xs, Con{x, qs}), most, sm, e, ok))))

def end.step(+gr: Bool, +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +k: Nat, +j: Nat, +q: Qr.Rule, +ts: Fw.Rs(), +gs: Fw.Grants(), +xs: Md.Bytes(), +us: Fw.Vs(), +m: Mm.Buffers, +g: Word(16n), +b: Bool, +rdy: Fw.Stopped(two, most, n, Fw.Hosts(as), us, m, d, v), +ok: Fw.Good(Qr.Steps(q, 1n+j, Fw.On(us, m, 0n, Con{Fw.Rd(g, b), ts}, gs, xs, Con{x, qs}), most)),
  l: K.P2(Fw.Same(q, Fw.On(us, m, 0n, Con{Fw.Rd(g, b), ts}, gs, xs, Con{x, qs}), most), K.P2(F.Over(Fw.On(us, m, 0n, Con{Fw.Rd(g, b), ts}, gs, xs, Con{x, qs}), 0), Fw.To.ready(two, most, n, False{}, Fw.Hosts(as), Fw.On(us, m, 0n, Con{Fw.Rd(g, b), ts}, gs, xs, Con{x, qs}), ts, gs, xs, Con{x, qs}, d, v))),
  f: @+us: Fw.Vs() -> @+m: Mm.Buffers -> Fw.Ready(two, most, n, False{}, Fw.Hosts(as), us, m, d, v) -> Fw.Good(Qr.Steps(q, j, Fw.On(us, m, 1n, ts, gs, xs, Con{x, qs}), most)) -> Far(gr, k, j, Fw.On(us, m, 1n, ts, gs, xs, Con{x, qs}), two, most, False{}, as, d, v, d2, w)) -> Far(gr, 1n+k, 1n+j, Fw.On(us, m, 0n, Con{Fw.Rd(g, b), ts}, gs, xs, Con{x, qs}), two, most, False{}, as, d, v, d2, w):
  (+sm, l1) = l
  (+bo, l2) = l1
  (+us2, l3) = l2
  (+m2, l4) = l3
  (+e, +st) = l4
  +me = {Fw.stopped.meets(two, most, n, Fw.Hosts(as), us, m, d, v, 0n, Md.Rest{Con{Fw.Rd(g, b), ts}, gs, xs, Con{x, qs}}, rdy) : F.Meets(two, most, False{}, Fw.On(us, m, 0n, Con{Fw.Rd(g, b), ts}, gs, xs, Con{x, qs}), d, v)}
  far.end(gr, k, j, Fw.On(us, m, 0n, Con{Fw.Rd(g, b), ts}, gs, xs, Con{x, qs}), two, most, False{}, as, d, v, d2, w, me, bo, {==}, step.far(gr, k, j, Fw.On(us, m, 0n, Con{Fw.Rd(g, b), ts}, gs, xs, Con{x, qs}), Fw.On(us2, m2, 1n, ts, gs, xs, Con{x, qs}), two, most, False{}, as, d, v, d2, w, e, f(us2)(m2)(st)(Fw.good.next(q, j, Fw.On(us, m, 0n, Con{Fw.Rd(g, b), ts}, gs, xs, Con{x, qs}), Fw.On(us2, m2, 1n, ts, gs, xs, Con{x, qs}), most, sm, e, ok))))

def ask.step(+gr: Bool, +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +u: Mm.Buffers, +k: Nat, +j: Nat, +q: Qr.Rule, +ts: Fw.Rs(), +gs: Fw.Grants(), +xs: Md.Bytes(), +us: Fw.Vs(), +m: Mm.Buffers, +y: Maybe<&2, Nat>, +g: Word(16n), +b: Bool, +rdy: Fw.Stopped(two, most, n, Con{u, Fw.Hosts(as)}, us, m, d, v), +ok: Fw.Good(Qr.Steps(q, 1n+j, Fw.On(us, m, 0n, Con{Fw.Rd(g, b), ts}, Con{y, gs}, xs, Con{x, qs}), most)), +cl: S.Control.is(v, 0, 4), +bp: N.Break.puts(v, u, two),
  +an: F.Puts(Md.Has.host(most), most, v, u), l: K.P2(Fw.Same(q, Fw.On(us, m, 0n, Con{Fw.Rd(g, b), ts}, Con{y, gs}, xs, Con{x, qs}), most), K.P2(F.Over(Fw.On(us, m, 0n, Con{Fw.Rd(g, b), ts}, Con{y, gs}, xs, Con{x, qs}), 4), K.P2(F.Fed(most, Mk.Step(Fw.On(us, m, 0n, Con{Fw.Rd(g, b), ts}, Con{y, gs}, xs, Con{x, qs}), most), v, u), Fw.To.ready(two, most, n, True{}, Fw.Hosts(as), Fw.On(us, m, 0n, Con{Fw.Rd(g, b), ts}, Con{y, gs}, xs, Con{x, qs}), ts, gs, xs, Con{x, qs}, d, u)))),
  f: @+us: Fw.Vs() -> @+m: Mm.Buffers -> Fw.Ready(two, most, n, True{}, Fw.Hosts(as), us, m, d, u) -> Fw.Good(Qr.Steps(q, j, Fw.On(us, m, 1n, ts, gs, xs, Con{x, qs}), most)) -> Far(gr, k, j, Fw.On(us, m, 1n, ts, gs, xs, Con{x, qs}), two, most, True{}, as, d, u, d2, w)) -> Far(gr, 1n+k, 1n+j, Fw.On(us, m, 0n, Con{Fw.Rd(g, b), ts}, Con{y, gs}, xs, Con{x, qs}), two, most, False{}, Con{Tr.Act.host{u}, as}, d, v, d2, w):
  (+sm, l1) = l
  (+bo, l1a) = l1
  (+fd, l2) = l1a
  (+us2, l3) = l2
  (+m2, l4) = l3
  (+e, +st) = l4
  +me = {Fw.stopped.meets(two, most, n, Con{u, Fw.Hosts(as)}, us, m, d, v, 0n, Md.Rest{Con{Fw.Rd(g, b), ts}, Con{y, gs}, xs, Con{x, qs}}, rdy) : F.Meets(two, most, False{}, Fw.On(us, m, 0n, Con{Fw.Rd(g, b), ts}, Con{y, gs}, xs, Con{x, qs}), d, v)}
  far.act(gr, F.Side.ask{u, False{}}, Tr.Act.host{u}, k, j, Fw.On(us, m, 0n, Con{Fw.Rd(g, b), ts}, Con{y, gs}, xs, Con{x, qs}), two, most, False{}, True{}, as, d, v, d, u, d2, w, +ss => {==}, +ss => {==}, +ss => so => so, +ss => +last => +c3 => +d5 => +w5 => p => Sw.ask(ss, False{}, two, most, False{}, last, Fw.On(us, m, 0n, Con{Fw.Rd(g, b), ts}, Con{y, gs}, xs, Con{x, qs}), d, v, u, c3, d5, w5, me, bo, cl, bp, Unit{}, fd, p), +bs => h => (True{}, ((Inl{(cl, {==})}, an), h)),
    step.far(gr, k, j, Fw.On(us, m, 0n, Con{Fw.Rd(g, b), ts}, Con{y, gs}, xs, Con{x, qs}), Fw.On(us2, m2, 1n, ts, gs, xs, Con{x, qs}), two, most, True{}, as, d, u, d2, w, e, f(us2)(m2)(st)(Fw.good.next(q, j, Fw.On(us, m, 0n, Con{Fw.Rd(g, b), ts}, Con{y, gs}, xs, Con{x, qs}), Fw.On(us2, m2, 1n, ts, gs, xs, Con{x, qs}), most, sm, e, ok))))

def ready.turn(+gr: Bool, +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +as: Tr.Acts(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +ks: N.Halfs(), +tr: Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, ks), l: Fw.Turn.at(two, most, n, waits, d, v, d1, u), f: Way.stopped(gr, as, two, most, n, x, qs, d1, u, d2, w)) -> Way.ready(gr, Con{Tr.Act.turn{}, as}, two, most, n, x, qs, waits, d, v, d2, w):
  (+g, l1) = l
  (+k, f1) = f
  (+ts, f2) = f1
  (+gs, f3) = f2
  (+xs, h) = f3
  (1n+k, (Con{Fw.Rd(g, False{}), ts}, (gs, (xs, +q => +j => +us => +m => +rdy => +ok => split(gr, 1n+k, j, Fw.On(us, m, 1n, Con{Fw.Rd(g, False{}), ts}, gs, xs, Con{x, qs}), two, most, waits, Con{Tr.Act.turn{}, as}, d, v, d2, w, Fw.ready.meets(two, most, n, waits, Fw.Hosts(as), us, m, d, v, 1n, Md.Rest{Con{Fw.Rd(g, False{}), ts}, gs, xs, Con{x, qs}}, rdy), q, ok, +j2 => +ok2 => turn.step(gr, two, most, n, x, qs, as, waits, d, v, d2, w, d1, u, k, j2, q, ts, gs, xs, us, m, g, ks, tr, rdy, ok2, l1(q)(Fw.Hosts(as))(us)(m)(ts)(gs)(xs)(x)(qs)(rdy)(Fw.good.head(q, j2, Fw.On(us, m, 1n, Con{Fw.Rd(g, False{}), ts}, gs, xs, Con{x, qs}), most, ok2)), h(q)(j2)))))))

def ready.front(+gr: Bool, +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +as: Tr.Acts(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +sy: F.Stays(v, d, d1), l: Fw.Front.at(two, most, n, waits, d, v, d1, u), f: Way.stopped(gr, as, two, most, n, x, qs, d1, u, d2, w)) -> Way.ready(gr, Con{Tr.Act.bulk{d1, u}, as}, two, most, n, x, qs, waits, d, v, d2, w):
  (+g, l1) = l
  (+k, f1) = f
  (+ts, f2) = f1
  (+gs, f3) = f2
  (+xs, h) = f3
  (1n+k, (Con{Fw.Rd(g, False{}), ts}, (gs, (xs, +q => +j => +us => +m => +rdy => +ok => split(gr, 1n+k, j, Fw.On(us, m, 1n, Con{Fw.Rd(g, False{}), ts}, gs, xs, Con{x, qs}), two, most, waits, Con{Tr.Act.bulk{d1, u}, as}, d, v, d2, w, Fw.ready.meets(two, most, n, waits, Fw.Hosts(as), us, m, d, v, 1n, Md.Rest{Con{Fw.Rd(g, False{}), ts}, gs, xs, Con{x, qs}}, rdy), q, ok, +j2 => +ok2 => front.step(gr, two, most, n, x, qs, as, waits, d, v, d2, w, d1, u, k, j2, q, ts, gs, xs, us, m, g, sy, rdy, ok2, l1(q)(Fw.Hosts(as))(us)(m)(ts)(gs)(xs)(x)(qs)(rdy)(Fw.good.head(q, j2, Fw.On(us, m, 1n, Con{Fw.Rd(g, False{}), ts}, gs, xs, Con{x, qs}), most, ok2)), h(q)(j2)))))))

def ready.bulk(+gr: Bool, +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +as: Tr.Acts(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +sy: F.Stays(v, d, d1), +e: Fw.Env(two, most, n), +tr: Tr.Step(Tr.Act.bulk{d1, u}, two, d, v, d1, u, Nil{}), +a: {Mk.At(v, F.Cpu.pc(d)) == True{} : Bool}, l: Fw.Bulk.law(), f: Way.ready(gr, as, two, most, n, x, qs, False{}, d1, u, d2, w)) -> Way.ready(gr, Con{Tr.Act.bulk{d1, u}, as}, two, most, n, x, qs, waits, d, v, d2, w):
  (+k, f1) = f
  (+ts, f2) = f1
  (+gs, f3) = f2
  (+xs, h) = f3
  (1n+k, (Con{Fw.Rd(Fw.Nought(), True{}), ts}, (gs, (xs, +q => +j => +us => +m => +rdy => +ok => split(gr, 1n+k, j, Fw.On(us, m, 1n, Con{Fw.Rd(Fw.Nought(), True{}), ts}, gs, xs, Con{x, qs}), two, most, waits, Con{Tr.Act.bulk{d1, u}, as}, d, v, d2, w, Fw.ready.meets(two, most, n, waits, Fw.Hosts(as), us, m, d, v, 1n, Md.Rest{Con{Fw.Rd(Fw.Nought(), True{}), ts}, gs, xs, Con{x, qs}}, rdy), q, ok, +j2 => +ok2 => bulk.step(gr, two, most, n, x, qs, as, waits, d, v, d2, w, d1, u, k, j2, q, ts, gs, xs, us, m, sy, rdy, ok2,
    l(two)(most)(n)(waits)(d)(v)(d1)(u)(e)(tr)(a)(q)(Fw.Hosts(as))(us)(m)(ts)(gs)(xs)(x)(qs)(rdy)(Fw.good.head(q, j2, Fw.On(us, m, 1n, Con{Fw.Rd(Fw.Nought(), True{}), ts}, gs, xs, Con{x, qs}), most, ok2)), h(q)(j2)))))))

def stopped.end(+gr: Bool, +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +e: Fw.Env(two, most, n), +cl: S.Control.is(v, 0, 0), l: Fw.End.law(), f: Way.ready(gr, as, two, most, n, x, qs, False{}, d, v, d2, w)) -> Way.stopped(gr, as, two, most, n, x, qs, d, v, d2, w):
  (+k, f1) = f
  (+ts, f2) = f1
  (+gs, f3) = f2
  (+xs, h) = f3
  (1n+k, (ts, (gs, (xs, +q => +j => +us => +m => +g => +b => +rdy => +ok => split(gr, 1n+k, j, Fw.On(us, m, 0n, Con{Fw.Rd(g, b), ts}, gs, xs, Con{x, qs}), two, most, False{}, as, d, v, d2, w, Fw.stopped.meets(two, most, n, Fw.Hosts(as), us, m, d, v, 0n, Md.Rest{Con{Fw.Rd(g, b), ts}, gs, xs, Con{x, qs}}, rdy), q, ok, +j2 => +ok2 => end.step(gr, two, most, n, x, qs, as, d, v, d2, w, k, j2, q, ts, gs, xs, us, m, g, b, rdy, ok2,
    l(two)(most)(n)(d)(v)(e)(cl)(q)(Fw.Hosts(as))(us)(m)(ts)(gs)(xs)(x)(qs)(g)(b)(rdy)(Fw.good.head(q, j2, Fw.On(us, m, 0n, Con{Fw.Rd(g, b), ts}, gs, xs, Con{x, qs}), most, ok2)), h(q)(j2)))))))

def stopped.ask(+gr: Bool, +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +u: Mm.Buffers, +cl: S.Control.is(v, 0, 4), +bp: N.Break.puts(v, u, two), +an: F.Puts(Md.Has.host(most), most, v, u), l: Fw.Ask.at(two, most, n, d, v, u), f: Way.ready(gr, as, two, most, n, x, qs, True{}, d, u, d2, w)) -> Way.stopped(gr, Con{Tr.Act.host{u}, as}, two, most, n, x, qs, d, v, d2, w):
  (+y, l1) = l
  (+k, f1) = f
  (+ts, f2) = f1
  (+gs, f3) = f2
  (+xs, h) = f3
  (1n+k, (ts, (Con{y, gs}, (xs, +q => +j => +us => +m => +g => +b => +rdy => +ok => split(gr, 1n+k, j, Fw.On(us, m, 0n, Con{Fw.Rd(g, b), ts}, Con{y, gs}, xs, Con{x, qs}), two, most, False{}, Con{Tr.Act.host{u}, as}, d, v, d2, w, Fw.stopped.meets(two, most, n, Con{u, Fw.Hosts(as)}, us, m, d, v, 0n, Md.Rest{Con{Fw.Rd(g, b), ts}, Con{y, gs}, xs, Con{x, qs}}, rdy), q, ok, +j2 => +ok2 => ask.step(gr, two, most, n, x, qs, as, d, v, d2, w, u, k, j2, q, ts, gs, xs, us, m, y, g, b, rdy, ok2, cl, bp, an,
    l1(q)(Fw.Hosts(as))(us)(m)(ts)(gs)(xs)(x)(qs)(g)(b)(rdy)(Fw.good.head(q, j2, Fw.On(us, m, 0n, Con{Fw.Rd(g, b), ts}, Con{y, gs}, xs, Con{x, qs}), most, ok2)), h(q)(j2)))))))

def ready.rest(+gr: Bool, +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +as: Tr.Acts(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +u: Mm.Buffers, +e: Fw.Env(two, most, n), +gw: N.Break.grown(v, u), +wf: {waits == False{} : Bool}, +bp: N.Break.puts(v, u, two), +an: F.Puts(Md.Has.host(most), most, v, u), l: Fw.Rest.law(), f: Way.ready(gr, as, two, most, n, x, qs, waits, d, u, d2, w)) -> Way.ready(gr, Con{Tr.Act.host{u}, as}, two, most, n, x, qs, waits, d, v, d2, w):
  (+k, f1) = f
  (+ts, f2) = f1
  (+gs, f3) = f2
  (+xs, h) = f3
  (k, (ts, (gs, (xs, +q => +j => +us => +m => +rdy => +ok => far.rest(gr, k, j, Fw.On(us, m, 1n, ts, gs, xs, Con{x, qs}), two, most, waits, as, d, v, u, d2, w, Fw.ready.meets(two, most, n, waits, Con{u, Fw.Hosts(as)}, us, m, d, v, 1n, Md.Rest{ts, gs, xs, Con{x, qs}}, rdy),
    Fw.ready.status(two, most, n, x, qs, waits, Con{u, Fw.Hosts(as)}, us, m, d, v, d2, w, rdy), bp, Inr{(gw, (wf, wf))}, an, h(q)(j)(us)(m)(l(two)(most)(n)(waits)(Fw.Hosts(as))(us)(m)(d)(v)(u)(e)(gw)(Inl{wf})(bp)(F.puts.of(Md.Has.host(most), most, v, u, an))(rdy))(ok))))))

def ready.nil(+gr: Bool, +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +a: {d2 == d : S.Cpu}, +b: {w == v : Mm.Buffers}, l: Fw.Tail.at(gr, two, most, n, d, v)) -> Way.ready(gr, Nil{}, two, most, n, x, qs, waits, d, v, d2, w):
  (+h, l0) = l
  (+xs, l1) = l0
  (0n, (Fw.Later(h, gr), (Nil{}, (xs, +q => +j => +us => +m => +rdy => +ok => far.nil(gr, j, Fw.On(us, m, 1n, Fw.Later(h, gr), Nil{}, xs, Con{x, qs}), two, most, waits, d, v, d2, w, a, b, Fw.ready.meets(two, most, n, waits, Nil{}, us, m, d, v, 1n, Md.Rest{Fw.Later(h, gr), Nil{}, xs, Con{x, qs}}, rdy),
    Fw.tail.ready(gr, two, most, n, x, qs, d, v, h, xs, q, j, us, m, l1(q)(j)(us)(m)(x)(qs))(waits)(rdy)(ok))))))

def stopped.nil(+gr: Bool, +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +a: {d2 == d : S.Cpu}, +b0: {w == v : Mm.Buffers}, l: Fw.Tail.at(gr, two, most, n, d, v)) -> Way.stopped(gr, Nil{}, two, most, n, x, qs, d, v, d2, w):
  (+h, l0) = l
  (+xs, l1) = l0
  (0n, (Fw.Later(h, gr), (Nil{}, (xs, +q => +j => +us => +m => +g => +b => +rdy => +ok => far.nil(gr, j, Fw.On(us, m, 0n, Con{Fw.Rd(g, b), Fw.Later(h, gr)}, Nil{}, xs, Con{x, qs}), two, most, False{}, d, v, d2, w, a, b0, Fw.stopped.meets(two, most, n, Nil{}, us, m, d, v, 0n, Md.Rest{Con{Fw.Rd(g, b), Fw.Later(h, gr)}, Nil{}, xs, Con{x, qs}}, rdy),
    Fw.tail.stopped(gr, two, most, n, x, qs, d, v, h, xs, q, j, us, m, l1(q)(j)(us)(m)(x)(qs))(g)(b)(rdy)(ok))))))

def ready.no(+gr: Bool, +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +as: Tr.Acts(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +cl: S.Control.is(v, 0, 4)) -> Way.ready(gr, as, two, most, n, x, qs, waits, d, v, d2, w):
  (0n, (Nil{}, (Nil{}, (Nil{}, +q => +j => +us => +m => rdy => _ => Fw.no.ask(Far(gr, 0n, j, Fw.On(us, m, 1n, Nil{}, Nil{}, Nil{}, Con{x, qs}), two, most, waits, as, d, v, d2, w), two, most, n, x, qs, waits, Fw.Hosts(as), us, m, d, v, d2, w, cl, rdy)))))

def Way(+gr: Bool, st: Bool, +as: Tr.Acts(), +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers) -> Type:
  match st:
    case False{}:
      Way.ready(gr, as, two, most, n, x, qs, waits, d, v, d2, w)
    case True{}:
      Way.stopped(gr, as, two, most, n, x, qs, d, v, d2, w)

def way.both(+gr: Bool, st: Bool, +as: Tr.Acts(), +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +e: Fw.Env(two, most, n), +cl: S.Control.is(v, 0, 0), l: Fw.End.law(), f: Way.ready(gr, as, two, most, n, x, qs, Fw.Wt(st, waits), d, v, d2, w)) -> Way(gr, st, as, two, most, n, x, qs, waits, d, v, d2, w):
  match st:
    case False{}:
      f
    case True{}:
      stopped.end(gr, two, most, n, x, qs, as, d, v, d2, w, e, cl, l, f)

def way.nil(+gr: Bool, st: Bool, +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +a: {d2 == d : S.Cpu}, +b: {w == v : Mm.Buffers}, l: Fw.Tail.at(gr, two, most, n, d, v)) -> Way(gr, st, Nil{}, two, most, n, x, qs, waits, d, v, d2, w):
  match st:
    case False{}:
      ready.nil(gr, two, most, n, x, qs, waits, d, v, d2, w, a, b, l)
    case True{}:
      stopped.nil(gr, two, most, n, x, qs, d, v, d2, w, a, b, l)

def way.bulk(+gr: Bool, b: Bool, +st: Bool, +as: Tr.Acts(), +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +e: Fw.Env(two, most, n), +tr: Tr.Step(Tr.Act.bulk{d1, u}, two, d, v, d1, u, Nil{}), +sy: F.Stays(v, d, d1), +a: {Mk.At(v, F.Cpu.pc(d)) == b : Bool},
  +j: Gc.Alt({b == True{} : Bool}, Fw.Jumps(v, d, d1)), fl: Fw.Front.law(), bl: Fw.Bulk.law(), f: Way(gr, Bool.not(b), as, two, most, n, x, qs, False{}, d1, u, d2, w)) -> Way.ready(gr, Con{Tr.Act.bulk{d1, u}, as}, two, most, n, x, qs, Fw.Wt(st, waits), d, v, d2, w):
  match b j:
    case True{} _:
      ready.bulk(gr, two, most, n, x, qs, as, Fw.Wt(st, waits), d, v, d2, w, d1, u, sy, e, tr, a, bl, f)
    case False{} Inl{k}:
      K.ft(Way.ready(gr, Con{Tr.Act.bulk{d1, u}, as}, two, most, n, x, qs, Fw.Wt(st, waits), d, v, d2, w), Equal.sym(Bool, False{}, True{}, k))
    case False{} Inr{+k}:
      ready.front(gr, two, most, n, x, qs, as, Fw.Wt(st, waits), d, v, d2, w, d1, u, sy, fl(two)(most)(n)(Fw.Wt(st, waits))(d)(v)(d1)(u)(e)(tr)(a)(k), f)

def way.turn(+gr: Bool, +st: Bool, +as: Tr.Acts(), +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +ks: N.Halfs(), +e: Fw.Env(two, most, n), +tr: Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, ks), p: Fw.Pack(), f: Way.stopped(gr, as, two, most, n, x, qs, d1, u, d2, w)) -> Way(gr, st, Con{Tr.Act.turn{}, as}, two, most, n, x, qs, waits, d, v, d2, w):
  (tl, p1) = p
  (_, p2) = p1
  (_, p3) = p2
  (en, _) = p3
  way.both(gr, st, Con{Tr.Act.turn{}, as}, two, most, n, x, qs, waits, d, v, d2, w, e, Fw.turn.status(two, d, v, d1, u, ks, tr), en, ready.turn(gr, two, most, n, x, qs, as, Fw.Wt(st, waits), d, v, d2, w, d1, u, ks, tr, tl(two)(most)(n)(Fw.Wt(st, waits))(d)(v)(d1)(u)(ks)(e)(tr), f))

def way.mark(+gr: Bool, +st: Bool, +as: Tr.Acts(), +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +e: Fw.Env(two, most, n), +tr: Tr.Step(Tr.Act.bulk{d1, u}, two, d, v, d1, u, Nil{}), +sy: F.Stays(v, d, d1), p: Fw.Pack(), f: Way(gr, Bool.not(Mk.At(v, F.Cpu.pc(d))), as, two, most, n, x, qs, False{}, d1, u, d2, w)) ->
  Way(gr, st, Con{Tr.Act.bulk{d1, u}, as}, two, most, n, x, qs, waits, d, v, d2, w):
  (_, p1) = p
  (fl, p2) = p1
  (bl, p3) = p2
  (en, _) = p3
  way.both(gr, st, Con{Tr.Act.bulk{d1, u}, as}, two, most, n, x, qs, waits, d, v, d2, w, e, Fw.bulk.status(two, d, v, d1, u, d1, u, tr), en, way.bulk(gr, Mk.At(v, F.Cpu.pc(d)), st, as, two, most, n, x, qs, waits, d, v, d2, w, d1, u, e, tr, sy, {==}, sy, fl, bl, f))

def way.ask(+gr: Bool, st: Bool, +as: Tr.Acts(), +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +u: Mm.Buffers, +e: Fw.Env(two, most, n), +cl: S.Control.is(v, 0, 4), +bp: N.Break.puts(v, u, two), +an: F.Puts(Md.Has.host(most), most, v, u), l: Fw.Ask.law(), f: Way.ready(gr, as, two, most, n, x, qs, True{}, d, u, d2, w)) -> Way(gr, st, Con{Tr.Act.host{u}, as}, two, most, n, x, qs, waits, d, v, d2, w):
  match st:
    case False{}:
      ready.no(gr, two, most, n, x, qs, Con{Tr.Act.host{u}, as}, waits, d, v, d2, w, cl)
    case True{}:
      stopped.ask(gr, two, most, n, x, qs, as, d, v, d2, w, u, cl, bp, an, l(two)(most)(n)(d)(v)(u)(e)(cl)(bp)(F.puts.of(Md.Has.host(most), most, v, u, an)), f)

def way.host(+gr: Bool, +st: Bool, +as: Tr.Acts(), +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +u: Mm.Buffers, +b: Bool, +e: Fw.Env(two, most, n), +bp: N.Break.puts(v, u, two), +an: F.Puts(Md.Has.host(most), most, v, u), nx: N.Break.next(Fw.Wt(st, waits), v, u, b), en: Fw.End.law(), ak: Fw.Ask.law(), rs: Fw.Rest.law(), f: Way.ready(gr, as, two, most, n, x, qs, b, d, u, d2, w)) ->
  Way(gr, st, Con{Tr.Act.host{u}, as}, two, most, n, x, qs, waits, d, v, d2, w):
  match nx:
    case Inl{Tuple{+cl, +q}}:
      way.ask(gr, st, as, two, most, n, x, qs, waits, d, v, d2, w, u, e, cl, bp, an, ak, (%q : Way.ready(gr, as, two, most, n, x, qs, _, d, u, d2, w); f))
    case Inr{Tuple{+gw, Tuple{+q0, +q1}}}:
      way.both(gr, st, Con{Tr.Act.host{u}, as}, two, most, n, x, qs, waits, d, v, d2, w, e, Fw.grown.status(v, u, gw), en, ready.rest(gr, two, most, n, x, qs, as, Fw.Wt(st, waits), d, v, d2, w, u, e, gw, q0, bp, an, rs, (%N.next.same(Fw.Wt(st, waits), b, q0, q1) : Way.ready(gr, as, two, most, n, x, qs, _, d, u, d2, w); f)))

def way.puts(+gr: Bool, +st: Bool, +as: Tr.Acts(), +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +u: Mm.Buffers, +b: Bool, +e: Fw.Env(two, most, n), +bp: N.Break.puts(v, u, two), +an: F.Puts(Md.Has.host(most), most, v, u), nx: N.Break.next(Fw.Wt(st, waits), v, u, b), p: Fw.Pack(), f: Way.ready(gr, as, two, most, n, x, qs, b, d, u, d2, w)) ->
  Way(gr, st, Con{Tr.Act.host{u}, as}, two, most, n, x, qs, waits, d, v, d2, w):
  (_, p1) = p
  (_, p2) = p1
  (_, p3) = p2
  (en, p4) = p3
  (ak, rs) = p4
  way.host(gr, st, as, two, most, n, x, qs, waits, d, v, d2, w, u, b, e, bp, an, nx, en, ak, rs, f)

def way(as: Tr.Acts(), +gr: Bool, +st: Bool, +two: Nat, +most: U32, +n: Nat, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +e: Fw.Env(two, most, n), +pg: F.Paged(Md.Has.host(most), two, v), l: Fw.Laws(as), h: Fw.Walk(as, two, most, Fw.Wt(st, waits), d, v, d2, w)) -> Way(gr, st, as, two, most, n, x, qs, waits, d, v, d2, w):
  match as l h:
    case Nil{} t h0:
      (a, b) = h0
      way.nil(gr, st, two, most, n, x, qs, waits, d, v, d2, w, a, b, t(gr)(two)(most)(n)(d)(v)(e)(pg))
    case Con{Tr.Act.turn{}, +rest} l0 h0:
      (p, ls) = l0
      (+d1, h1) = h0
      (+u, h2) = h1
      (+ks, h3) = h2
      (+tr, hr) = h3
      way.turn(gr, st, rest, two, most, n, x, qs, waits, d, v, d2, w, d1, u, ks, e, tr, p, way(rest, gr, True{}, two, most, n, x, qs, False{}, d1, u, d2, w, e, Pd.turn(Md.Has.host(most), two, d, v, d1, u, ks, pg, tr), ls, hr))
    case Con{Tr.Act.bulk{+d1, +u}, +rest} l0 h0:
      (p, ls) = l0
      (+tr, h1) = h0
      (+sy, hr) = h1
      way.mark(gr, st, rest, two, most, n, x, qs, waits, d, v, d2, w, d1, u, e, tr, sy, p, way(rest, gr, Bool.not(Mk.At(v, F.Cpu.pc(d))), two, most, n, x, qs, False{}, d1, u, d2, w, e, Pd.bulk(Md.Has.host(most), two, d, v, d1, u, pg, tr), ls, Fw.same.walk(Bool.not(Mk.At(v, F.Cpu.pc(d))), rest, two, most, d1, u, d2, w, hr)))
    case Con{Tr.Act.host{+u}, +rest} l0 h0:
      (p, ls) = l0
      (+b, h1) = h0
      (h2, h3) = h1
      (nx, +an) = h2
      (+bp, hr) = h3
      way.puts(gr, st, rest, two, most, n, x, qs, waits, d, v, d2, w, u, b, e, bp, an, nx, p, way(rest, gr, False{}, two, most, n, x, qs, b, d, u, d2, w, e, Pd.host(Md.Has.host(most), most, two, v, u, pg, bp, F.puts.of(Md.Has.host(most), most, v, u, an)), ls, hr))

def Ends(+gr: Bool, +two: Nat, +most: U32, +d: S.Cpu, +v: Mm.Buffers, +as: Tr.Acts(), +d2: S.Cpu, +w: Mm.Buffers, +x: List<&2, Word(8n)>, +qs: Md.Bytes()) -> Type:
  Sigma<&2, &1, Nat, k => Sigma<&2, &1, Fw.Rs(), ts => Sigma<&2, &1, Fw.Grants(), gs => Sigma<&2, &1, Md.Bytes(), xs => Sigma<&2, &1, Mm.Buffers, m => F.Begin(v, m) &
    @+q: Qr.Rule -> @+j: Nat -> {Tu.is_bad(Qr.Steps(q, j, F.From(d, two, m, ts, gs, xs, Con{x, qs}), most)) == False{} : Bool} -> Gc.Alt(Cu.Cuts(j, F.From(d, two, m, ts, gs, xs, Con{x, qs}), two, most, as, d, v),
            Hp.Ex(Nat, i => Gc.And({j == Nat.add(k, 1n+i) : Nat}, F.Goes.on(gr, k, 1n+i, F.From(d, two, m, ts, gs, xs, Con{x, qs}), two, most, as, d, v, d2, w))))>>>>>

def ends.of(+gr: Bool, +two: Nat, +most: U32, +n: Nat, +d: S.Cpu, +v: Mm.Buffers, +as: Tr.Acts(), +d2: S.Cpu, +w: Mm.Buffers, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), b: Fw.Start.at(two, most, n, Fw.Hosts(as), d, v), f: Way.ready(gr, as, two, most, n, x, qs, False{}, d, v, d2, w)) -> Ends(gr, two, most, d, v, as, d2, w, x, qs):
  (+m, b1) = b
  (bg, +rdy) = b1
  (+k, f1) = f
  (+ts, f2) = f1
  (+gs, f3) = f2
  (+xs, h) = f3
  (k, (ts, (gs, (xs, (m, (bg, +q => +j => +ok => h(q)(j)(Fw.Fresh(two, d))(m)(rdy)(ok)))))))

def ends(+gr: Bool, +two: Nat, +most: U32, +d: S.Cpu, +v: Mm.Buffers, +as: Tr.Acts(), +d2: S.Cpu, +w: Mm.Buffers, +x: List<&2, Word(8n)>, +qs: Md.Bytes(), +e2: {U32.to_nat(Gr.U(two)) == two : Nat}, +ep: {Md.Plain(most) == False{} : Bool}, +st: F.Starts(two, most, v), +h: Fw.Walk(as, two, most, False{}, d, v, d2, w),
  start: Fw.Start.law(), l: Fw.Laws(as), a: Sigma<&2, &2, Nat, n => {n == U32.to_nat(1073741824) : Nat}>) -> Ends(gr, two, most, d, v, as, d2, w, x, qs):
  (+n, +e) = a
  ends.of(gr, two, most, n, d, v, as, d2, w, x, qs, start(two)(most)(n)(d)(v)(as)(d2)(w)((e2, (ep, e)))(st)(h), way(as, gr, False{}, two, most, n, x, qs, False{}, d, v, d2, w, (e2, (ep, e)), Fw.paged.of(two, most, v, st), l, h))

def follow.of(start: Fw.Start.law(), laws: @+as: Tr.Acts() -> Fw.Laws(as)) -> Cu.Follow.cut.law():
  +two => +most => +d => +v => +as => +d2 => +w => +hs => +x => +qs => +e2 => +ep => +st => +tr => +ho => +gr => ends(gr, two, most, d, v, as, d2, w, x, qs, e2, ep, st, Fw.walk.of(as, two, most, False{}, d, v, d2, w, hs, tr, ho), start, laws(as), Fw.number(1073741824))

# LEMMA
def follow() -> Cu.Follow.cut.law():
  follow.of(Fs.start(), +as => Fl.laws(as))
