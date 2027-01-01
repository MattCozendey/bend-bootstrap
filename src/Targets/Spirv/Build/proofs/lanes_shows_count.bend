# How many offers a lane has at the start of a call
# =================================================
#
# At the end of a pass with a jump to a known function the lane would save the state Open of ./lanes_lane_call.bend, and there its task is at the start of a call. LEMMA few: then it counts eight calls or fewer, in its variables too.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as Lt
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Machine/proofs/top_twice.bend as Tw
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_now.bend as N
import ./lanes_sees.bend as Se
import ./lanes_next_call.bend as Nc
import ./lanes_steps.bend as T
import ./lanes_own_state.bend as Ow
import ./lanes_end_few.bend as Fw
import ./lanes_saves_on.bend as So
import ./lanes_start_saved.bend as Ns
import ./lanes_shows_views.bend as Vw
import ./lanes_still.bend as Q
import ./lanes_inside_before.bend as Ib
import ./lanes_lane_call.bend as Lc

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

# the word 44
def Count(+two: Nat, +v: Mm.Buffers) -> Data:
  Hp.Ex(Nat, n => Gc.And(S.Link.is(v, two, 44, Gr.U(n)), Gc.Le(n, 8n)))

def count.of(+two: Nat, +v: Mm.Buffers, +o: Nat, +es: Es(), h: N.Entries.count(v, two, o, es)) -> Count(two, v):
  (+ds, (+os, (+ee, (_, (_, (+le, (+k, _))))))) = h
  (Nat.add(o, List.length(&2, S.Entry, ds)), (k, K.le.trans(Nat.add(o, List.length(&2, S.Entry, ds)), Nat.add(o, List.length(&2, S.Entry, es)), 8n, K.le.mono(o, List.length(&2, S.Entry, ds), List.length(&2, S.Entry, es),
    (%Equal.sym(Es(), es, List.append(&2, S.Entry, ds, os), ee) : Gc.Le(List.length(&2, S.Entry, ds), List.length(&2, S.Entry, _)); Ib.len.app(ds, os))), le)))

def at.count(g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: Es(), +xs: List<&2, S.Noted>, +cs: S.Cells, +s: S.Space, +m: H.Mem(), +ks: H.Spots(), +k: Nt.Wd, +x: S.Cpu, +u: Mm.Buffers, +v: Mm.Buffers, h: Nc.At.start(g, l, own, e, es, xs, cs, s, m, ks, k, x, u, v)) -> Count(N.Prog.two(g), v):
  match g h:
    case N.Prog{_, _, _, _, +two, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, w}}}}:
      count.of(two, v, S.Own.count(own), es, K.p2.fst(N.Entries.count(v, two, S.Own.count(own), es), S.Own.at(own, v, two), Ow.words(own, e, k, es, xs, Nil{}, v, two, Se.Cells.seen(cs, m, ks), s, w)))

# on each view
def seen(+two: Nat, +l: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +vo: S.View.of(u, l, two, v), +wo: S.View.of(u, l, two, w), h: Count(two, v)) -> Count(two, w):
  (+n, (a, le)) = h
  (n, (Q.link(False{}, False{}, two, v, w, 44n, Gr.U(n), Vw.sim(u, l, two, v, w, vo, wo), {==}, {==}, a), le))

def start.count(+g: N.Prog, +ep: U32, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: Es(), +w: Mm.Buffers, +wo: S.View.of(bs, l, N.Prog.two(g), w), h: Lc.Start.now(g, ep, said, cs, bs, l, own, e, es)) -> Count(N.Prog.two(g), w):
  (_, (+v, (+vo, (_, (_, (+s, (_, (+m, (_, (+xs, (+k, (+x, (+u, a))))))))))))) = h
  seen(N.Prog.two(g), l, bs, v, w, vo, wo, at.count(g, l, own, e, es, xs, cs, s, m, Se.Cells.shown(cs), k, x, u, v, a))

def starts.count(+i: Maybe<&2, N.Far>, t: N.Turn, +l: Nat, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +z: Me.St, +w: Mm.Buffers, +wo: S.View.of(u, l, N.Turn.two(t), w), h: Lc.Starts(i, t, l, a, cs, u, z)) -> Count(N.Turn.two(t), w):
  match t h:
    case N.Turn{+g, _, _, _, +ep, _} Tuple{+xs, Tuple{+ys, Tuple{+own, Tuple{+e, Tuple{+es, Tuple{_, Tuple{_, Tuple{_, st}}}}}}}}:
      start.count(g, ep, S.Said.ids(N.All.said(a)), cs, u, l, own, e, es, w, wo, st)

def opens.count(+i: Maybe<&2, N.Far>, +t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +u: Mm.Buffers, +z: Me.St, +w: Mm.Buffers, +wo: S.View.of(u, l, N.Turn.two(t), w), h: Lc.Opens(i, t, l, w0, a, u, z)) -> Count(N.Turn.two(t), w):
  match h:
    case (_, (+cs, (_, st))):
      starts.count(i, t, l, a, cs, u, z, w, wo, st)

# The variable
# ------------

def on.few(+two: Nat, +ws: Vs(), +v: Mm.Buffers, +sz: So.Sized(two, v), h: Count(two, So.Out(two, ws, v))) -> Gc.Le(U32.to_nat(So.Fc.on(two, ws, v)), 8n):
  (+n, (+k, +le)) = h
  +m = {S.Link(So.Out(two, ws, v), two, 44) : Mu()}
  +ef = {K.some.inj(U32, Gr.U(n), So.Fc.on(two, ws, v), Equal.trans(Mu(), Some{Gr.U(n)}, m, Some{So.Fc.on(two, ws, v)}, Equal.sym(Mu(), m, Some{Gr.U(n)}, k), Ns.six.fc(two, ws, v, Ns.written(two, ws, v, sz)))) : {Gr.U(n) == So.Fc.on(two, ws, v) : U32}}
  %ef : Gc.Le(U32.to_nat(_), 8n)
  Fw.small(n, le)

def Few(+ws: Vs()) -> Data:
  Hp.Ex(Nat, f => Gc.And({T.D(ws, G.Fc()) == Gr.U(f) : U32}, Gc.And(Tw.Is(ws, G.Fc(), Gr.U(f)), Gc.Le(f, 8n))))

def few.of(+ws: Vs(), +rm: Lt.Room(ws), +le: Gc.Le(U32.to_nat(T.D(ws, G.Fc())), 8n)) -> Few(ws):
  +x = T.D(ws, G.Fc())
  (U32.to_nat(x), (Fn.of(x), ((%Fn.of(x) : Tw.Is(ws, G.Fc(), _); T.held(ws, G.Fc(), rm, {==})), le)))

# LEMMA. v: what the lane sees after the pass, u: what it saves
def few(+i: Maybe<&2, N.Far>, +t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +u: Mm.Buffers, +z: Me.St, +ws: Vs(), +v: Mm.Buffers, +rm: Lt.Room(ws), +sz: So.Sized(N.Turn.two(t), v), +wo: S.View.of(u, l, N.Turn.two(t), So.Out(N.Turn.two(t), ws, v)), h: Lc.Opens(i, t, l, w0, a, u, z)) -> Few(ws):
  +two = N.Turn.two(t)
  few.of(ws, rm, Ib.few.of(So.Over(two, ws, v), two, ws, v, {==}, on.few(two, ws, v, sz, opens.count(i, t, l, w0, a, u, z, So.Out(two, ws, v), wo, h))))
