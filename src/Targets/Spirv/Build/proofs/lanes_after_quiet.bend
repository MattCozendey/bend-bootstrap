# From a state behind some code to the end of the pass, with the cells
# ====================================================================
#
# quiet of ./lanes_behind_ends.bend for code that changes the cells and the tasks: the lane is at z1 behind it, and the rest of the pass is the quiet block
#
#   after   LEMMA: After.at of ./lanes_lane_named.bend
#   self    LEMMA: Turned, when the cells stay

import Base
import ./lanes_behind_ends.bend as Bq
import ../../Shader/proofs/code.bend as C
import ./lanes_lane_call.bend as Lc
import ./lanes_grows.bend as Gg9
import ./lanes_lane_named.bend as Lnm
import ./lanes_lane_quiet.bend as Lq
import ./lanes_lane.bend as Lx
import ../../Shader/proofs/meaning.bend as Me
import ../../Model/shared/memory.bend as Mm
import ./lanes_now.bend as N
import ./lanes_next_call.bend as Nc
import ./lanes_rest.bend as Rst
import ./lanes_state.bend as S
import ./lanes_stay_kind.bend as Skd
import ../../Shader/impl.bend as Shx
import ./lanes_decide_rests.bend as Dr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./lanes_inside_law.bend as I

def Mst() -> Data:
  Maybe<&2, Me.St>

def ends(+h: Lx.Here, +z: Me.St, +y: Me.St, +u: Me.St, +w: Me.St, +ds: S.Cells, +es: S.Cells, +b: S.All, +b2: S.All, +i: N.Far, r: Lq.Ready(h, y), +sv: I.Saves(h, y, w), +op: Lnm.Called.open(h, z, es, b2, i, w), +t: Skd.Turned(Some{ds}, Some{es}, h, C.St.bs(u)), +tk: Skd.Tasked(Some{ds}, Lx.Here.l(h), N.All.tasks(b), N.All.tasks(b2))) -> Skd.Ends(h, Some{ds}, b, u, y, w, b2, i):
  match r:
    case Tuple{+st, Tuple{Tuple{+k, Tuple{+lo, +mo}}, Tuple{+wt, Inl{+run}}}}:
      (Some{es}, ((Bq.open.with(h, z, es, b2, i, w, op), t), Inl{((Bq.works.on(h, y, st, run, (k, (lo, mo)), wt), Bq.new.on(False{}, h, z, y, w, es, b2, i, (k, lo), sv, op)), tk)}))
    case Tuple{_, Tuple{Tuple{+k, Tuple{+lo, _}}, Tuple{_, Inr{+run}}}}:
      (Some{es}, ((Bq.open.with(h, z, es, b2, i, w, op), t), Inr{(run, Bq.new.on(True{}, h, z, y, w, es, b2, i, (k, lo), sv, op))}))

def of(+h: Lx.Here, +z: Me.St, +z1: Me.St, +u: Me.St, +w: Me.St, +ds: S.Cells, +es: S.Cells, +b: S.All, +b2: S.All, +i: N.Far, me: N.Means(Lx.Here.t(h), b2), +op: Lnm.Called.open(h, z1, es, b2, i, w), +ec: {Lx.Does(Lc.After.code(), Lx.Here.n(h), z) == Lx.Does(Lc.Quiet.code(), Lx.Here.n(h), z1) : Mst()},
  +t: Skd.Turned(Some{ds}, Some{es}, h, C.St.bs(u)), +tk: Skd.Tasked(Some{ds}, Lx.Here.l(h), N.All.tasks(b), N.All.tasks(b2)), q: Bq.Quiet(h, z1, w)) -> Lnm.After.at(h, z, ds, b, u):
  (+y, (+r, (+k, +sv))) = q
  (y, (w, (b2, (i, (me, (Equal.trans(Mst(), Lx.Does(Lc.After.code(), Lx.Here.n(h), z), Lx.Does(Lc.Quiet.code(), Lx.Here.n(h), z1), Some{y}, ec, r), ends(h, z1, y, u, w, ds, es, b, b2, i, k, sv, op, t, tk)))))))

# The cells stay
# --------------

def on.self(+i: N.Far, t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +u: Mm.Buffers, +cs: S.Cells, h: Lc.On.with(Some{i}, t, l, w0, a, u, cs)) -> Rst.Cells.step(N.Prog.layout(Nc.Prog.of(t)), l, Nil{}, Nil{}, cs, cs):
  match t h:
    case N.Turn{+g, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{Tuple{Tuple{+f, _}, Tuple{Tuple{+o, +k}, _}}, _}, _}, _}}}}}:
      Dr.cells(N.Prog.layout(g), l, cs, f, o, k)

def off.self(+i: N.Far, t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +u: Mm.Buffers, +cs: S.Cells, h: Lc.Off.with(Some{i}, t, l, w0, a, u, cs)) -> Rst.Cells.step(N.Prog.layout(Nc.Prog.of(t)), l, Nil{}, Nil{}, cs, cs):
  match t h:
    case N.Turn{+g, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{Tuple{+f, _}, Tuple{Tuple{+o, +k}, _}}, _}, _}}}}:
      Dr.cells(N.Prog.layout(g), l, cs, f, o, k)

def self.step(+i: N.Far, +t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +u: Mm.Buffers, +cs: S.Cells, h: Gc.Alt(Lc.On.with(Some{i}, t, l, w0, a, u, cs), Lc.Off.with(Some{i}, t, l, w0, a, u, cs))) -> Rst.Cells.step(N.Prog.layout(Nc.Prog.of(t)), l, Nil{}, Nil{}, cs, cs):
  match h:
    case Inl{x}:
      on.self(i, t, l, w0, a, u, cs, x)
    case Inr{x}:
      off.self(i, t, l, w0, a, u, cs, x)

# LEMMA
def self(+h: Lx.Here, +z: Me.St, +cs: S.Cells, +b: S.All, +i: N.Far, +w: Me.St, +v: Mm.Buffers, op: Lnm.Called.open(h, z, cs, b, i, w)) -> Skd.Turned(Some{cs}, Some{cs}, h, v):
  match op:
    case Tuple{Tuple{_, Tuple{o, _}}, _}:
      Inr{(Nil{}, (Nil{}, (self.step(i, Lx.Here.t(h), Lx.Here.l(h), Lx.Here.w0(h), b, C.St.bs(w), cs, o), Gg9.grows.same(h, cs))))}

# LEMMA. u: what the lane would save at z if nothing more came, w: what it saves now. ds, b: the cells and the tasks of u, es, b2, i: those of w
def after(+c: Shx.Code, +h: Lx.Here, +z: Me.St, +z1: Me.St, +u: Me.St, +w: Me.St, +ds: S.Cells, +es: S.Cells, +b: S.All, +b2: S.All, +i: N.Far, +bd: Lc.Bound(h), me: N.Means(Lx.Here.t(h), b2), +v: Lnm.Called.vars(c, h, z1), +r: Lnm.Called.runs(h, z1, w), +op: Lnm.Called.open(h, z1, es, b2, i, w),
  +ec: {Lx.Does(Lc.After.code(), Lx.Here.n(h), z) == Lx.Does(Lc.Quiet.code(), Lx.Here.n(h), z1) : Mst()}, +e2: {Lx.Does(c, Lx.Here.n(h), z1) == Lx.Does(Lc.Quiet.code(), Lx.Here.n(h), z1) : Mst()}, +t: Skd.Turned(Some{ds}, Some{es}, h, C.St.bs(u)), +tk: Skd.Tasked(Some{ds}, Lx.Here.l(h), N.All.tasks(b), N.All.tasks(b2))) -> Lnm.After.at(h, z, ds, b, u):
  of(h, z, z1, u, w, ds, es, b, b2, i, me, op, ec, t, tk, Bq.ready(c, h, z1, w, es, b2, i, bd, v, r, op, e2))
