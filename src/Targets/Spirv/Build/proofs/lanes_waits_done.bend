# A lane that found no result: the whole pass and the save behind it
# =================================================================
#
# LEMMA mine: a lane with a task that it is about to leave. Its record has no result, and nobody gave its offer up; then the pass only reads, and the state is whole after it (Done). LEMMA gone: the same for a lane whose record nobody
# needs. Kept is what the mode of the group still has to say: from the save to After.open of ./lanes_lane.bend (./lanes_waits_on.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/again.bend as Ag
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/leave_end_text.bend as Et
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_after_at.bend as At
import ./lanes_give.bend as Gv
import ./lanes_kept_back.bend as Kb
import ./lanes_kept_same.bend as Ks
import ./lanes_known_on.bend as Ko
import ./lanes_lane.bend as La
import ./lanes_lane_vars.bend as Lv
import ./lanes_left_facts.bend as Fa
import ./lanes_left_found.bend as Lx
import ./lanes_left_law.bend as Ll
import ./lanes_left_pass.bend as Lp
import ./lanes_left_reads.bend as Ld
import ./lanes_left_which.bend as Lh
import ./lanes_left_ways_join.bend as Lj
import ./lanes_links.bend as Ln
import ./lanes_main.bend as M
import ./lanes_marks_shown.bend as Mk
import ./lanes_now.bend as N
import ./lanes_ready_moved.bend as Mv
import ./lanes_ready_save.bend as Sv
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rest_join.bend as Rj
import ./lanes_rest_off_but.bend as Rb
import ./lanes_rests_first.bend as F
import ./lanes_rests_regs.bend as Rr
import ./lanes_rests_slot.bend as Mw
import ./lanes_state.bend as S
import ./lanes_stay_ways.bend as Wz
import ./lanes_steps.bend as T
import ./lanes_waits_found.bend as Wf
import ./lanes_waits_now.bend as Wn
import ./lanes_waits_open.bend as O
import ./lanes_waits_rds.bend as Rd
import ./lanes_waits_ready.bend as Wr
import ./lanes_waits_save.bend as Ws

def Xs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Out() -> Data:
  Maybe<&2, Me.St>

# The words of control of one slice
# ---------------------------------

def ctl(+two: Nat, +l: Nat, +p: Nat, +x: U32, +u: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +hp: Gc.Le(1n+p, 128n), +vw: S.View.of(u, l, two, v), +ww: S.View.of(u, l, two, w), h: S.Control.is(v, Gr.U(p), x)) -> S.Control.is(w, Gr.U(p), x):
  Equal.trans(Mu(), Me.Read(w, 0, Gr.U(p)), Me.Read(u, 0, U32.add(Ko.Start(l, two), Gr.U(p))), Some{x}, Kb.in.view(w, u, l, two, p, Ws.in.size(two, p, hp), ww),
    Equal.trans(Mu(), Me.Read(u, 0, U32.add(Ko.Start(l, two), Gr.U(p))), Me.Read(v, 0, Gr.U(p)), Some{x}, Equal.sym(Mu(), Me.Read(v, 0, Gr.U(p)), Me.Read(u, 0, U32.add(Ko.Start(l, two), Gr.U(p))), Kb.in.view(v, u, l, two, p, Ws.in.size(two, p, hp), vw)), h))

def Holds.word(+v: Mm.Buffers, +p: Nat) -> Data:
  Hp.Ex(U32, x => S.Control.is(v, Gr.U(p), x))

def word.of(+two: Nat, +l: Nat, +p: Nat, +cs: Mm.Buffers, +v: Mm.Buffers, +g: {Me.Read(v, 0, Gr.U(p)) == Me.Read(cs, 0, U32.add(Ln.Start(l, two), Gr.U(p))) : Mu()}, h: Sigma<&2, &2, U32, x => {Me.Read(cs, 0, U32.add(Ln.Start(l, two), Gr.U(p))) == Some{x} : Mu()}>) -> Holds.word(v, p):
  match h:
    case Tuple{+x, +e}:
      (x, Equal.trans(Mu(), Me.Read(v, 0, Gr.U(p)), Me.Read(cs, 0, U32.add(Ln.Start(l, two), Gr.U(p))), Some{x}, g, e))

def word(+two: Nat, +l: Nat, +p: Nat, +cs: Mm.Buffers, +v: Mm.Buffers, +hp: Gc.Le(1n+p, 128n), sm: Sw.Small(two), +vw: S.View.of(cs, l, two, v), vv: S.View.of(cs, l, two, v)) -> Holds.word(v, p):
  match sm vv:
    case Tuple{+f, +g} Tuple{+w, Tuple{+s, +o}}:
      word.of(two, l, p, cs, v, Kb.in.view(v, cs, l, two, p, Ws.in.size(two, p, hp), vw), Sw.there.word(v, cs, cs, Ln.Start(l, two), Sl.Slice.size(two), p, f, g, Ws.in.size(two, p, hp), w, s, {==}))

def saved.of(+v: Mm.Buffers, a: Holds.word(v, 6n), b: Holds.word(v, 7n), c: Holds.word(v, 8n), d: Holds.word(v, 9n), e: Holds.word(v, 10n)) -> Hp.Ex(S.Cpu, z => S.Cpu.saved(z, v)):
  match a b c d e:
    case Tuple{+x6, +h6} Tuple{+x7, +h7} Tuple{+x8, +h8} Tuple{+x9, +h9} Tuple{+x0, +h0}:
      (S.Cpu{x6, x7, x8, x9, x0}, (h6, (h7, (h8, (h9, h0)))))

# whatever a slice holds, it holds a processor
def saved(+two: Nat, +l: Nat, +cs: Mm.Buffers, +v: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(cs, l, two, v)) -> Hp.Ex(S.Cpu, z => S.Cpu.saved(z, v)):
  saved.of(v, word(two, l, 6n, cs, v, {==}, sm, vw, vw), word(two, l, 7n, cs, v, {==}, sm, vw, vw), word(two, l, 8n, cs, v, {==}, sm, vw, vw), word(two, l, 9n, cs, v, {==}, sm, vw, vw), word(two, l, 10n, cs, v, {==}, sm, vw, vw))

# A task that no lane leaves
# --------------------------

def not.yes(+b: Bool, +h: {b == False{} : Bool}) -> S.Yes(Bool.not(b)):
  %Equal.sym(Bool, b, False{}, h) : S.Yes(Bool.not(_))
  {==}

def none.own(ts: Re.Tasks(), +ix: Maybe<&2, N.Far>, +t: N.Turn, +k: Nat, +n: Nat, +said: Re.Nats(), +cl: S.Cells, +w: Mm.Buffers, +h: {S.Nats.has(S.Tasks.lanes(ts), 1n+k) == False{} : Bool}) -> Al.Tasks.own(ix, Gv.Tasks.give(1n+k, n, ts), 1n+k, t, said, cl, w):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{S.Task{+ow, S.Hand.runs{+j}, +p, +es}, +rest} +h:
      (Inl{not.yes(S.Nats.has([j], 1n+k), Rj.nat.left([j], S.Tasks.lanes(rest), 1n+k, h))}, none.own(rest, ix, t, k, n, said, cl, w, Rb.nat.right([j], S.Tasks.lanes(rest), 1n+k, h)))
    case Con{S.Task{+ow, S.Hand.leaves{+j}, +p, +es}, +rest} +h:
      (Inl{not.yes(S.Nats.has([j], 1n+k), Rj.nat.left([j], S.Tasks.lanes(rest), 1n+k, h))}, none.own(rest, ix, t, k, n, said, cl, w, Rb.nat.right([j], S.Tasks.lanes(rest), 1n+k, h)))
    case Con{S.Task{+ow, S.Hand.parks{}, +p, +es}, +rest} +h:
      (Inl{{==}}, none.own(rest, ix, t, k, n, said, cl, w, h))
    case Con{S.Task{+ow, S.Hand.left{}, +p, +es}, +rest} +h:
      (Inl{{==}}, none.own(rest, ix, t, k, n, said, cl, w, h))

# What comes out
# --------------

# ts: the tasks that the state speaks of, and ix what it knows of the offers that wait
def Kept(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ix: Maybe<&2, N.Far>, +ts: Re.Tasks(), +cl: S.Cells) -> Type:
  @+w: Mm.Buffers -> Mw.Moved(N.Prog.two(g), 1n+k, cs, w) -> F.Keep(g, k, cl, cs, w) -> (@+n: Nat -> Al.Tasks.own(ix, Gv.Tasks.give(1n+k, n, ts), 1n+k, O.T(g, q, s, c, e, wd), S.Said.ids(N.All.said(a)), cl, w)) -> At.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Some{cl}, cs, w)

def Done(+h: La.Here, +vs: Xs(), +bs: Mm.Buffers, +wc: Wz.Cells(), +u0: Mm.Buffers) -> Type:
  Sigma<&2, &1, Xs(), zs => Gc.And({Me.Code.run(Pa.Pass(), La.Here.n(h), 0, 0, vs, bs) == Some{Me.St{zs, bs}} : Out()}, Bt.Vars.has(zs, Ma.Run(), 0)) & Ll.Now(False{}, h, Me.St{zs, bs}, wc, u0)>

# The state after the pass
# ------------------------

def closes(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ix: Maybe<&2, N.Far>, +ts: Re.Tasks(), +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, +rv: U32, +zs: Xs(), +ro: Re.Room(N.Prog.two(g)), +l64: Gc.Le(2n+k, 64n), +tw: Sv.Twin(cs, bs), +ep: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), +kn: La.Known(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs}), +rs: Ag.Still(G.Group.slice(Ma.Machine.resume(G.V(G.Turns()))), Gr.U(1n+k), vs, bs), +s0: S.Control.is(v, 0, 0), +en: Le.Enough(vs), +ln: {List.length(&2, U32, zs) == List.length(&2, U32, vs) : Nat}, ba: Lj.Base(g, c, e, k, cl, cs, tn, vs, bs, v, p, f, w, bw, xs, i, id), +go: {Me.Code.run(Pa.Pass(), Gr.U(1n+k), 0, 0, vs, bs) == Some{Me.St{zs, bs}} : Out()}, +r0: Bt.Vars.has(zs, Ma.Run(), 0), +fn: Ws.Fin(k, N.Prog.two(g), tn, Bool.not(c), p, i, rv, v, vs, zs),
  sv: Wn.After(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), zs, bs, Some{cl}, cs)) -> Done(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, Some{cl}, cs):
  match ba:
    case Tuple{+ks, Tuple{+dc, Tuple{Tuple{+hp, _}, Tuple{_, Tuple{+vw, _}}}}}:
      (zs, ((go, r0), Wn.now(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, cl, tn, p, i, rv, v, zs, en, ln, ks, hp, ep, vw, s0, dc, kn, fn, sv)))

# The registers
# -------------

def base(+l: Nat, +two: Nat, +tn: U32, +vs: Xs(), h: L.Has.all(Lv.Where(l, two, tn), vs)) -> Gc.And(Bt.Vars.has(vs, G.Base(), Ko.Start(l, two)), Gc.And(Bt.Vars.has(vs, G.Turns(), tn), Bt.Vars.has(vs, Ma.Two(), Gr.U(two)))):
  match h:
    case Tuple{_, Tuple{+x, Tuple{+y, Tuple{+z, _}}}}:
      (x, (y, z))

def wheres(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +vs: Xs(), +bs: Mm.Buffers, h: Fa.Decided(k, two, tn, b, vs, bs)) -> Gc.And(Gc.And(Le.Enough(vs), {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Mu()}), Gc.And(Bt.Vars.has(vs, G.Base(), Ko.Start(1n+k, two)), Gc.And(Bt.Vars.has(vs, G.Turns(), tn), Bt.Vars.has(vs, Ma.Two(), Gr.U(two))))):
  match h:
    case Tuple{Tuple{+en, Tuple{+sl, +sm}}, Tuple{_, Tuple{_, Tuple{Tuple{+c2, +c4}, Tuple{+hf, _}}}}}:
      ((en, c4), base(1n+k, two, tn, vs, Lv.placed(1n+k, vs, bs, two, tn, sl, Le.room(vs, en), c2, c4, hf)))

def regs(+z: S.Cpu, +k: Nat, +two: Nat, +tn: U32, +vs: Xs(), +bs: Mm.Buffers, +rd: Rr.Reads(z, bs, Ko.Start(1n+k, two)), +nz: S.Placed(z), +rs: Ag.Still(G.Group.slice(Ma.Machine.resume(G.V(G.Turns()))), Gr.U(1n+k), vs, bs),
  h: Gc.And(Gc.And(Le.Enough(vs), {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Mu()}), Gc.And(Bt.Vars.has(vs, G.Base(), Ko.Start(1n+k, two)), Gc.And(Bt.Vars.has(vs, G.Turns(), tn), Bt.Vars.has(vs, Ma.Two(), Gr.U(two)))))) -> Rr.Regs(z, vs):
  match h:
    case Tuple{Tuple{+en, +c4}, Tuple{+x, Tuple{+y, +t}}}:
      Rr.regs(z, Ko.Start(1n+k, two), tn, Gr.U(two), Gr.U(1n+k), vs, bs, Le.room(vs, en), x, y, t, c4, rd, nz, rs)

def low(+z: S.Cpu, +k: Nat, +two: Nat, +tn: U32, +vs: Xs(), +bs: Mm.Buffers, +rd: Rr.Reads(z, bs, Ko.Start(1n+k, two)), +rs: Ag.Still(G.Group.slice(Ma.Machine.resume(G.V(G.Turns()))), Gr.U(1n+k), vs, bs),
  h: Gc.And(Gc.And(Le.Enough(vs), {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Mu()}), Gc.And(Bt.Vars.has(vs, G.Base(), Ko.Start(1n+k, two)), Gc.And(Bt.Vars.has(vs, G.Turns(), tn), Bt.Vars.has(vs, Ma.Two(), Gr.U(two)))))) -> Rr.Two.regs(z, vs):
  match h:
    case Tuple{Tuple{+en, +c4}, Tuple{+x, Tuple{+y, +t}}}:
      Rr.low(z, Ko.Start(1n+k, two), tn, Gr.U(two), Gr.U(1n+k), vs, bs, Le.room(vs, en), x, y, t, c4, rd, rs)

# The pass
# --------

def vars(+h: La.Here, +vs: Xs(), +bs: Mm.Buffers, kn: La.Known(h, Me.St{vs, bs})) -> Bt.Vars.has(vs, G.Vars(), T.D(vs, G.Vars())):
  match kn:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{+hv, _}}}}:
      %Equal.sym(U32, T.D(vs, G.Vars()), Gr.U(M.Turn.w(La.Here.t(h))), Ws.d(vs, G.Vars(), Gr.U(M.Turn.w(La.Here.t(h))), hv)) : Bt.Vars.has(vs, G.Vars(), _)
      hv

def pass(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ix: Maybe<&2, N.Far>, +ts: Re.Tasks(), +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, +sa: U32, +lf: Bool, +t: U32, +y: U32, +kn: La.Known(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs}), ba: Lj.Base(g, c, e, k, cl, cs, tn, vs, bs, v, p, f, w, bw, xs, i, id), +hs: {Me.Read(v, 0, G.Reg.start()) == Some{sa} : Mu()}, +rc: Lx.Record(cs, id, Bool.not(c), y, lf, t), +hq: {(Et.Here(Gr.U(1n+k), w) && lf) == False{} : Bool}) -> Wf.Rested(k, N.Prog.two(g), tn, Bool.not(c), p, i, f, w, lf, y, t, id, bw, e, xs, sa, v, vs, bs, cs):
  match ba:
    case Tuple{+ks, Tuple{+dc, Tuple{+fs, Tuple{+bo, +st}}}}:
      Wf.rested(k, N.Prog.two(g), tn, Bool.not(c), p, f, w, i, id, bw, e, xs, sa, lf, t, y, vs, bs, cs, v, N.Prog.layout(g), cl, ks, dc, fs, bo, hs, st, rc, vars(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, kn), hq)

# A lane with a task
# ------------------

def mine.ends(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ix: Maybe<&2, N.Far>, +ts: Re.Tasks(), +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, +rv: U32, +zs: Xs(), +ro: Re.Room(N.Prog.two(g)), +l64: Gc.Le(2n+k, 64n), +tw: Sv.Twin(cs, bs), +ep: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), +kn: La.Known(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs}), +rs: Ag.Still(G.Group.slice(Ma.Machine.resume(G.V(G.Turns()))), Gr.U(1n+k), vs, bs), +s0: S.Control.is(v, 0, 0), +en: Le.Enough(vs), +ln: {List.length(&2, U32, zs) == List.length(&2, U32, vs) : Nat}, +ba: Lj.Base(g, c, e, k, cl, cs, tn, vs, bs, v, p, f, w, bw, xs, i, id), +go: {Me.Code.run(Pa.Pass(), Gr.U(1n+k), 0, 0, vs, bs) == Some{Me.St{zs, bs}} : Out()}, +r0: Bt.Vars.has(zs, Ma.Run(), 0), +fn: Ws.Fin(k, N.Prog.two(g), tn, Bool.not(c), p, i, rv, v, vs, zs),
  +sm: Sw.Small(N.Prog.two(g)), +sy: Lh.Says(cs, N.Prog.two(g), 1n+k), +rw: Mv.Rds(ts, 1n+k, rv, S.Said.ids(N.All.said(a))), +tf: N.Tasks.now.far(ix, ts, O.T(g, q, s, c, e, wd), 1n+k, S.Said.ids(N.All.said(a)), cl, cs), op: Kept(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, ix, ts, cl), h: Ws.Saves(g, k, cl, zs, rv, cs, bs)) -> Done(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, Some{cl}, cs):
  match h:
    case Tuple{+y, Tuple{+run, Tuple{+mv, +kp}}}:
      closes(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, ix, ts, cl, tn, v, p, f, w, bw, xs, i, id, rv, zs, ro, l64, tw, ep, kn, rs, s0, en, ln, ba, go, r0, fn, (y, (run, op(C.St.bs(y), Mw.wide(N.Prog.two(g), 1n+k, rv, cs, C.St.bs(y), mv), kp, n => Mv.own(ts, ix, g, q, s, c, e, wd, 1n+k, n, S.Said.ids(N.All.said(a)), cl, k, rv, cs, C.St.bs(y), sm, sy, mv, rw, tf)))))

def mine.saves(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ix: Maybe<&2, N.Far>, +ts: Re.Tasks(), +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, +rv: U32, +zs: Xs(), +ro: Re.Room(N.Prog.two(g)), +l64: Gc.Le(2n+k, 64n), +tw: Sv.Twin(cs, bs), +ep: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), +kn: La.Known(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs}), +rs: Ag.Still(G.Group.slice(Ma.Machine.resume(G.V(G.Turns()))), Gr.U(1n+k), vs, bs), +s0: S.Control.is(v, 0, 0), +en: Le.Enough(vs), +ln: {List.length(&2, U32, zs) == List.length(&2, U32, vs) : Nat}, +ba: Lj.Base(g, c, e, k, cl, cs, tn, vs, bs, v, p, f, w, bw, xs, i, id), +go: {Me.Code.run(Pa.Pass(), Gr.U(1n+k), 0, 0, vs, bs) == Some{Me.St{zs, bs}} : Out()}, +r0: Bt.Vars.has(zs, Ma.Run(), 0), +fn: Ws.Fin(k, N.Prog.two(g), tn, Bool.not(c), p, i, rv, v, vs, zs),
  cp: Lj.Cpu(cs, 1n+k, N.Prog.two(g)), bb: Lj.Base(g, c, e, k, cl, cs, tn, vs, bs, v, p, f, w, bw, xs, i, id)) -> Ws.Saves(g, k, cl, zs, rv, cs, bs):
  match cp bb:
    case Tuple{+v1, Tuple{+vw1, Tuple{+be, Tuple{+z, Tuple{+sv, +nz}}}}} Tuple{+ks, Tuple{+dc, Tuple{_, Tuple{_, Tuple{+vw, Tuple{Tuple{_, Tuple{Tuple{+a20, +a44}, _}}, _}}}}}}:
      +kc = {Ks.flip(bs, cs, ks) : Ks.Same(cs, bs)}
      +rd = {Ws.reads(z, N.Prog.two(g), 1n+k, cs, bs, v1, kc, vw1, sv) : Rr.Reads(z, bs, Ko.Start(1n+k, N.Prog.two(g)))}
      Ws.mine(z, g, k, cl, tn, Bool.not(c), p, i, rv, cs, bs, v, vs, zs, l64, ro, tw, kc, vw, s0, a20, a44, Ws.below.move(N.Prog.two(g), 1n+k, cs, v1, v, vw1, vw, be), Lp.many(vs, zs, en, ln), rd, regs(z, k, N.Prog.two(g), tn, vs, bs, rd, nz, rs, wheres(k, N.Prog.two(g), tn, Bool.not(c), vs, bs, dc)), fn)

def found(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ix: Maybe<&2, N.Far>, +ts: Re.Tasks(), +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, +y: U32, +lf: Bool, +t: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +sm: Sw.Small(N.Prog.two(g)), +st: Rd.State(a, g, cl, cs), sx: Rd.State(a, g, cl, cs), +to: Wr.Tolds(v, N.Prog.two(g), cs, Bool.not(c), Gr.U(1n+i), v0, v1, v2, v3, v4, v5, v6, v7), rc: Lx.Record(cs, id, Bool.not(c), y, lf, t), ba: Lj.Base(g, c, e, k, cl, cs, tn, vs, bs, v, p, f, w, bw, xs, i, id)) -> Rd.Found(N.Prog.two(g), 1n+k, i, id, Bool.not(c), cs, v, v0, v1, v2, v3, v4, v5, v6, v7):
  match sx rc ba:
    case Tuple{+nt, _} Tuple{+r2, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+vw, Tuple{Tuple{Tuple{+h8, _}, Tuple{Tuple{+a20, _}, Tuple{+hi, Tuple{+sp, _}}}}, _}}}}}}:
      ((sm, vw), ((Mk.link.of(cs, 1n+k, N.Prog.two(g), v, 20n, 20, Gr.U(1n+i), sm, vw, {==}, a20), (Mk.link.of(cs, 1n+k, N.Prog.two(g), v, Mk.Rec(i), Gr.U(Mk.Rec(i)), S.Bytes(id), sm, vw, {==}, hi), h8)), ((Rd.near(cl, N.Prog.layout(g), a, cs, id, nt, sp), Rd.silent(Bool.not(c), cs, id, r2)), to)))

def mine.of(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ix: Maybe<&2, N.Far>, +ts: Re.Tasks(), +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, +sa: U32, +lf: Bool, +t: U32, +y: U32, +ro: Re.Room(N.Prog.two(g)), +l64: Gc.Le(2n+k, 64n), +tw: Sv.Twin(cs, bs), +ep: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), +kn: La.Known(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs}), +rs: Ag.Still(G.Group.slice(Ma.Machine.resume(G.V(G.Turns()))), Gr.U(1n+k), vs, bs), +s0: S.Control.is(v, 0, 0), +ba: Lj.Base(g, c, e, k, cl, cs, tn, vs, bs, v, p, f, w, bw, xs, i, id), +rc: Lx.Record(cs, id, Bool.not(c), y, lf, t),
  +sm: Sw.Small(N.Prog.two(g)), +sy: Lh.Says(cs, N.Prog.two(g), 1n+k), +st: Rd.State(a, g, cl, cs), +ia: Rd.All.in(ts, N.All.tasks(a)), +cp: Lj.Cpu(cs, 1n+k, N.Prog.two(g)), +tf: N.Tasks.now.far(ix, ts, O.T(g, q, s, c, e, wd), 1n+k, S.Said.ids(N.All.said(a)), cl, cs), op: Kept(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, ix, ts, cl), h: Wf.Rested(k, N.Prog.two(g), tn, Bool.not(c), p, i, f, w, lf, y, t, id, bw, e, xs, sa, v, vs, bs, cs)) -> Done(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, Some{cl}, cs):
  match h:
    case Tuple{+v0, Tuple{+v1, Tuple{+v2, Tuple{+v3, Tuple{+v4, Tuple{+v5, Tuple{+v6, Tuple{+v7, Tuple{Tuple{+zs, Tuple{+go, Tuple{Tuple{+en, Tuple{+r0, +ln}}, +fn}}}, +to}}}}}}}}}:
      +rv = Rd.Results(N.Prog.two(g), i, v, v0, v1, v2, v3, v4, v5, v6, v7)
      mine.ends(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, ix, ts, cl, tn, v, p, f, w, bw, xs, i, id, rv, zs, ro, l64, tw, ep, kn, rs, s0, en, ln, ba, go, r0, fn, sm, sy, Rd.rds(ts, ix, g, q, s, c, e, wd, 1n+k, a, cl, cs, k, i, id, Bool.not(c), v, v0, v1, v2, v3, v4, v5, v6, v7, sy, st, found(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, ix, ts, cl, tn, v, p, f, w, bw, xs, i, id, y, lf, t, v0, v1, v2, v3, v4, v5, v6, v7, sm, st, st, to, rc, ba), ia, tf), tf, op,
        mine.saves(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, ix, ts, cl, tn, v, p, f, w, bw, xs, i, id, rv, zs, ro, l64, tw, ep, kn, rs, s0, en, ln, ba, go, r0, fn, cp, ba))

# LEMMA
def mine(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ix: Maybe<&2, N.Far>, +ts: Re.Tasks(), +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, +sa: U32, +lf: Bool, +t: U32, +y: U32, +ro: Re.Room(N.Prog.two(g)), +l64: Gc.Le(2n+k, 64n), +tw: Sv.Twin(cs, bs), +ep: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), +kn: La.Known(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs}), +rs: Ag.Still(G.Group.slice(Ma.Machine.resume(G.V(G.Turns()))), Gr.U(1n+k), vs, bs), +s0: S.Control.is(v, 0, 0), +ba: Lj.Base(g, c, e, k, cl, cs, tn, vs, bs, v, p, f, w, bw, xs, i, id), +hs: {Me.Read(v, 0, G.Reg.start()) == Some{sa} : Mu()}, +rc: Lx.Record(cs, id, Bool.not(c), y, lf, t), +hq: {(Et.Here(Gr.U(1n+k), w) && lf) == False{} : Bool},
  +sm: Sw.Small(N.Prog.two(g)), +sy: Lh.Says(cs, N.Prog.two(g), 1n+k), +st: Rd.State(a, g, cl, cs), +ia: Rd.All.in(ts, N.All.tasks(a)), +cp: Lj.Cpu(cs, 1n+k, N.Prog.two(g)), +tf: N.Tasks.now.far(ix, ts, O.T(g, q, s, c, e, wd), 1n+k, S.Said.ids(N.All.said(a)), cl, cs), op: Kept(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, ix, ts, cl)) -> Done(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, Some{cl}, cs):
  mine.of(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, ix, ts, cl, tn, v, p, f, w, bw, xs, i, id, sa, lf, t, y, ro, l64, tw, ep, kn, rs, s0, ba, rc, sm, sy, st, ia, cp, tf, op, pass(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, ix, ts, cl, tn, v, p, f, w, bw, xs, i, id, sa, lf, t, y, kn, ba, hs, rc, hq))

# A lane without a task
# ---------------------

def gone.saves(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ix: Maybe<&2, N.Far>, +ts: Re.Tasks(), +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, +rv: U32, +zs: Xs(), +ro: Re.Room(N.Prog.two(g)), +l64: Gc.Le(2n+k, 64n), +tw: Sv.Twin(cs, bs), +ep: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), +kn: La.Known(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs}), +rs: Ag.Still(G.Group.slice(Ma.Machine.resume(G.V(G.Turns()))), Gr.U(1n+k), vs, bs), +s0: S.Control.is(v, 0, 0), +en: Le.Enough(vs), +ln: {List.length(&2, U32, zs) == List.length(&2, U32, vs) : Nat}, +fn: Ws.Fin(k, N.Prog.two(g), tn, Bool.not(c), p, i, rv, v, vs, zs), +be: Lj.Below(N.Prog.two(g), v), cp: Hp.Ex(S.Cpu, z => S.Cpu.saved(z, v)), bb: Lj.Base(g, c, e, k, cl, cs, tn, vs, bs, v, p, f, w, bw, xs, i, id)) -> Ws.Gives(g, k, cl, zs, cs, bs):
  match cp bb:
    case Tuple{+z, +sv} Tuple{+ks, Tuple{+dc, Tuple{_, Tuple{_, Tuple{+vw, Tuple{Tuple{_, Tuple{Tuple{+a20, +a44}, _}}, _}}}}}}:
      +kc = {Ks.flip(bs, cs, ks) : Ks.Same(cs, bs)}
      +rd = {Ws.reads(z, N.Prog.two(g), 1n+k, cs, bs, v, kc, vw, sv) : Rr.Reads(z, bs, Ko.Start(1n+k, N.Prog.two(g)))}
      Ws.gone(z, g, k, cl, tn, Bool.not(c), p, i, rv, cs, bs, v, vs, zs, l64, ro, tw, kc, vw, s0, a20, a44, be, Lp.many(vs, zs, en, ln), rd, low(z, k, N.Prog.two(g), tn, vs, bs, rd, rs, wheres(k, N.Prog.two(g), tn, Bool.not(c), vs, bs, dc)), fn)

def gone.ends(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ix: Maybe<&2, N.Far>, +ts: Re.Tasks(), +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, +rv: U32, +zs: Xs(), +ro: Re.Room(N.Prog.two(g)), +l64: Gc.Le(2n+k, 64n), +tw: Sv.Twin(cs, bs), +ep: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), +kn: La.Known(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs}), +rs: Ag.Still(G.Group.slice(Ma.Machine.resume(G.V(G.Turns()))), Gr.U(1n+k), vs, bs), +s0: S.Control.is(v, 0, 0), +en: Le.Enough(vs), +ln: {List.length(&2, U32, zs) == List.length(&2, U32, vs) : Nat}, +ba: Lj.Base(g, c, e, k, cl, cs, tn, vs, bs, v, p, f, w, bw, xs, i, id), +go: {Me.Code.run(Pa.Pass(), Gr.U(1n+k), 0, 0, vs, bs) == Some{Me.St{zs, bs}} : Out()}, +r0: Bt.Vars.has(zs, Ma.Run(), 0), +fn: Ws.Fin(k, N.Prog.two(g), tn, Bool.not(c), p, i, rv, v, vs, zs),
  +no: {S.Nats.has(S.Tasks.lanes(ts), 1n+k) == False{} : Bool}, op: Kept(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, ix, ts, cl), h: Ws.Gives(g, k, cl, zs, cs, bs)) -> Done(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, Some{cl}, cs):
  match h:
    case Tuple{+y, Tuple{+run, Tuple{+mv, +kp}}}:
      closes(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, ix, ts, cl, tn, v, p, f, w, bw, xs, i, id, rv, zs, ro, l64, tw, ep, kn, rs, s0, en, ln, ba, go, r0, fn, (y, (run, op(C.St.bs(y), mv, kp, n => none.own(ts, ix, O.T(g, q, s, c, e, wd), k, n, S.Said.ids(N.All.said(a)), cl, C.St.bs(y), no)))))

def gone.of(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ix: Maybe<&2, N.Far>, +ts: Re.Tasks(), +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, +sa: U32, +lf: Bool, +t: U32, +y: U32, +ro: Re.Room(N.Prog.two(g)), +l64: Gc.Le(2n+k, 64n), +tw: Sv.Twin(cs, bs), +ep: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), +kn: La.Known(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs}), +rs: Ag.Still(G.Group.slice(Ma.Machine.resume(G.V(G.Turns()))), Gr.U(1n+k), vs, bs), +s0: S.Control.is(v, 0, 0), +ba: Lj.Base(g, c, e, k, cl, cs, tn, vs, bs, v, p, f, w, bw, xs, i, id), +be: Lj.Below(N.Prog.two(g), v), +cp: Hp.Ex(S.Cpu, z => S.Cpu.saved(z, v)), +no: {S.Nats.has(S.Tasks.lanes(ts), 1n+k) == False{} : Bool}, op: Kept(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, ix, ts, cl), h: Wf.Rested(k, N.Prog.two(g), tn, Bool.not(c), p, i, f, w, lf, y, t, id, bw, e, xs, sa, v, vs, bs, cs)) -> Done(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, Some{cl}, cs):
  match h:
    case Tuple{+v0, Tuple{+v1, Tuple{+v2, Tuple{+v3, Tuple{+v4, Tuple{+v5, Tuple{+v6, Tuple{+v7, Tuple{Tuple{+zs, Tuple{+go, Tuple{Tuple{+en, Tuple{+r0, +ln}}, +fn}}}, _}}}}}}}}}:
      +rv = Rd.Results(N.Prog.two(g), i, v, v0, v1, v2, v3, v4, v5, v6, v7)
      gone.ends(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, ix, ts, cl, tn, v, p, f, w, bw, xs, i, id, rv, zs, ro, l64, tw, ep, kn, rs, s0, en, ln, ba, go, r0, fn, no, op, gone.saves(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, ix, ts, cl, tn, v, p, f, w, bw, xs, i, id, rv, zs, ro, l64, tw, ep, kn, rs, s0, en, ln, fn, be, cp, ba))

def below(+two: Nat, +v: Mm.Buffers, h: N.Offers.none(two, v)) -> Lj.Below(two, v):
  match h:
    case Tuple{+x, Tuple{+y, Tuple{+a, Tuple{+b, Tuple{+le, _}}}}}:
      (x, (y, ((a, b), le)))

def view(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ix: Maybe<&2, N.Far>, +ts: Re.Tasks(), +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, ba: Lj.Base(g, c, e, k, cl, cs, tn, vs, bs, v, p, f, w, bw, xs, i, id)) -> S.View.of(cs, 1n+k, N.Prog.two(g), v):
  match ba:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+vw, _}}}}}:
      vw

# LEMMA
def gone(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ix: Maybe<&2, N.Far>, +ts: Re.Tasks(), +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, +sa: U32, +lf: Bool, +t: U32, +y: U32, +ro: Re.Room(N.Prog.two(g)), +l64: Gc.Le(2n+k, 64n), +tw: Sv.Twin(cs, bs), +ep: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), +kn: La.Known(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs}), +rs: Ag.Still(G.Group.slice(Ma.Machine.resume(G.V(G.Turns()))), Gr.U(1n+k), vs, bs), +s0: S.Control.is(v, 0, 0), +ba: Lj.Base(g, c, e, k, cl, cs, tn, vs, bs, v, p, f, w, bw, xs, i, id), +hs: {Me.Read(v, 0, G.Reg.start()) == Some{sa} : Mu()}, +rc: Lx.Record(cs, id, Bool.not(c), y, lf, t), +hq: {(Et.Here(Gr.U(1n+k), w) && lf) == False{} : Bool},
  +sm: Sw.Small(N.Prog.two(g)), +on: N.Offers.none(N.Prog.two(g), v), +no: {S.Nats.has(S.Tasks.lanes(ts), 1n+k) == False{} : Bool}, op: Kept(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, ix, ts, cl)) -> Done(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, Some{cl}, cs):
  gone.of(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, ix, ts, cl, tn, v, p, f, w, bw, xs, i, id, sa, lf, t, y, ro, l64, tw, ep, kn, rs, s0, ba, below(N.Prog.two(g), v, on), saved(N.Prog.two(g), 1n+k, cs, v, sm, view(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, ix, ts, cl, tn, v, p, f, w, bw, xs, i, id, ba)), no, op, pass(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, ix, ts, cl, tn, v, p, f, w, bw, xs, i, id, sa, lf, t, y, kn, ba, hs, rc, hq))
