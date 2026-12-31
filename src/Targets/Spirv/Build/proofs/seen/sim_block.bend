# sim_block.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ./sim_code.bend as C9Q0
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Select/proofs/sim_entry.bend as E
import ../../../../../Compiler/Select/proofs/own/sim_entry.bend as EQ
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../shared/roles/proofs/any/fine.bend as Hv
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/own/frames_good.bend as SgQ
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../lane/sim_spec.bend as Ss9Q
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ./walk_start.bend as Wk9Q0
import ../../../../../Compiler/Select/proofs/found.bend as Fo
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/walk_start.bend as Wk
import ../../../../../Compiler/Select/proofs/walks.bend as Ws

def plain.body(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +left: Nat, +w: Fl.Way, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +f: Nt.Fn, +gf: Ss.T(SgQ.Frames.good(own9, fs)), +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), +suits: Ss.T(Ss.Way.suits(w, vs)), +c: Fl.Code, +fits: Ss.T(Fl.Code.fits(c, left)), +p: Nat, +h2: Ss.Here, +ws2: List<&2, Nt.Wd>, live2: SsQ.Here.live(own9, x, h2), space2: Ss.Here.room(h2, Fl.Code.room(c)), all2: SsQ.Here.all(own9, h2, Re.Block.trees(w, f, vs, fs), ws2)) ->
  Ss9Q.Ends(own9, gs, h2, x, Sn.Code.steps(x), 1n, p, Fl.Step.next{Fl.State{c, vs, fs}}, Gv9.Leg.run(own9, p, Sn.Gen.code(E.Way.gen(w, Fl.Val.length(vs), c)), ws2, SsQ.Here.state(own9, h2), gs)):
  C9Q0.code.sim(own9, gs, ag, c, left, x, fine, p, fits, Sp.Pt{E.Way.env(w, Fl.Val.length(vs)), E.Way.frame(w, Fl.Val.length(vs)), E.Way.words(w, Fl.Val.length(vs)), ws2, h2, vs, fs}, EQ.start(own9, w, vs, x, Fl.Code.room(c), h2, live2, space2, fs, gf, f, ws2, good, suits, all2))

def fast.body(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +left: Nat, +t: Ws.New, +blks: Fo.Blks(t, Ss.Fix.bs(x)), +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +f: Nt.Fn, +gf: Ss.T(SgQ.Frames.good(own9, fs)), +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), +suits: Ss.T(Ss.Way.suits(Fl.Way.run{}, vs)), +c: Fl.Code, +find: Fo.In(Ss.Fix.bs(x), Fl.Block{f, Fl.Way.run{}, Fl.Val.length(vs), c}), +eb: {Fl.Block{f, Fl.Way.run{}, Fl.Val.length(vs), c} == Ws.Start(t) : Fl.Block}, +fits: Ss.T(Fl.Code.fits(c, left)), +p: Nat, +h2: Ss.Here, +ws2: List<&2, Nt.Wd>, +live2: SsQ.Here.live(own9, x, h2), space2: Ss.Here.room(h2, Fl.Code.room(c)), +all2: SsQ.Here.all(own9, h2, Re.Block.trees(Fl.Way.run{}, f, vs, fs), ws2)) ->
  Ss9Q.Ends(own9, gs, h2, x, Sn.Code.steps(x), 1n, p, Fl.Step.next{Fl.State{c, vs, fs}}, Gv9.Leg.run(own9, p, Sl.New.fast(Wk.Slow(c, Fl.Val.length(vs), 1n+Fl.Val.length(vs)), Wk.Slow(c, Fl.Val.length(vs), 2n+Fl.Val.length(vs))), ws2, SsQ.Here.state(own9, h2), gs)):
  Wk9Q0.fast(own9, gs, ag, t, x, fine, left, p, h2, live2, blks, f, Fl.Val.length(vs), c, find, eb, fits, fs, gf, vs, ws2, EQ.start(own9, Fl.Way.run{}, vs, x, Fl.Code.room(c), h2, live2, space2, fs, gf, f, ws2, good, suits, all2), good, {==}, all2)
