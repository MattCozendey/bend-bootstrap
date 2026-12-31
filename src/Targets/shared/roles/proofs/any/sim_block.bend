# sim_block.bend of Compiler/Select/proofs, for each list gs of functions that has those of fine.bend. Made by a script

import Base
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../../Compiler/Select/proofs/sim_entry.bend as E
import ../../../../../Compiler/Select/proofs/walk_start.bend as Wk
import ../../../../../Compiler/Select/proofs/walks.bend as Ws
import ../../../../../Compiler/Select/proofs/found.bend as Fo
import ./sim_code.bend as C9
import ./sim_spec.bend as Ss9
import ./site.bend as Kx
import ./walk_start.bend as Wk9
import ../closed.bend as Cl
import ./fine.bend as Hv

# A block of the program with its sites, as a main has it: g says which frames can wait, and at the start of a block no local holds one
def site.body(+g: Kx.Gs, +ag: Hv.Fine(Kx.fs(g)), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +left: Nat, +w: Fl.Way, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +f: Nt.Fn, +gf: Ss.T(Re.Frames.are_good(fs)), +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), +suits: Ss.T(Ss.Way.suits(w, vs)), +c: Fl.Code, +fits: Ss.T(Fl.Code.fits(c, left)), +p: Nat, +h2: Ss.Here, +ws2: List<&2, Nt.Wd>, live2: Ss.Here.live(x, h2), space2: Ss.Here.room(h2, Fl.Code.room(c)), all2: Ss.Here.all(h2, Re.Block.trees(w, f, vs, fs), ws2)) ->
  Kx.Ends(Kx.with(g, Nil{}), h2, x, Sn.Code.steps(x), 1n, p, Fl.Step.next{Fl.State{c, vs, fs}}, Kx.run(p, Sn.Gen.code(E.Way.gen(w, Fl.Val.length(vs), c)), ws2, Ss.Here.state(h2), Kx.with(g, Nil{}))):
  C9.code.sim(c, Kx.with(g, Nil{}), ag, left, x, fine, p, fits, Sp.Pt{E.Way.env(w, Fl.Val.length(vs)), E.Way.frame(w, Fl.Val.length(vs)), E.Way.words(w, Fl.Val.length(vs)), ws2, h2, vs, fs}, (E.start(w, vs, x, Fl.Code.room(c), h2, live2, space2, fs, gf, f, ws2, good, suits, all2), (Unit{}, Unit{})))

def site.fast(+g: Kx.Gs, +ag: Hv.Fine(Kx.fs(g)), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +left: Nat, +t: Ws.New, +blks: Fo.Blks(t, Ss.Fix.bs(x)), +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +f: Nt.Fn, +gf: Ss.T(Re.Frames.are_good(fs)), +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), +suits: Ss.T(Ss.Way.suits(Fl.Way.run{}, vs)), +c: Fl.Code, +find: Fo.In(Ss.Fix.bs(x), Fl.Block{f, Fl.Way.run{}, Fl.Val.length(vs), c}), +eb: {Fl.Block{f, Fl.Way.run{}, Fl.Val.length(vs), c} == Ws.Start(t) : Fl.Block}, +fits: Ss.T(Fl.Code.fits(c, left)), +p: Nat, +h2: Ss.Here, +ws2: List<&2, Nt.Wd>, +live2: Ss.Here.live(x, h2), space2: Ss.Here.room(h2, Fl.Code.room(c)), +all2: Ss.Here.all(h2, Re.Block.trees(Fl.Way.run{}, f, vs, fs), ws2)) ->
  Kx.Ends(Kx.with(g, Nil{}), h2, x, Sn.Code.steps(x), 1n, p, Fl.Step.next{Fl.State{c, vs, fs}}, Kx.run(p, Sl.New.fast(Wk.Slow(c, Fl.Val.length(vs), 1n+Fl.Val.length(vs)), Wk.Slow(c, Fl.Val.length(vs), 2n+Fl.Val.length(vs))), ws2, Ss.Here.state(h2), Kx.with(g, Nil{}))):
  Wk9.fast(Kx.with(g, Nil{}), ag, t, x, fine, left, p, h2, live2, blks, f, Fl.Val.length(vs), c, find, eb, fits, fs, gf, vs, ws2, (E.start(Fl.Way.run{}, vs, x, Fl.Code.room(c), h2, live2, space2, fs, gf, f, ws2, good, suits, all2), (Unit{}, Unit{})), good, {==}, all2)

# The same with no sites, as a helper has it
def plain.body(+gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +left: Nat, +w: Fl.Way, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +f: Nt.Fn, +gf: Ss.T(Re.Frames.are_good(fs)), +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), +suits: Ss.T(Ss.Way.suits(w, vs)), +c: Fl.Code, +fits: Ss.T(Fl.Code.fits(c, left)), +p: Nat, +h2: Ss.Here, +ws2: List<&2, Nt.Wd>, live2: Ss.Here.live(x, h2), space2: Ss.Here.room(h2, Fl.Code.room(c)), all2: Ss.Here.all(h2, Re.Block.trees(w, f, vs, fs), ws2)) ->
  Ss9.Ends(gs, h2, x, Sn.Code.steps(x), 1n, p, Fl.Step.next{Fl.State{c, vs, fs}}, Nt.Ins.run(p, Sn.Gen.code(E.Way.gen(w, Fl.Val.length(vs), c)), ws2, Ss.Here.state(h2), gs)):
  %Kx.run.plain(gs, p, Sn.Gen.code(E.Way.gen(w, Fl.Val.length(vs), c)), ws2, Ss.Here.state(h2)) : Ss9.Ends(gs, h2, x, Sn.Code.steps(x), 1n, p, Fl.Step.next{Fl.State{c, vs, fs}}, _)
  Kx.ends.plain(gs, h2, x, Sn.Code.steps(x), 1n, p, Fl.Step.next{Fl.State{c, vs, fs}}, Kx.run(p, Sn.Gen.code(E.Way.gen(w, Fl.Val.length(vs), c)), ws2, Ss.Here.state(h2), Kx.plain(gs)), site.body(Kx.plain(gs), ag, x, fine, left, w, vs, fs, f, gf, good, suits, c, fits, p, h2, ws2, live2, space2, all2))

def fast.body(+gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +left: Nat, +t: Ws.New, +blks: Fo.Blks(t, Ss.Fix.bs(x)), +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +f: Nt.Fn, +gf: Ss.T(Re.Frames.are_good(fs)), +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), +suits: Ss.T(Ss.Way.suits(Fl.Way.run{}, vs)), +c: Fl.Code, +find: Fo.In(Ss.Fix.bs(x), Fl.Block{f, Fl.Way.run{}, Fl.Val.length(vs), c}), +eb: {Fl.Block{f, Fl.Way.run{}, Fl.Val.length(vs), c} == Ws.Start(t) : Fl.Block}, +fits: Ss.T(Fl.Code.fits(c, left)), +p: Nat, +h2: Ss.Here, +ws2: List<&2, Nt.Wd>, +live2: Ss.Here.live(x, h2), space2: Ss.Here.room(h2, Fl.Code.room(c)), +all2: Ss.Here.all(h2, Re.Block.trees(Fl.Way.run{}, f, vs, fs), ws2)) ->
  Ss9.Ends(gs, h2, x, Sn.Code.steps(x), 1n, p, Fl.Step.next{Fl.State{c, vs, fs}}, Nt.Ins.run(p, Sl.New.fast(Wk.Slow(c, Fl.Val.length(vs), 1n+Fl.Val.length(vs)), Wk.Slow(c, Fl.Val.length(vs), 2n+Fl.Val.length(vs))), ws2, Ss.Here.state(h2), gs)):
  %Kx.run.plain(gs, p, Sl.New.fast(Wk.Slow(c, Fl.Val.length(vs), 1n+Fl.Val.length(vs)), Wk.Slow(c, Fl.Val.length(vs), 2n+Fl.Val.length(vs))), ws2, Ss.Here.state(h2)) : Ss9.Ends(gs, h2, x, Sn.Code.steps(x), 1n, p, Fl.Step.next{Fl.State{c, vs, fs}}, _)
  Kx.ends.plain(gs, h2, x, Sn.Code.steps(x), 1n, p, Fl.Step.next{Fl.State{c, vs, fs}}, Kx.run(p, Sl.New.fast(Wk.Slow(c, Fl.Val.length(vs), 1n+Fl.Val.length(vs)), Wk.Slow(c, Fl.Val.length(vs), 2n+Fl.Val.length(vs))), ws2, Ss.Here.state(h2), Kx.plain(gs)), site.fast(Kx.plain(gs), ag, x, fine, left, t, blks, vs, fs, f, gf, good, suits, c, find, eb, fits, p, h2, ws2, live2, space2, all2))
