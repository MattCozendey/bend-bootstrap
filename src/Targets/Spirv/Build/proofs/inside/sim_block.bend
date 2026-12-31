# sim_block.bend of Compiler/Select/proofs, with Flow in one block all the time: Ends of sim_spec.bend here. Made by a script

import Base
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Flow/spec.bend as Fs
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/find.bend as F
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_entry.bend as E
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ./sim_spec.bend as Ss9
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../../Compiler/Select/proofs/sim_begin.bend as B
import ./sim_begin.bend as B9
import ../../../../../Compiler/Select/proofs/sim_block.bend as Own9
import ../../../../../Compiler/Select/proofs/sim_code.bend as C
import ../../../../../Compiler/Select/proofs/rel_pure.bend as Rp
import ./sim_code.bend as C9
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp

def block.runs(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +flats: Ah.Flats(m, max), +tight: Gc.Regs.room(r, 0n), +n: Nat, +o: Ss.Go, +f: Nt.Fn, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +w: Fl.Way, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +ws: List<&2, Nt.Wd>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), +suits: Ss.T(Ss.Way.suits(w, vs)), +holds: Ah.Holds.all(Re.Block.trees(w, f, vs, fs), m, new, old, ws), +c: Fl.Code, +fits: Ss.T(Fl.Way.fits(w, Fl.Val.length(vs)) && Fl.Code.fits(c, U32.to_nat(Fs.Room.most()))), +c0: Nt.Ins, +found2: {Nt.Fun.find(F.Prog.funs(y, st, ps), f) == Some{Sl.Fun.of(Fl.Code.room(c), f, E.Way.words(w, Fl.Val.length(vs)), c0)} : Maybe<&2, Nt.Fun>}, asks: Gc.Lim.asks(q, Re.Block.trees(w, f, vs, fs), Fl.Code.room(c)),
  body: @+p: Nat -> @+h2: Ss.Here -> @+ws2: List<&2, Nt.Wd> -> Ss.Here.live(Ss.Fix{y, q, max, st, ps}, h2) -> Ss.Here.room(h2, Fl.Code.room(c)) -> Ss.Here.all(h2, Re.Block.trees(w, f, vs, fs), ws2) -> {Nv.Wds.length(ws2) == E.Way.words(w, Fl.Val.length(vs)) : Nat} -> Ss9.Ends(Ss.Fix{y, q, max, st, ps}, Sn.Code.steps(Ss.Fix{y, q, max, st, ps}), 1n, p, Fl.Step.next{Fl.State{c, vs, fs}}, Nt.Ins.run(p, c0, ws2, Ss.Here.state(h2), F.Prog.funs(y, st, ps)))) -> Ss9.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, n, Fl.Step.next{Fl.State{c, vs, fs}}, Ss.Go.run(n, o, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps))):
  +n0 = E.Way.words(w, Fl.Val.length(vs))
  +len = E.count(w, vs, Ss.Here{m, r, g, new, old}, fs, f, ws, good, suits, holds)
  %Equal.sym(Nt.Res, Ss.Go.run(n, o, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps)), Gc.Fn.run(n, f, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps)), B.go.run(Fl.Code.room(c), o, n, f, names, n0, c0, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps), found2, len)) : Ss9.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, n, Fl.Step.next{Fl.State{c, vs, fs}}, _)
  B9.begin(Fl.Code.room(c), n, y, q, max, st, ps, Own9.fine.layout(y, q, max, st, ps, fine), m, r, g, new, old, live, flats, f, n0, E.few(w, Fl.Val.length(vs), C.and.l(Fl.Way.fits(w, Fl.Val.length(vs)), Fl.Code.fits(c, U32.to_nat(Fs.Room.most())), fits)), Own9.small(c, C.and.r(Fl.Way.fits(w, Fl.Val.length(vs)), Fl.Code.fits(c, U32.to_nat(Fs.Room.most())), fits)), c0, found2, ws, len, Re.Block.trees(w, f, vs, fs), Rp.block(w, f, vs, fs), holds, asks, Fl.Step.next{Fl.State{c, vs, fs}}, tight, body)

def plain.body(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +left: Nat, +w: Fl.Way, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +f: Nt.Fn, +gf: Ss.T(Re.Frames.are_good(fs)), +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), +suits: Ss.T(Ss.Way.suits(w, vs)), +c: Fl.Code, +fits: Ss.T(Fl.Code.fits(c, left)), +p: Nat, +h2: Ss.Here, +ws2: List<&2, Nt.Wd>, live2: Ss.Here.live(x, h2), space2: Ss.Here.room(h2, Fl.Code.room(c)), all2: Ss.Here.all(h2, Re.Block.trees(w, f, vs, fs), ws2)) ->
  Ss9.Ends(x, Sn.Code.steps(x), 1n, p, Fl.Step.next{Fl.State{c, vs, fs}}, Nt.Ins.run(p, Sn.Gen.code(E.Way.gen(w, Fl.Val.length(vs), c)), ws2, Ss.Here.state(h2), Ss.Fix.fs(x))):
  C9.code.sim(c, left, x, fine, p, fits, Sp.Pt{E.Way.env(w, Fl.Val.length(vs)), E.Way.frame(w, Fl.Val.length(vs)), E.Way.words(w, Fl.Val.length(vs)), ws2, h2, vs, fs}, E.start(w, vs, x, Fl.Code.room(c), h2, live2, space2, fs, gf, f, ws2, good, suits, all2))

def block.plain(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +flats: Ah.Flats(m, max), +tight: Gc.Regs.room(r, 0n), +n: Nat, +o: Ss.Go, +f: Nt.Fn, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +w: Fl.Way, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +ws: List<&2, Nt.Wd>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), +gf: Ss.T(Re.Frames.are_good(fs)), +suits: Ss.T(Ss.Way.suits(w, vs)), +holds: Ah.Holds.all(Re.Block.trees(w, f, vs, fs), m, new, old, ws), +c: Fl.Code, +fits: Ss.T(Fl.Way.fits(w, Fl.Val.length(vs)) && Fl.Code.fits(c, U32.to_nat(Fs.Room.most()))), found: {Nt.Fun.find(F.Prog.funs(y, st, ps), f) == Some{Sl.Block.fun(Fl.Block{f, w, Fl.Val.length(vs), c})} : Maybe<&2, Nt.Fun>}, asks: Gc.Lim.asks(q, Re.Block.trees(w, f, vs, fs), Fl.Code.room(c))) -> Ss9.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, n, Fl.Step.next{Fl.State{c, vs, fs}}, Ss.Go.run(n, o, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps))):
  block.runs(y, q, max, st, ps, fine, m, r, g, new, old, live, flats, tight, n, o, f, names, w, vs, fs, ws, good, suits, holds, c, fits, Sn.Gen.code(E.Way.gen(w, Fl.Val.length(vs), c)), Own9.found.fun(f, w, Fl.Val.length(vs), c, F.Prog.funs(y, st, ps), found), asks,
    +p => +h2 => +ws2 => live2 => space2 => all2 => _ => (%Own9.funs.eq(y, q, max, st, ps) : Ss9.Ends(Ss.Fix{y, q, max, st, ps}, Sn.Code.steps(Ss.Fix{y, q, max, st, ps}), 1n, p, Fl.Step.next{Fl.State{c, vs, fs}}, Nt.Ins.run(p, Sn.Gen.code(E.Way.gen(w, Fl.Val.length(vs), c)), ws2, Ss.Here.state(h2), _)); plain.body(Ss.Fix{y, q, max, st, ps}, fine, U32.to_nat(Fs.Room.most()), w, vs, fs, f, gf, good, suits, c, C.and.r(Fl.Way.fits(w, Fl.Val.length(vs)), Fl.Code.fits(c, U32.to_nat(Fs.Room.most())), fits), p, h2, ws2, live2, space2, all2)))
