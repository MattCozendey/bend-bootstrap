# The proof of Frame.hop
# ======================
#
# As sim_block.bend of Select/proofs from block.got on, for a block of kind frame: its function is never the one of Array.new. The code of the block is
# the copy in inside/sim_block.bend, where Flow stays in the block.

import Base
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/found.bend as Fo
import ../../../../Compiler/Select/proofs/find.bend as F
import ./inside/sim_spec.bend as Ss9
import ./inside/sim_block.bend as B9
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Select/proofs/sim_block.bend as Own9
import ../../../../Compiler/Select/proofs/sim_found.bend as Fd
import ../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ./lanes_hop.bend as H

def Is.frame(w: Fl.Way) -> Bool:
  match w:
    case Fl.Way.frame{}:
      True{}
    case _:
      False{}

def block.got(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +flats: Ah.Flats(m, max), +tight: Gc.Regs.room(r, 0n), +n: Nat, +o: Ss.Go, +f: Nt.Fn, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +ws: List<&2, Nt.Wd>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), +gf: Ss.T(Re.Frames.are_good(fs)), +suits: Ss.T(Ss.Way.suits(Fl.Way.frame{}, vs)), +holds: Ah.Holds.all(Re.Block.trees(Fl.Way.frame{}, f, vs, fs), m, new, old, ws), +c: Fl.Code, +fits: Ss.T(Fl.Way.fits(Fl.Way.frame{}, Fl.Val.length(vs)) && Fl.Code.fits(c, U32.to_nat(Fs.Room.most()))), +find: Fo.In(Fs.Prog.blocks(Fs.Prog{st, ps}), Fl.Block{f, Fl.Way.frame{}, Fl.Val.length(vs), c}), got: Fo.Got(Fs.Prog.blocks(Fs.Prog{st, ps}), Nt.Fun.find(F.Prog.funs(y, st, ps), f), Fl.Block{f, Fl.Way.frame{}, Fl.Val.length(vs), c}), asks: Gc.Lim.asks(q, Re.Block.trees(Fl.Way.frame{}, f, vs, fs), Fl.Code.room(c))) -> Ss9.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, n, Fl.Step.next{Fl.State{c, vs, fs}}, Ss.Go.run(n, o, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps))):
  match got:
    case Tuple{+u, Tuple{+e, Inl{eu}}}:
      B9.block.plain(y, q, max, st, ps, fine, m, r, g, new, old, live, flats, tight, n, o, f, names, Fl.Way.frame{}, vs, fs, ws, good, gf, suits, holds, c, fits, (%eu : {Nt.Fun.find(F.Prog.funs(y, st, ps), f) == Some{_} : Maybe<&2, Nt.Fun>}; e), asks)
    case Tuple{_, Tuple{_, Inr{Tuple{+t, Tuple{_, Tuple{eb, _}}}}}}:
      K.ff(Ss9.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, n, Fl.Step.next{Fl.State{c, vs, fs}}, Ss.Go.run(n, o, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps))), Equal.cong(Fl.Way, Bool, Own9.Way.is_run, Fl.Way.frame{}, Fl.Way.run{}, Own9.start.way(t, f, Fl.Way.frame{}, Fl.Val.length(vs), c, eb)))

def block.named(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +flats: Ah.Flats(m, max), +tight: Gc.Regs.room(r, 0n), +n: Nat, +o: Ss.Go, +f: Nt.Fn, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +ws: List<&2, Nt.Wd>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), +gf: Ss.T(Re.Frames.are_good(fs)), +suits: Ss.T(Ss.Way.suits(Fl.Way.frame{}, vs)), +holds: Ah.Holds.all(Re.Block.trees(Fl.Way.frame{}, f, vs, fs), m, new, old, ws), +c: Fl.Code, fits: Ss.T(Fl.Block.fits(Fl.Block{f, Fl.Way.frame{}, Fl.Val.length(vs), c}, Fs.Room.most())), +eb: {Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), f) == Some{Fl.Block{f, Fl.Way.frame{}, Fl.Val.length(vs), c}} : Maybe<&2, Fl.Block>}, asks: Ss.Call.asks(Ss.Fix{y, q, max, st, ps}, Ss.Call.block{f, Fl.Way.frame{}, vs, fs})) -> Ss9.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, n, Fl.Step.next{Fl.State{c, vs, fs}}, Ss.Go.run(n, o, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps))):
  block.got(y, q, max, st, ps, fine, m, r, g, new, old, live, flats, tight, n, o, f, names, vs, fs, ws, good, gf, suits, holds, c, Own9.fits.of(f, Fl.Way.frame{}, Fl.Val.length(vs), c, Fs.Room.most(), fits), eb, Fo.found(y, st, ps, Own9.fine.named(y, q, max, st, ps, fine), f, Fl.Block{f, Fl.Way.frame{}, Fl.Val.length(vs), c}, eb),
    Own9.asks.of(q, Re.Block.trees(Fl.Way.frame{}, f, vs, fs), Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), f), Fl.Block{f, Fl.Way.frame{}, Fl.Val.length(vs), c}, eb, asks))

def block.goes(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +flats: Ah.Flats(m, max), +tight: Gc.Regs.room(r, 0n), +n: Nat, +o: Ss.Go, +f: Nt.Fn, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +ws: List<&2, Nt.Wd>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), +gf: Ss.T(Re.Frames.are_good(fs)), +suits: Ss.T(Ss.Way.suits(Fl.Way.frame{}, vs)), +holds: Ah.Holds.all(Re.Block.trees(Fl.Way.frame{}, f, vs, fs), m, new, old, ws), +f0: Nt.Fn, +c: Fl.Code, +eb: {Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), f) == Some{Fl.Block{f0, Fl.Way.frame{}, Fl.Val.length(vs), c}} : Maybe<&2, Fl.Block>}, asks: Ss.Call.asks(Ss.Fix{y, q, max, st, ps}, Ss.Call.block{f, Fl.Way.frame{}, vs, fs}), i: Fd.Found(Fl.Block{f0, Fl.Way.frame{}, Fl.Val.length(vs), c}, f, Fs.Room.most())) -> Ss9.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, n, Fl.Step.next{Fl.State{c, vs, fs}}, Ss.Go.run(n, o, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps))):
  match i:
    case Tuple{+fits, +at}:
      +ef = F.at.name(Fl.Block{f0, Fl.Way.frame{}, Fl.Val.length(vs), c}, f, at)
      block.named(y, q, max, st, ps, fine, m, r, g, new, old, live, flats, tight, n, o, f, names, vs, fs, ws, good, gf, suits, holds, c, Own9.name.fits(f0, f, Fl.Way.frame{}, Fl.Val.length(vs), c, Fs.Room.most(), ef, fits), (%ef : {Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), f) == Some{Fl.Block{_, Fl.Way.frame{}, Fl.Val.length(vs), c}} : Maybe<&2, Fl.Block>}; eb), asks)

def block.by(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +flats: Ah.Flats(m, max), +tight: Gc.Regs.room(r, 0n), +n: Nat, +o: Ss.Go, +f: Nt.Fn, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +ws: List<&2, Nt.Wd>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), +gf: Ss.T(Re.Frames.are_good(fs)), +suits: Ss.T(Ss.Way.suits(Fl.Way.frame{}, vs)), +holds: Ah.Holds.all(Re.Block.trees(Fl.Way.frame{}, f, vs, fs), m, new, old, ws), +goes: Ss.T(Ss.Go.suits(o, Ss.Call.block{f, Fl.Way.frame{}, vs, fs})), asks: Ss.Call.asks(Ss.Fix{y, q, max, st, ps}, Ss.Call.block{f, Fl.Way.frame{}, vs, fs}), i: Fd.View(Fl.Way.frame{}, Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), f), vs, fs)) -> Ss9.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, n, Ss.Call.step(Fs.Prog.blocks(Fs.Prog{st, ps}), Ss.Call.block{f, Fl.Way.frame{}, vs, fs}), Ss.Go.run(n, o, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps))):
  match i:
    case Inl{e}:
      Inl{(0n, e)}
    case Inr{Inl{Tuple{+d, Tuple{+d2, Tuple{+f0, Tuple{+n1, Tuple{+c, Tuple{ew, Tuple{eb, Tuple{no, step}}}}}}}}}}:
      K.ff(Ss9.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, n, Ss.Call.step(Fs.Prog.blocks(Fs.Prog{st, ps}), Ss.Call.block{f, Fl.Way.frame{}, vs, fs}), Ss.Go.run(n, o, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps))), Equal.cong(Fl.Way, Bool, z => Is.frame(z), Fl.Way.fun{d}, Fl.Way.frame{}, Equal.sym(Fl.Way, Fl.Way.frame{}, Fl.Way.fun{d}, ew)))
    case Inr{Inr{Tuple{+f0, Tuple{+c, Tuple{+eb, step}}}}}:
      %Equal.sym(Fl.Step, Ss.Call.step(Fs.Prog.blocks(Fs.Prog{st, ps}), Ss.Call.block{f, Fl.Way.frame{}, vs, fs}), Fl.Step.next{Fl.State{c, vs, fs}}, step) : Ss9.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, n, _, Ss.Go.run(n, o, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps)))
      block.goes(y, q, max, st, ps, fine, m, r, g, new, old, live, flats, tight, n, o, f, names, vs, fs, ws, good, gf, suits, holds, f0, c, eb, asks, Fd.found(Fs.Prog.blocks(Fs.Prog{st, ps}), f, Fl.Block{f0, Fl.Way.frame{}, Fl.Val.length(vs), c}, Fs.Room.most(), Own9.fine.fit(y, q, max, st, ps, fine), eb))

def block.all(x: Ss.Fix, h: Ss.Here, +fine: Ss.Fix.fine(x), +f: Nt.Fn, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +good: Ss.T(Ss.Way.suits(Fl.Way.frame{}, vs) && Re.Val.is_good(vs, Re.Place.held{}) && Re.Frames.are_good(fs)), +live: Ss.Here.tight(x, h), +ws: List<&2, Nt.Wd>, +holds: Ss.Here.all(h, Ss.Call.trees(Ss.Call.block{f, Fl.Way.frame{}, vs, fs}), ws),
  +asks: Ss.Call.asks(x, Ss.Call.block{f, Fl.Way.frame{}, vs, fs}), +o: Ss.Go, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +suits: Ss.T(Ss.Go.suits(o, Ss.Call.block{f, Fl.Way.frame{}, vs, fs})), +n: Nat) ->
  Ss9.Ends(x, Nat.add(3n, Gc.Steps(Ss.Fix.max(x))), 3n, n, Ss.Call.step(Ss.Fix.bs(x), Ss.Call.block{f, Fl.Way.frame{}, vs, fs}), Ss.Go.run(n, o, ws, Ss.Here.state(h), Ss.Fix.fs(x))):
  match x h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m, +r, +g, +new, +old}:
      %Equal.sym(List<&2, Nt.Fun>, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}), F.Prog.funs(y, st, ps), Own9.funs.eq(y, q, max, st, ps)) : Ss9.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(Ss.Fix.max(Ss.Fix{y, q, max, st, ps}))), 3n, n, Ss.Call.step(Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Ss.Call.block{f, Fl.Way.frame{}, vs, fs}), Ss.Go.run(n, o, ws, Ss.Here.state(Ss.Here{m, r, g, new, old}), _))
      %{{==} : {max == Ss.Fix.max(Ss.Fix{y, q, max, st, ps}) : Nat}} : Ss9.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(_)), 3n, n, Ss.Call.step(Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}), Ss.Call.block{f, Fl.Way.frame{}, vs, fs}), Ss.Go.run(n, o, ws, Ss.Here.state(Ss.Here{m, r, g, new, old}), F.Prog.funs(y, st, ps)))
      %{{==} : {Fs.Prog.blocks(Fs.Prog{st, ps}) == Ss.Fix.bs(Ss.Fix{y, q, max, st, ps}) : List<&2, Fl.Block>}} : Ss9.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, n, Ss.Call.step(_, Ss.Call.block{f, Fl.Way.frame{}, vs, fs}), Ss.Go.run(n, o, ws, Ss.Here.state(Ss.Here{m, r, g, new, old}), F.Prog.funs(y, st, ps)))
      %{{==} : {Hp.State.of(m, r, g) == Ss.Here.state(Ss.Here{m, r, g, new, old}) : Nt.State}} : Ss9.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, n, Ss.Call.step(Fs.Prog.blocks(Fs.Prog{st, ps}), Ss.Call.block{f, Fl.Way.frame{}, vs, fs}), Ss.Go.run(n, o, ws, _, F.Prog.funs(y, st, ps)))
      block.by(y, q, max, st, ps, fine, m, r, g, new, old, Sh.live.out(y, q, max, st, ps, m, r, g, new, old, Sh.tight.live(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, live)), Sh.live.flats(y, q, max, st, ps, m, r, g, new, old, Sh.tight.live(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, live)), Sh.tight.room(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, live), n, o, f, names, vs, fs, ws, K.and.r(Ss.Way.suits(Fl.Way.frame{}, vs), Re.Val.is_good(vs, Re.Place.held{}), K.and.l(Ss.Way.suits(Fl.Way.frame{}, vs) && Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), good)), K.and.r(Ss.Way.suits(Fl.Way.frame{}, vs) && Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), good), K.and.l(Ss.Way.suits(Fl.Way.frame{}, vs), Re.Val.is_good(vs, Re.Place.held{}), K.and.l(Ss.Way.suits(Fl.Way.frame{}, vs) && Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), good)), holds, suits, asks,
        Fd.view(Fl.Way.frame{}, Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), f), vs, fs))

def hop() -> H.Frame.hop():
  +x => +fine => +f => +v => +vs => +fs => +good => +h => +live => +ws => +holds => +asks => +o => +names => +suits => +n =>
    block.all(x, h, fine, f, Fl.Val.con{v, vs}, fs, good, live, ws, holds, asks, o, names, suits, n)
