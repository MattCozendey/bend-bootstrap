# The calls of a main
# ===================
#
# FACT comes: a main at the call c (Main.runs of state.bend) comes to the code of c, after at most three steps of the machine less, and what this code does is
# known (Does): a block of the program ends with its call or the offer of it (Ends of any/site.bend), and Rt.eval, Rt.apply and Rt.call end with a Round of
# any/sim_round.bend. Or c names no block of the main (Foreign), it is wrong in Flow, it traps, or the step ends with no steps left or with no memory.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/impl.bend as Se
import ../../../../Compiler/Select/proofs/find.bend as F
import ../../../../Compiler/Select/proofs/found.bend as Fo
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_block.bend as Bk
import ../../../../Compiler/Select/proofs/sim_dispatch.bend as Dp
import ../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../Compiler/Select/proofs/sim_entry.bend as E
import ../../../../Compiler/Select/proofs/sim_found.bend as Fd
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/walks.bend as Ws
import ../../../Pair/role.bend as Ro
import ../cut.bend as Cu
import ../main.bend as Ma
import ../names.bend as Nm
import ../pays.bend as Py
import ../slots.bend as Sl
import ./any/fine.bend as Hv
import ./any/sim_block.bend as Bk9
import ./any/sim_rapply2.bend as Ra9
import ./any/sim_rcall.bend as Rl9
import ./any/sim_round.bend as Rd9
import ./any/sim_rsplit.bend as Re9
import ./any/sim_spec.bend as Ss9
import ./any/site.bend as Kx
import ./block_entry.bend as Be
import ./collect_here.bend as He
import ./collect_main.bend as Cm
import ./collect_pure.bend as Cp
import ./cut_hook.bend as Ch
import ./main_there.bend as Mt
import ./mark.bend as Mk
import ./main_walk.bend as Mw
import ./site_home.bend as H
import ./site_homes.bend as Hs
import ./site_none.bend as No
import ./state.bend as Sa
import ./work_few.bend as Wf

def Funs() -> Data:
  List<&2, Nt.Fun>

def Bls() -> Data:
  List<&2, Fl.Block>

def Pts() -> Data:
  List<&2, Fs.Part>

def Fms() -> Data:
  List<&2, Fl.Frame>

def Wds() -> Data:
  List<&2, Nt.Wd>

def Len(+vs: Fl.Val) -> Nat:
  Fl.Val.length(vs)

# What the code of a call does
# ----------------------------

# as Ends of any/sim_spec.bend, for any sites
def up(+g: Kx.Gs, +h0: Ss.Here, +x: Ss.Fix, +b1: Nat, +k: Nat, +n: Nat, +t: Fl.Step, +r: Nt.Res, h: Ss9.Ends(Kx.fs(g), h0, x, b1, k, n, t, r)) -> Kx.Ends(g, h0, x, b1, k, n, t, r):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Inl{a}}:
      Inr{Inl{a}}
    case Inr{Inr{Inl{a}}}:
      Inr{Inr{Inl{a}}}
    case Inr{Inr{Inr{Inl{a}}}}:
      Inr{Inr{Inr{Inl{a}}}}
    case Inr{Inr{Inr{Inr{Tuple{+i, Tuple{+s, Tuple{+c, Tuple{+p, Tuple{a, Tuple{e, Tuple{q, Tuple{l, Tuple{+o, Tuple{+xs, Tuple{+k2, Tuple{z, more}}}}}}}}}}}}}}}}:
      Inr{Inr{Inr{Inr{(i, (s, (c, (p, (a, (e, (q, (l, (o, (xs, (k2, (Inl{z}, more))))))))))))}}}}

# the block of the code c2 runs from h, with the sites of the cuts cs
def Block.does(+x: Ss.Fix, +gs: Funs(), +b: Nat, +bk: Nat, +ns: Nm.Names, +cuts: List<&2, Cu.Cut>, +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +fs: Fms(), +h: Ss.Here, +m: Nat, +e: Nt.Res) -> Data:
  Hp.Ex(Fl.Code, c2 => Hp.Ex(List<&2, Cu.Cut>, cs => Gc.And({Ss.Block.step(w, Fl.Block.find(Ss.Fix.bs(x), f), vs, fs) == Fl.Step.next{Fl.State{c2, vs, fs}} : Fl.Step}, Gc.And(Hs.Mid(cs, cuts),
    Kx.Ends(Kx.Gs{gs, b, bk, Ma.Cuts.waits(cs, ns), Nil{}}, h, x, Sn.Code.steps(x), 1n, m, Fl.Step.next{Fl.State{c2, vs, fs}}, e)))))

def Does(+x: Ss.Fix, +gs: Funs(), +b: Nat, +bk: Nat, +ns: Nm.Names, +cuts: List<&2, Cu.Cut>, c: Ss.Call, +h: Ss.Here, +m: Nat, +e: Nt.Res) -> Data:
  match c:
    case Ss.Call.done{_}:
      Empty
    case Ss.Call.block{+f, +w, +vs, +fs}:
      Block.does(x, gs, b, bk, ns, cuts, f, w, vs, fs, h, m, e)
    case Ss.Call.eval{+v, +fs}:
      Rd9.Round(gs, h, x, Sn.Code.steps(x), 1n, m, Ss.Call.eval{v, fs}, e)
    case Ss.Call.apply{+t, +v, +u, +fs}:
      Rd9.Round(gs, h, x, Sn.Code.steps(x), 1n, m, Ss.Call.apply{t, v, u, fs}, e)
    case Ss.Call.call{+t, +lb, +v, +u, +fs}:
      Rd9.Round(gs, h, x, Sn.Code.steps(x), 1n, m, Ss.Call.call{t, lb, v, u, fs}, e)

# own: the blocks of the main without the stubs. c is a call of the hook, or of a function that is not one of them
def Foreign(+own: Bls(), c: Ss.Call) -> Data:
  match c:
    case Ss.Call.block{+f, _, _, _}:
      Gc.Alt({Nt.Fn.is_eq(Cu.Hook.fn(), f) == True{} : Bool}, {Fl.Block.find(own, f) == None{} : Maybe<&2, Fl.Block>})
    case _:
      Empty

def Not.done(c: Ss.Call) -> Data:
  match c:
    case Ss.Call.done{_}:
      Empty
    case _:
      Unit

def Goes(-Q: Ss.Go -> Wds() -> Ss.Here -> Data, +x: Ss.Fix, +gs: Funs(), +b: Nat, +bk: Nat, +ns: Nm.Names, +cuts: List<&2, Cu.Cut>, +c: Ss.Call, +n: Nat, +e: Nt.Res) -> Data:
  Hp.Ex(Ss.Go, o => Hp.Ex(Wds(), ws => Hp.Ex(Ss.Here, h => Hp.Ex(Nat, m => Gc.And(Ch.Left(3n, n, m), Gc.And(Q(o, ws, h), Does(x, gs, b, bk, ns, cuts, c, h, m, e)))))))

def Comes(-Q: Ss.Go -> Wds() -> Ss.Here -> Data, +x: Ss.Fix, +max: Nat, +gs: Funs(), +b: Nat, +ns: Nm.Names, +bk: Nat, +cuts: List<&2, Cu.Cut>, +own: Bls(), +c: Ss.Call, +n: Nat, +e: Nt.Res) -> Data:
  Gc.Alt(Foreign(own, c), Gc.Alt({Ss.Call.step(Ss.Fix.bs(x), c) == Fl.Step.wrong{} : Fl.Step}, Gc.Alt({e == Nt.Res.trap{} : Nt.Res}, Gc.Alt(Ss.Ends.more(Mw.Big(max), n, e),
    Gc.Alt(Hp.Ex(Nt.State, z => {e == Nt.Res.ret{Nt.Status.memory(), z} : Nt.Res}), Goes(Q, x, gs, b, bk, ns, cuts, c, n, e))))))

# The code of a block
# -------------------

def plain.ends(+x: Ss.Fix, +gs: Funs(), +b: Nat, +bk: Nat, +sw: H.Ws(), +fx: Ss.Fix.fine(x), +ag: Hv.Fine(gs), +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +fs: Fms(), +c2: Fl.Code, +c0: Nt.Ins, +find: Fo.In(Ss.Fix.bs(x), Fl.Block{f, w, Len(vs), c2}), +fits: Ss.T(Fl.Code.fits(c2, U32.to_nat(Fs.Room.most()))), +ws: Wds(), +h: Ss.Here, +m: Nat, +live: Ss.Here.live(x, h), +all: Ss.Here.all(h, Re.Block.trees(w, f, vs, fs), ws), +room: Ss.Here.room(h, Fl.Code.room(c2)),
  +gw: Ss.T(Ss.Way.suits(w, vs)), +gv: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), +gf: Ss.T(Re.Frames.are_good(fs)), bd: Be.Body(Ss.Fix.bs(x), f, w, vs, c2, c0)) -> Kx.Ends(Kx.Gs{gs, b, bk, sw, Nil{}}, h, x, Sn.Code.steps(x), 1n, m, Fl.Step.next{Fl.State{c2, vs, fs}}, Nt.Ins.run(m, c0, ws, Ss.Here.state(h), gs)):
  match bd:
    case Inl{+e}:
      %Equal.sym(Nt.Ins, c0, Sn.Gen.code(E.Way.gen(w, Len(vs), c2)), e) : Kx.Ends(Kx.Gs{gs, b, bk, sw, Nil{}}, h, x, Sn.Code.steps(x), 1n, m, Fl.Step.next{Fl.State{c2, vs, fs}}, Nt.Ins.run(m, _, ws, Ss.Here.state(h), gs))
      up(Kx.Gs{gs, b, bk, sw, Nil{}}, h, x, Sn.Code.steps(x), 1n, m, Fl.Step.next{Fl.State{c2, vs, fs}}, Nt.Ins.run(m, Sn.Gen.code(E.Way.gen(w, Len(vs), c2)), ws, Ss.Here.state(h), gs), Bk9.plain.body(gs, ag, x, fx, U32.to_nat(Fs.Room.most()), w, vs, fs, f, gf, gv, gw, c2, fits, m, h, ws, live, room, all))
    case Inr{Tuple{+t, Tuple{+blks, Tuple{+ew, Tuple{+eb, +e}}}}}:
      %Equal.sym(Nt.Ins, c0, Be.Fast(vs, c2), e) : Kx.Ends(Kx.Gs{gs, b, bk, sw, Nil{}}, h, x, Sn.Code.steps(x), 1n, m, Fl.Step.next{Fl.State{c2, vs, fs}}, Nt.Ins.run(m, _, ws, Ss.Here.state(h), gs))
      up(Kx.Gs{gs, b, bk, sw, Nil{}}, h, x, Sn.Code.steps(x), 1n, m, Fl.Step.next{Fl.State{c2, vs, fs}}, Nt.Ins.run(m, Be.Fast(vs, c2), ws, Ss.Here.state(h), gs),
        Bk9.fast.body(gs, ag, x, fx, U32.to_nat(Fs.Room.most()), t, blks, vs, fs, f, gf, gv, (%ew : Ss.T(Ss.Way.suits(_, vs)); gw), c2, (%ew : Fo.In(Ss.Fix.bs(x), Fl.Block{f, _, Len(vs), c2}); find), eb, fits, m, h, ws, live, room, (%ew : Ss.Here.all(h, Re.Block.trees(_, f, vs, fs), ws); all)))

def site.ends(+x: Ss.Fix, +gs: Funs(), +b: Nat, +bk: Nat, +sw: H.Ws(), +fx: Ss.Fix.fine(x), +ag: Hv.Fine(gs), +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +fs: Fms(), +c2: Fl.Code, +c0: Nt.Ins, +find: Fo.In(Ss.Fix.bs(x), Fl.Block{f, w, Len(vs), c2}), +fits: Ss.T(Fl.Code.fits(c2, U32.to_nat(Fs.Room.most()))), +ws: Wds(), +h: Ss.Here, +m: Nat, +live: Ss.Here.live(x, h), +all: Ss.Here.all(h, Re.Block.trees(w, f, vs, fs), ws), +room: Ss.Here.room(h, Fl.Code.room(c2)),
  +gw: Ss.T(Ss.Way.suits(w, vs)), +gv: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), +gf: Ss.T(Re.Frames.are_good(fs)), bd: Be.Body(Ss.Fix.bs(x), f, w, vs, c2, c0)) -> Kx.Ends(Kx.Gs{gs, b, bk, sw, Nil{}}, h, x, Sn.Code.steps(x), 1n, m, Fl.Step.next{Fl.State{c2, vs, fs}}, Kx.run(m, c0, ws, Ss.Here.state(h), Kx.Gs{gs, b, bk, sw, Nil{}})):
  match bd:
    case Inl{+e}:
      %Equal.sym(Nt.Ins, c0, Sn.Gen.code(E.Way.gen(w, Len(vs), c2)), e) : Kx.Ends(Kx.Gs{gs, b, bk, sw, Nil{}}, h, x, Sn.Code.steps(x), 1n, m, Fl.Step.next{Fl.State{c2, vs, fs}}, Kx.run(m, _, ws, Ss.Here.state(h), Kx.Gs{gs, b, bk, sw, Nil{}}))
      Bk9.site.body(Kx.Gs{gs, b, bk, sw, Nil{}}, ag, x, fx, U32.to_nat(Fs.Room.most()), w, vs, fs, f, gf, gv, gw, c2, fits, m, h, ws, live, room, all)
    case Inr{Tuple{+t, Tuple{+blks, Tuple{+ew, Tuple{+eb, +e}}}}}:
      %Equal.sym(Nt.Ins, c0, Be.Fast(vs, c2), e) : Kx.Ends(Kx.Gs{gs, b, bk, sw, Nil{}}, h, x, Sn.Code.steps(x), 1n, m, Fl.Step.next{Fl.State{c2, vs, fs}}, Kx.run(m, _, ws, Ss.Here.state(h), Kx.Gs{gs, b, bk, sw, Nil{}}))
      Bk9.site.fast(Kx.Gs{gs, b, bk, sw, Nil{}}, ag, x, fx, U32.to_nat(Fs.Room.most()), t, blks, vs, fs, f, gf, gv, (%ew : Ss.T(Ss.Way.suits(_, vs)); gw), c2, (%ew : Fo.In(Ss.Fix.bs(x), Fl.Block{f, _, Len(vs), c2}); find), eb, fits, m, h, ws, live, room, (%ew : Ss.Here.all(h, Re.Block.trees(_, f, vs, fs), ws); all))

def good.way(+w: Fl.Way, +vs: Fl.Val, +fs: Fms(), g: Ss.T(Ss.Way.suits(w, vs) && Re.Val.is_good(vs, Re.Place.held{}) && Re.Frames.are_good(fs))) -> Ss.T(Ss.Way.suits(w, vs)):
  K.and.l(Ss.Way.suits(w, vs), Re.Val.is_good(vs, Re.Place.held{}), K.and.l(Ss.Way.suits(w, vs) && Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), g))

def good.vals(+w: Fl.Way, +vs: Fl.Val, +fs: Fms(), g: Ss.T(Ss.Way.suits(w, vs) && Re.Val.is_good(vs, Re.Place.held{}) && Re.Frames.are_good(fs))) -> Ss.T(Re.Val.is_good(vs, Re.Place.held{})):
  K.and.r(Ss.Way.suits(w, vs), Re.Val.is_good(vs, Re.Place.held{}), K.and.l(Ss.Way.suits(w, vs) && Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), g))

def good.frames(+w: Fl.Way, +vs: Fl.Val, +fs: Fms(), g: Ss.T(Ss.Way.suits(w, vs) && Re.Val.is_good(vs, Re.Place.held{}) && Re.Frames.are_good(fs))) -> Ss.T(Re.Frames.are_good(fs)):
  K.and.r(Ss.Way.suits(w, vs) && Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), g)

def words.count(+xs: Gc.Tree, h: Ss.Here, +ws: Wds(), +all: Ss.Here.all(h, xs, ws)) -> {Nv.Wds.length(ws) == Gc.Tree.count(xs) : Nat}:
  match h all:
    case Ss.Here{+m, +r, +g, +new, +old} +all:
      Cp.all.count(xs, m, new, old, ws, all)

# what is known of the heap at a call
def Held(+x: Ss.Fix, +c: Ss.Call, +ws: Wds(), +h: Ss.Here) -> Data:
  Gc.And(Ss.Here.live(x, h), Gc.And(Ss.Here.all(h, Ss.Call.trees(c), ws), Ss.T(Ss.Call.is_good(c))))

def Code.known(+x: Ss.Fix, +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +c2: Fl.Code, +c0: Nt.Ins) -> Data:
  Gc.And(Fo.In(Ss.Fix.bs(x), Fl.Block{f, w, Len(vs), c2}), Gc.And(Ss.T(Fl.Code.fits(c2, U32.to_nat(Fs.Room.most()))), Be.Body(Ss.Fix.bs(x), f, w, vs, c2, c0)))

def held.of(+y: Rt.Layout, +max: Nat, +st: Bls(), +ps: Pts(), +gs: Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +i: Sa.Place, +nw: Sa.Now, +rs: List<&2, Sa.Row>, +tk: Ro.Talk, +o: Ss.Go, +ws: Wds(), +h: Ss.Here, main: Sa.Main.runs(He.Of(y, max, st, ps, gs, b, cs, q), run, i, nw, rs, tk, o, ws, h)) -> Held(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}, Sa.Now.on(nw, Sa.Rows.role(b, rs)), ws, h):
  (_, (_, (_, (_, ((_, ((live, _), (all, good))), _))))) = main
  (live, (all, good))

def Now.is(+y: Rt.Layout, +max: Nat, +st: Bls(), +ps: Pts(), +gs: Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +i: Sa.Place, +nw: Sa.Now, +rs: List<&2, Sa.Row>, +tk: Ro.Talk, +c: Ss.Call) -> Data:
  {c == Sa.Now.on(nw, Sa.Rows.role(b, rs)) : Ss.Call}

# the end of the walk at the code of the block, with no sites or with the sites sw
def plain.at(+x: Ss.Fix, +gs: Funs(), +b: Nat, +bk: Nat, +sw: H.Ws(), +fx: Ss.Fix.fine(x), +ag: Hv.Fine(gs), +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +fs: Fms(), +c2: Fl.Code, +c0: Nt.Ins, kn: Code.known(x, f, w, vs, c2, c0), +ws: Wds(), +h: Ss.Here, +m: Nat, hd: Held(x, Ss.Call.block{f, w, vs, fs}, ws, h), +room: Ss.Here.room(h, Fl.Code.room(c2))) -> Kx.Ends(Kx.Gs{gs, b, bk, sw, Nil{}}, h, x, Sn.Code.steps(x), 1n, m, Fl.Step.next{Fl.State{c2, vs, fs}}, Nt.Ins.run(m, c0, ws, Ss.Here.state(h), gs)):
  match kn hd:
    case Tuple{+find, Tuple{+fits, +bd}} Tuple{+live, Tuple{+all, +good}}:
      plain.ends(x, gs, b, bk, sw, fx, ag, f, w, vs, fs, c2, c0, find, fits, ws, h, m, live, all, room, good.way(w, vs, fs, good), good.vals(w, vs, fs, good), good.frames(w, vs, fs, good), bd)

def site.at(+x: Ss.Fix, +gs: Funs(), +b: Nat, +bk: Nat, +sw: H.Ws(), +fx: Ss.Fix.fine(x), +ag: Hv.Fine(gs), +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +fs: Fms(), +c2: Fl.Code, +c0: Nt.Ins, kn: Code.known(x, f, w, vs, c2, c0), +ws: Wds(), +h: Ss.Here, +m: Nat, hd: Held(x, Ss.Call.block{f, w, vs, fs}, ws, h), +room: Ss.Here.room(h, Fl.Code.room(c2))) ->
  Kx.Ends(Kx.Gs{gs, b, bk, sw, Nil{}}, h, x, Sn.Code.steps(x), 1n, m, Fl.Step.next{Fl.State{c2, vs, fs}}, Nt.Ins.run(m, Ma.Site.ins(c0, b, bk, sw, Gc.Tree.count(Ss.Call.trees(Ss.Call.block{f, w, vs, fs})), Nil{}), ws, Ss.Here.state(h), gs)):
  match kn hd:
    case Tuple{+find, Tuple{+fits, +bd}} Tuple{+live, Tuple{+all, +good}}:
      %words.count(Ss.Call.trees(Ss.Call.block{f, w, vs, fs}), h, ws, all) : Kx.Ends(Kx.Gs{gs, b, bk, sw, Nil{}}, h, x, Sn.Code.steps(x), 1n, m, Fl.Step.next{Fl.State{c2, vs, fs}}, Nt.Ins.run(m, Ma.Site.ins(c0, b, bk, sw, _, Nil{}), ws, Ss.Here.state(h), gs))
      site.ends(x, gs, b, bk, sw, fx, ag, f, w, vs, fs, c2, c0, find, fits, ws, h, m, live, all, room, good.way(w, vs, fs, good), good.vals(w, vs, fs, good), good.frames(w, vs, fs, good), bd)

def block.held(+y: Rt.Layout, +max: Nat, +st: Bls(), +ps: Pts(), +gs: Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +i: Sa.Place, +nw: Sa.Now, +rs: List<&2, Sa.Row>, +tk: Ro.Talk, +o: Ss.Go, +ws: Wds(), +h: Ss.Here, +main: Sa.Main.runs(He.Of(y, max, st, ps, gs, b, cs, q), run, i, nw, rs, tk, o, ws, h), +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +fs: Fms(), +eb: {Sa.Now.on(nw, Sa.Rows.role(b, rs)) == Ss.Call.block{f, w, vs, fs} : Ss.Call}) -> Held(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}, Ss.Call.block{f, w, vs, fs}, ws, h):
  %eb : Held(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}, _, ws, h)
  held.of(y, max, st, ps, gs, b, cs, q, run, i, nw, rs, tk, o, ws, h, main)

# LEMMA: from the walk of a block to its ends
def block.goes(+y: Rt.Layout, +max: Nat, +st: Bls(), +ps: Pts(), +gs: Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +i: Sa.Place, +nw: Sa.Now, +rs: List<&2, Sa.Row>, +tk: Ro.Talk, +bk: Nat, +ns: Nm.Names, +cuts: List<&2, Cu.Cut>, +fx: Ss.Fix.fine(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}), +ag: Hv.Fine(gs), +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +fs: Fms(), +eb: {Sa.Now.on(nw, Sa.Rows.role(b, rs)) == Ss.Call.block{f, w, vs, fs} : Ss.Call}, +c2: Fl.Code, +c0: Nt.Ins, +cs2: List<&2, Cu.Cut>, +mid: Hs.Mid(cs2, cuts),
  +step: {Ss.Block.step(w, Fl.Block.find(Ss.Fix.bs(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}), f), vs, fs) == Fl.Step.next{Fl.State{c2, vs, fs}} : Fl.Step}, +kn: Code.known(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}, f, w, vs, c2, c0), +n: Nat, +e: Nt.Res, r: Mw.Codes((o2 => ws2 => h2 => Sa.Main.runs(He.Of(y, max, st, ps, gs, b, cs, q), run, i, nw, rs, tk, o2, ws2, h2)), gs, Fl.Code.room(c2), Gc.Tree.count(Ss.Call.trees(Ss.Call.block{f, w, vs, fs})), b, c0, bk, Ma.Cuts.waits(cs2, ns), 3n, n, e)) -> Goes((o2 => ws2 => h2 => Sa.Main.runs(He.Of(y, max, st, ps, gs, b, cs, q), run, i, nw, rs, tk, o2, ws2, h2)), Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}, gs, b, bk, ns, cuts, Ss.Call.block{f, w, vs, fs}, n, e):
  match r:
    case Inl{Tuple{+o, Tuple{+ws, Tuple{+h, Tuple{+m, Tuple{+q0, Tuple{+left, Tuple{+room, +main}}}}}}}}:
      (o, (ws, (h, (m, (left, (main, (c2, (cs2, (step, (mid,
        (%Equal.sym(Nt.Res, e, Nt.Ins.run(m, c0, ws, Ss.Here.state(h), gs), q0) : Kx.Ends(Kx.Gs{gs, b, bk, Ma.Cuts.waits(cs2, ns), Nil{}}, h, Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}, Sn.Code.steps(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}), 1n, m, Fl.Step.next{Fl.State{c2, vs, fs}}, _);
          plain.at(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}, gs, b, bk, Ma.Cuts.waits(cs2, ns), fx, ag, f, w, vs, fs, c2, c0, kn, ws, h, m, block.held(y, max, st, ps, gs, b, cs, q, run, i, nw, rs, tk, o, ws, h, main, f, w, vs, fs, eb), room)))))))))))) 
    case Inr{Tuple{+o, Tuple{+ws, Tuple{+h, Tuple{+m, Tuple{+q0, Tuple{+left, Tuple{+room, +main}}}}}}}}:
      +c1 = Ma.Site.ins(c0, b, bk, Ma.Cuts.waits(cs2, ns), Gc.Tree.count(Ss.Call.trees(Ss.Call.block{f, w, vs, fs})), Nil{})
      (o, (ws, (h, (m, (left, (main, (c2, (cs2, (step, (mid,
        (%Equal.sym(Nt.Res, e, Nt.Ins.run(m, c1, ws, Ss.Here.state(h), gs), q0) : Kx.Ends(Kx.Gs{gs, b, bk, Ma.Cuts.waits(cs2, ns), Nil{}}, h, Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}, Sn.Code.steps(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}), 1n, m, Fl.Step.next{Fl.State{c2, vs, fs}}, _);
          site.at(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}, gs, b, bk, Ma.Cuts.waits(cs2, ns), fx, ag, f, w, vs, fs, c2, c0, kn, ws, h, m, block.held(y, max, st, ps, gs, b, cs, q, run, i, nw, rs, tk, o, ws, h, main, f, w, vs, fs, eb), room))))))))))))

# The entry of a block
# --------------------

# a main has the function of the block that the call names. own: the blocks without the stubs
def Enter(+bs: Bls(), +gs: Funs(), +b: Nat, +bk: Nat, +ns: Nm.Names, +cuts: List<&2, Cu.Cut>, +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +fs: Fms()) -> Data:
  Hp.Ex(Fl.Code, c2 => Hp.Ex(Nt.Ins, c0 => Hp.Ex(Nt.Home, hm => Hp.Ex(List<&2, Cu.Cut>, cs => Gc.And(Hs.Mid(cs, cuts), Gc.And({Ss.Block.step(w, Fl.Block.find(bs, f), vs, fs) == Fl.Step.next{Fl.State{c2, vs, fs}} : Fl.Step},
    Gc.And(Fo.In(bs, Fl.Block{f, w, Len(vs), c2}), Gc.And(Ss.T(Fl.Code.fits(c2, U32.to_nat(Fs.Room.most()))), Gc.And(Be.Body(bs, f, w, vs, c2, c0), H.There(gs, f, Fl.Code.room(c2), E.Way.words(w, Len(vs)), c0, hm, b, bk, Ma.Cuts.waits(cs, ns)))))))))))

def Entry(+own: Bls(), +bs: Bls(), +gs: Funs(), +b: Nat, +bk: Nat, +ns: Nm.Names, +cuts: List<&2, Cu.Cut>, +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +fs: Fms()) -> Data:
  Gc.Alt(Foreign(own, Ss.Call.block{f, w, vs, fs}), Gc.Alt({Ss.Block.step(w, Fl.Block.find(bs, f), vs, fs) == Fl.Step.wrong{} : Fl.Step}, Gc.Alt(Be.Other(gs, f, w), Enter(bs, gs, b, bk, ns, cuts, f, w, vs, fs))))

# the other form of a function has a plain one of its own
def other.found(+gs: Funs(), +f: Nt.Fn, +a: Nat, +n: Nat, +c: Nt.Ins, +hm: Nt.Home, +b: Nat, +bk: Nat, +sw: H.Ws(), th: H.There(gs, f, a, n, c, hm, b, bk, sw)) -> Hp.Ex(Nat, m0 => Hp.Ex(Nt.Ins, c0 => {Nt.Fun.find(gs, f) == Some{Se.Fun.of(m0, f, n, c0)} : Maybe<&2, Nt.Fun>})):
  match th:
    case Inl{e}:
      (a, (c, e))
    case Inr{Tuple{+a0, Tuple{+v, Tuple{_, Tuple{e, _}}}}}:
      (0n, (Mk.First(a0, f, n, Nt.Home.fn(hm, v), c), e))

def other.of(+gs: Funs(), +f: Nt.Fn, +w: Fl.Way, +d: Bool, +d2: Bool, +ew: {w == Fl.Way.fun{d} : Fl.Way}, +no: {Nt.Bool.is_eq(d, d2) == False{} : Bool}, h: Hp.Ex(Nat, m0 => Hp.Ex(Nt.Ins, c0 => {Nt.Fun.find(gs, f) == Some{Se.Fun.of(m0, f, Se.Fun.words(d2), c0)} : Maybe<&2, Nt.Fun>}))) -> Be.Other(gs, f, w):
  (+m0, (+c0, e)) = h
  (d, (d2, (f, (m0, (c0, (ew, (no, e)))))))

def Lifts(+own: Bls(), +bs: Bls()) -> Type:
  @+y: Fl.Block -> Fo.In(own, y) -> Fo.In(bs, y)

def body.of(+own: Bls(), +bs: Bls(), +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +c2: Fl.Code, +c0: Nt.Ins, l1: Lifts(own, bs), l2: Lifts(own, bs), z: Gc.Alt({c0 == Sn.Gen.code(E.Way.gen(w, Len(vs), c2)) : Nt.Ins},
    Hp.Ex(Ws.New, t => Gc.And(Fo.Blks(t, own), Gc.And({w == Fl.Way.run{} : Fl.Way}, Gc.And({Fl.Block{f, Fl.Way.run{}, Len(vs), c2} == Ws.Start(t) : Fl.Block}, {c0 == Mt.Fast(Len(vs), c2) : Nt.Ins})))))) -> Be.Body(bs, f, w, vs, c2, c0):
  match z:
    case Inl{e}:
      Inl{e}
    case Inr{Tuple{+t, Tuple{Tuple{b1, b2}, more}}}:
      Inr{(t, ((l1(Ws.First(t))(b1), l2(Ws.Second(t))(b2)), more))}

def enter.of(+own: Bls(), +bs: Bls(), +gs: Funs(), +b: Nat, +bk: Nat, +ns: Nm.Names, +cuts: List<&2, Cu.Cut>, +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +fs: Fms(), +c2: Fl.Code, l1: Lifts(own, bs), l2: Lifts(own, bs), +find: Fo.In(bs, Fl.Block{f, w, Len(vs), c2}), +step: {Ss.Block.step(w, Fl.Block.find(bs, f), vs, fs) == Fl.Step.next{Fl.State{c2, vs, fs}} : Fl.Step},
  +fits: Ss.T(Fl.Code.fits(c2, U32.to_nat(Fs.Room.most()))), has: Mt.Has(own, gs, cuts, f, Fl.Block{f, w, Len(vs), c2}, b, bk, ns)) -> Enter(bs, gs, b, bk, ns, cuts, f, w, vs, fs):
  match has:
    case Tuple{+a, Tuple{+n, Tuple{+c0, Tuple{Tuple{+ea, Tuple{+en, bd}}, Tuple{+hm, Tuple{+cs, Tuple{+mid, +th}}}}}}}:
      (c2, (c0, (hm, (cs, (mid, (step, (find, (fits, (body.of(own, bs, f, w, vs, c2, c0, l1, l2, bd),
        (%ea : H.There(gs, f, _, E.Way.words(w, Len(vs)), c0, hm, b, bk, Ma.Cuts.waits(cs, ns)); %en : H.There(gs, f, a, _, c0, hm, b, bk, Ma.Cuts.waits(cs, ns)); th))))))))))

def other.has(+own: Bls(), +gs: Funs(), +b: Nat, +bk: Nat, +ns: Nm.Names, +cuts: List<&2, Cu.Cut>, +f: Nt.Fn, +w: Fl.Way, +d: Bool, +d2: Bool, +n0: Nat, +c2: Fl.Code, +ew: {w == Fl.Way.fun{d} : Fl.Way}, +no: {Nt.Bool.is_eq(d, d2) == False{} : Bool}, has: Mt.Has(own, gs, cuts, f, Fl.Block{f, Fl.Way.fun{d2}, n0, c2}, b, bk, ns)) -> Be.Other(gs, f, w):
  match has:
    case Tuple{+a, Tuple{+n, Tuple{+c0, Tuple{Tuple{_, Tuple{+en, _}}, Tuple{+hm, Tuple{+cs, Tuple{_, +th}}}}}}}:
      other.of(gs, f, w, d, d2, ew, no, (%en : Hp.Ex(Nat, m0 => Hp.Ex(Nt.Ins, c1 => {Nt.Fun.find(gs, f) == Some{Se.Fun.of(m0, f, _, c1)} : Maybe<&2, Nt.Fun>})); other.found(gs, f, a, n, c0, hm, b, bk, Ma.Cuts.waits(cs, ns), th)))

# the block x is found under f, and has this name
def named(+bs: Bls(), +f: Nt.Fn, +x: Fl.Block, +y: Fl.Block, +ex: {Fl.Block.find(bs, f) == Some{x} : Maybe<&2, Fl.Block>}, +ey: {Fl.Block.find(bs, f) == Some{y} : Maybe<&2, Fl.Block>}) -> {x == y : Fl.Block}:
  K.some.inj(Fl.Block, x, y, Equal.trans(Maybe<&2, Fl.Block>, Some{x}, Fl.Block.find(bs, f), Some{y}, Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(bs, f), Some{x}, ex), ey))

def entry.x(+own: Bls(), +bs: Bls(), +gs: Funs(), +b: Nat, +bk: Nat, +ns: Nm.Names, +cuts: List<&2, Cu.Cut>, +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +fs: Fms(), +fit: Ss.T(Fd.Fit(bs, Fs.Room.most())), l1: Lifts(own, bs), l2: Lifts(own, bs), +x: Fl.Block, +ex: {Fl.Block.find(bs, f) == Some{x} : Maybe<&2, Fl.Block>}, +has: Mt.Has(own, gs, cuts, f, x, b, bk, ns), i: Fd.View(w, Fl.Block.find(bs, f), vs, fs)) -> Entry(own, bs, gs, b, bk, ns, cuts, f, w, vs, fs):
  match i:
    case Inl{e}:
      Inr{Inl{e}}
    case Inr{Inl{Tuple{+d, Tuple{+d2, Tuple{+f0, Tuple{+n0, Tuple{+c2, Tuple{+ew, Tuple{+eb, Tuple{+no, _}}}}}}}}}}:
      +y = {Fl.Block{f0, Fl.Way.fun{d2}, n0, c2} : Fl.Block}
      Inr{Inr{Inl{other.has(own, gs, b, bk, ns, cuts, f, w, d, d2, n0, c2, ew, no, (%Mt.name(bs, f, y, eb) : Mt.Has(own, gs, cuts, f, Fl.Block{_, Fl.Way.fun{d2}, n0, c2}, b, bk, ns); (%named(bs, f, x, y, ex, eb) : Mt.Has(own, gs, cuts, f, _, b, bk, ns); has)))}}}
    case Inr{Inr{Tuple{+f0, Tuple{+c2, Tuple{+eb, +step}}}}}:
      +y = {Fl.Block{f0, w, Len(vs), c2} : Fl.Block}
      +ef = Mt.name(bs, f, y, eb)
      Inr{Inr{Inr{enter.of(own, bs, gs, b, bk, ns, cuts, f, w, vs, fs, c2, l1, l2, (%ef : {Fl.Block.find(bs, f) == Some{Fl.Block{_, w, Len(vs), c2}} : Maybe<&2, Fl.Block>}; eb), step, K.and.r(Fl.Way.fits(w, Len(vs)), Fl.Code.fits(c2, U32.to_nat(Fs.Room.most())), Bk.fits.of(f0, w, Len(vs), c2, Fs.Room.most(), Wf.found.fits(y, f, Fs.Room.most(), Fd.found(bs, f, y, Fs.Room.most(), fit, eb)))),
        (%ef : Mt.Has(own, gs, cuts, f, Fl.Block{_, w, Len(vs), c2}, b, bk, ns); (%named(bs, f, x, y, ex, eb) : Mt.Has(own, gs, cuts, f, _, b, bk, ns); has)))}}}

# FACT: hs: what a main has of its blocks (main_there.bend)
def Haves(+own: Bls(), +gs: Funs(), +b: Nat, +bk: Nat, +ns: Nm.Names, +cuts: List<&2, Cu.Cut>) -> Type:
  @+f: Nt.Fn -> @+no: {Nt.Fn.is_eq(Cu.Hook.fn(), f) == False{} : Bool} -> @+x: Fl.Block -> @+g: {Fl.Block.find(own, f) == Some{x} : Maybe<&2, Fl.Block>} -> Mt.Has(own, gs, cuts, f, x, b, bk, ns)

def lift.at(+own: Bls(), +bs: Bls(), +f: Nt.Fn, +x: Fl.Block, l: Lifts(own, bs), +nm: {F.Name.of(x) == f : Nt.Fn}, +e: {Fl.Block.find(own, f) == Some{x} : Maybe<&2, Fl.Block>}) -> {Fl.Block.find(bs, f) == Some{x} : Maybe<&2, Fl.Block>}:
  %nm : {Fl.Block.find(bs, _) == Some{x} : Maybe<&2, Fl.Block>}
  l(x)((%Equal.sym(Nt.Fn, F.Name.of(x), f, nm) : {Fl.Block.find(own, _) == Some{x} : Maybe<&2, Fl.Block>}; e))

def entry(z: Bool, m: Maybe<&2, Fl.Block>, +own: Bls(), +bs: Bls(), +gs: Funs(), +b: Nat, +bk: Nat, +ns: Nm.Names, +cuts: List<&2, Cu.Cut>, +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +fs: Fms(), +fit: Ss.T(Fd.Fit(bs, Fs.Room.most())), l0: Lifts(own, bs), l1: Lifts(own, bs), l2: Lifts(own, bs), hs: Haves(own, gs, b, bk, ns, cuts),
  +qz: {Nt.Fn.is_eq(Cu.Hook.fn(), f) == z : Bool}, +qm: {Fl.Block.find(own, f) == m : Maybe<&2, Fl.Block>}) -> Entry(own, bs, gs, b, bk, ns, cuts, f, w, vs, fs):
  match z m:
    case True{} _:
      Inl{Inl{qz}}
    case False{} None{}:
      Inl{Inr{qm}}
    case False{} Some{+x}:
      entry.x(own, bs, gs, b, bk, ns, cuts, f, w, vs, fs, fit, l1, l2, x, lift.at(own, bs, f, x, l0, Mt.name(own, f, x, qm), qm), hs(f)(qz)(x)(qm), Fd.view(w, Fl.Block.find(bs, f), vs, fs))

# The runtime of a main
# ---------------------

def eval.found(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, +gs: Funs(), +li: Gc.Funs.in(Cm.Funs(b, y, pays), gs)) -> {Nt.Fun.find(gs, Nt.Fn.rt{Se.Rt.eval()}) == Some{Se.Fun.of(Nat.add(3n, Fl.Split.room()), Nt.Fn.rt{Se.Rt.eval()}, 2n, Dp.Eval.code())} : Maybe<&2, Nt.Fun>}:
  +d = Se.Fun.of(Nat.add(3n, Fl.Split.room()), Nt.Fn.rt{Se.Rt.eval()}, 2n, Dp.Eval.code())
  Cm.find(b, y, pays, gs, li, Se.Rt.eval(), d, d, {==}, {==})

def apply.found(t: Bool, +b: Nat, +y: Rt.Layout, +pays: Py.Pays, +gs: Funs(), +li: Gc.Funs.in(Cm.Funs(b, y, pays), gs)) -> {Nt.Fun.find(gs, Nt.Fn.rt{Se.Rt.apply(t)}) == Some{Se.Fun.of(3n, Nt.Fn.rt{Se.Rt.apply(t)}, 3n, Dp.Apply.code(t))} : Maybe<&2, Nt.Fun>}:
  match t:
    case True{}:
      +d = Se.Fun.of(3n, Nt.Fn.rt{Se.Rt.apply(True{})}, 3n, Dp.Apply.code(True{}))
      Cm.find(b, y, pays, gs, li, Se.Rt.apply(True{}), d, d, {==}, {==})
    case False{}:
      +d = Se.Fun.of(3n, Nt.Fn.rt{Se.Rt.apply(False{})}, 3n, Dp.Apply.code(False{}))
      Cm.find(b, y, pays, gs, li, Se.Rt.apply(False{}), d, d, {==}, {==})

def call.found(t: Bool, +b: Nat, +y: Rt.Layout, +pays: Py.Pays, +gs: Funs(), +li: Gc.Funs.in(Cm.Funs(b, y, pays), gs)) -> {Nt.Fun.find(gs, Nt.Fn.rt{Rt.Rt.call(t)}) == Some{Se.Fun.of(3n, Nt.Fn.rt{Rt.Rt.call(t)}, 4n, Dp.Call.code(t))} : Maybe<&2, Nt.Fun>}:
  match t:
    case True{}:
      +d = Se.Fun.of(3n, Nt.Fn.rt{Rt.Rt.call(True{})}, 4n, Dp.Call.code(True{}))
      Cm.find(b, y, pays, gs, li, Rt.Rt.call(True{}), d, d, {==}, {==})
    case False{}:
      +d = Se.Fun.of(3n, Nt.Fn.rt{Rt.Rt.call(False{})}, 4n, Dp.Call.code(False{}))
      Cm.find(b, y, pays, gs, li, Rt.Rt.call(False{}), d, d, {==}, {==})

# The calls
# ---------

def Few() -> Gc.Le(Nat.add(3n, Fl.Split.room()), U32.to_nat(Gc.Ask.most())):
  {==}

def three() -> Gc.Le(3n, U32.to_nat(Gc.Ask.most())):
  {==}

def At(+y: Rt.Layout, +max: Nat, +st: Bls(), +ps: Pts(), +gs: Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +i: Sa.Place, +nw: Sa.Now, +rs: List<&2, Sa.Row>, +tk: Ro.Talk, +ns: Nm.Names, +bk: Nat, +cuts: List<&2, Cu.Cut>, +own: Bls(), +o: Ss.Go, +ws: Wds(), +h: Ss.Here, +c: Ss.Call, +n: Nat) -> Data:
  Comes((o2 => ws2 => h2 => Sa.Main.runs(He.Of(y, max, st, ps, gs, b, cs, q), run, i, nw, rs, tk, o2, ws2, h2)), Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}, max, gs, b, ns, bk, cuts, own, c, n, Ss.Go.run(n, o, ws, Ss.Here.state(h), gs))

# what the walk gives when it ends
def ended(-Q2: Ss.Go -> Wds() -> Ss.Here -> Data, +x: Ss.Fix, +max: Nat, +gs: Funs(), +b: Nat, +ns: Nm.Names, +bk: Nat, +cuts: List<&2, Cu.Cut>, +own: Bls(), +c: Ss.Call, +m0: Nat, +n0: Nat, +c0: Nt.Ins, +sw: H.Ws(), +n: Nat, +e: Nt.Res, go: Mw.Codes(Q2, gs, m0, n0, b, c0, bk, sw, 3n, n, e) -> Goes(Q2, x, gs, b, bk, ns, cuts, c, n, e), r: Mw.Walk(Q2, max, gs, m0, n0, b, c0, bk, sw, n, e)) -> Comes(Q2, x, max, gs, b, ns, bk, cuts, own, c, n, e):
  match r:
    case Inl{a}:
      Inr{Inr{Inr{Inl{a}}}}
    case Inr{Inl{a}}:
      Inr{Inr{Inr{Inr{Inl{a}}}}}
    case Inr{Inr{a}}:
      Inr{Inr{Inr{Inr{Inr{go(a)}}}}}

def block.at(+y: Rt.Layout, +max: Nat, +st: Bls(), +ps: Pts(), +gs: Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +i: Sa.Place, +nw: Sa.Now, +rs: List<&2, Sa.Row>, +tk: Ro.Talk, +ns: Nm.Names, +bk: Nat, +cuts: List<&2, Cu.Cut>, +own: Bls(), +fx: Ss.Fix.fine(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}), +ag: Hv.Fine(gs), +pays: Py.Pays, +asks: He.Asks(y, pays, b, gs), +o: Ss.Go, +ws: Wds(), +h: Ss.Here, +main: Sa.Main.runs(He.Of(y, max, st, ps, gs, b, cs, q), run, i, nw, rs, tk, o, ws, h), +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +fs: Fms(), +eb: {Sa.Now.on(nw, Sa.Rows.role(b, rs)) == Ss.Call.block{f, w, vs, fs} : Ss.Call}, +few: Gc.Le(Gc.Tree.count(Ss.Call.trees(Ss.Call.block{f, w, vs, fs})), U32.to_nat(40)), +n: Nat,
  +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +suits: Ss.T(Ss.Go.suits(o, Ss.Call.block{f, w, vs, fs})), hd: Held(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}, Ss.Call.block{f, w, vs, fs}, ws, h), z: Entry(own, Ss.Fix.bs(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}), gs, b, bk, ns, cuts, f, w, vs, fs)) -> At(y, max, st, ps, gs, b, cs, q, run, i, nw, rs, tk, ns, bk, cuts, own, o, ws, h, Ss.Call.block{f, w, vs, fs}, n):
  match hd z:
    case _ Inl{a}:
      Inl{a}
    case _ Inr{Inl{a}}:
      Inr{Inl{a}}
    case Tuple{_, Tuple{+all, +good}} Inr{Inr{Inl{t0}}}:
      Inr{Inr{Inl{Be.trap(gs, f, w, vs, fs, t0, o, n, ws, h, names, suits, good.vals(w, vs, fs, good), good.way(w, vs, fs, good), all)}}}
    case Tuple{_, Tuple{+all, +good}} Inr{Inr{Inr{Tuple{+c2, Tuple{+c0, Tuple{+hm, Tuple{+cs2, Tuple{+mid, Tuple{+step, Tuple{+find, Tuple{+fits, Tuple{+bd, +th}}}}}}}}}}}}:
      +sw = Ma.Cuts.waits(cs2, ns)
      +n0 = Gc.Tree.count(Ss.Call.trees(Ss.Call.block{f, w, vs, fs}))
      +ew = {Equal.trans(Nat, E.Way.words(w, Len(vs)), Nv.Wds.length(ws), n0, Equal.sym(Nat, Nv.Wds.length(ws), E.Way.words(w, Len(vs)), E.count(w, vs, h, fs, f, ws, good.vals(w, vs, fs, good), good.way(w, vs, fs, good), all)), words.count(Ss.Call.trees(Ss.Call.block{f, w, vs, fs}), h, ws, all)) : {E.Way.words(w, Len(vs)) == n0 : Nat}}
      +th2 = {(%Equal.sym(Ss.Call, Sa.Now.on(nw, Sa.Rows.role(b, rs)), Ss.Call.block{f, w, vs, fs}, eb) : Mw.Found(gs, _, Fl.Code.room(c2), hm, b, c0, bk, sw); (%ew : H.There(gs, f, Fl.Code.room(c2), _, c0, hm, b, bk, sw); th)) : Mw.Found(gs, Sa.Now.on(nw, Sa.Rows.role(b, rs)), Fl.Code.room(c2), hm, b, c0, bk, sw)}
      ended((o2 => ws2 => h2 => Sa.Main.runs(He.Of(y, max, st, ps, gs, b, cs, q), run, i, nw, rs, tk, o2, ws2, h2)), Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}, max, gs, b, ns, bk, cuts, own, Ss.Call.block{f, w, vs, fs}, Fl.Code.room(c2), n0, c0, sw, n, Ss.Go.run(n, o, ws, Ss.Here.state(h), gs), k => block.goes(y, max, st, ps, gs, b, cs, q, run, i, nw, rs, tk, bk, ns, cuts, fx, ag, f, w, vs, fs, eb, c2, c0, cs2, mid, step, (find, (fits, bd)), n, Ss.Go.run(n, o, ws, Ss.Here.state(h), gs), k),
        (%eb : Mw.Walk((o2 => ws2 => h2 => Sa.Main.runs(He.Of(y, max, st, ps, gs, b, cs, q), run, i, nw, rs, tk, o2, ws2, h2)), max, gs, Fl.Code.room(c2), Gc.Tree.count(Ss.Call.trees(_)), b, c0, bk, sw, n, Ss.Go.run(n, o, ws, Ss.Here.state(h), gs));
          Mw.walk(y, max, st, ps, gs, b, cs, q, run, i, nw, rs, tk, fx, pays, asks, o, ws, h, main, (%Equal.sym(Ss.Call, Sa.Now.on(nw, Sa.Rows.role(b, rs)), Ss.Call.block{f, w, vs, fs}, eb) : Gc.Le(Gc.Tree.count(Ss.Call.trees(_)), U32.to_nat(40)); few), Fl.Code.room(c2), Bk.small(c2, fits), c0, bk, sw, hm, th2, n)))

# the code c0 of a call of the runtime
def Body(+x: Ss.Fix, +gs: Funs(), +c: Ss.Call, +m0: Nat, +c0: Nt.Ins) -> Type:
  @+ws: Wds() -> @+h: Ss.Here -> @+m: Nat -> Held(x, c, ws, h) -> Ss.Here.room(h, m0) -> Rd9.Round(gs, h, x, Sn.Code.steps(x), 1n, m, c, Nt.Ins.run(m, c0, ws, Ss.Here.state(h), gs))

def Wrap(+x: Ss.Fix, +gs: Funs(), +b: Nat, +bk: Nat, +ns: Nm.Names, +cuts: List<&2, Cu.Cut>, +c: Ss.Call) -> Type:
  @+h: Ss.Here -> @+m: Nat -> @+e: Nt.Res -> Rd9.Round(gs, h, x, Sn.Code.steps(x), 1n, m, c, e) -> Does(x, gs, b, bk, ns, cuts, c, h, m, e)

def rt.goes(+y: Rt.Layout, +max: Nat, +st: Bls(), +ps: Pts(), +gs: Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +i: Sa.Place, +nw: Sa.Now, +rs: List<&2, Sa.Row>, +tk: Ro.Talk, +bk: Nat, +ns: Nm.Names, +cuts: List<&2, Cu.Cut>, +c: Ss.Call, +eb: {Sa.Now.on(nw, Sa.Rows.role(b, rs)) == c : Ss.Call}, +m0: Nat, +c0: Nt.Ins, body: Body(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}, gs, c, m0, c0), wrap: Wrap(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}, gs, b, bk, ns, cuts, c), +n: Nat, +e: Nt.Res, r: Mw.Codes((o2 => ws2 => h2 => Sa.Main.runs(He.Of(y, max, st, ps, gs, b, cs, q), run, i, nw, rs, tk, o2, ws2, h2)), gs, m0, Gc.Tree.count(Ss.Call.trees(c)), b, c0, bk, Nil{}, 3n, n, e)) -> Goes((o2 => ws2 => h2 => Sa.Main.runs(He.Of(y, max, st, ps, gs, b, cs, q), run, i, nw, rs, tk, o2, ws2, h2)), Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}, gs, b, bk, ns, cuts, c, n, e):
  match r:
    case Inl{Tuple{+o, Tuple{+ws, Tuple{+h, Tuple{+m, Tuple{+q0, Tuple{+left, Tuple{+room, +main}}}}}}}}:
      (o, (ws, (h, (m, (left, (main, wrap(h)(m)(e)((%Equal.sym(Nt.Res, e, Nt.Ins.run(m, c0, ws, Ss.Here.state(h), gs), q0) : Rd9.Round(gs, h, Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}, Sn.Code.steps(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}), 1n, m, c, _);
        body(ws)(h)(m)((%eb : Held(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}, _, ws, h); held.of(y, max, st, ps, gs, b, cs, q, run, i, nw, rs, tk, o, ws, h, main)))(room)))))))))
    case Inr{Tuple{+o, Tuple{+ws, Tuple{+h, Tuple{+m, Tuple{+q0, Tuple{+left, Tuple{+room, +main}}}}}}}}:
      +c1 = Ma.Site.ins(c0, b, bk, Nil{}, Gc.Tree.count(Ss.Call.trees(c)), Nil{})
      (o, (ws, (h, (m, (left, (main, wrap(h)(m)(e)((%Equal.sym(Nt.Res, e, Nt.Ins.run(m, c1, ws, Ss.Here.state(h), gs), q0) : Rd9.Round(gs, h, Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}, Sn.Code.steps(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}), 1n, m, c, _);
        %Equal.sym(Nt.Ins, c1, c0, No.none(c0, b, bk, Gc.Tree.count(Ss.Call.trees(c)))) : Rd9.Round(gs, h, Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}, Sn.Code.steps(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}), 1n, m, c, Nt.Ins.run(m, _, ws, Ss.Here.state(h), gs));
        body(ws)(h)(m)((%eb : Held(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}, _, ws, h); held.of(y, max, st, ps, gs, b, cs, q, run, i, nw, rs, tk, o, ws, h, main)))(room)))))))))

def rt.at(+y: Rt.Layout, +max: Nat, +st: Bls(), +ps: Pts(), +gs: Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +i: Sa.Place, +nw: Sa.Now, +rs: List<&2, Sa.Row>, +tk: Ro.Talk, +ns: Nm.Names, +bk: Nat, +cuts: List<&2, Cu.Cut>, +own: Bls(), +fx: Ss.Fix.fine(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}), +pays: Py.Pays, +asks: He.Asks(y, pays, b, gs), +o: Ss.Go, +ws: Wds(), +h: Ss.Here, +main: Sa.Main.runs(He.Of(y, max, st, ps, gs, b, cs, q), run, i, nw, rs, tk, o, ws, h), +c: Ss.Call, +eb: {Sa.Now.on(nw, Sa.Rows.role(b, rs)) == c : Ss.Call}, +few: Gc.Le(Gc.Tree.count(Ss.Call.trees(c)), U32.to_nat(40)), +n: Nat,
  +m0: Nat, +small: Gc.Le(m0, U32.to_nat(Gc.Ask.most())), +c0: Nt.Ins, +e0: {Nt.Fun.find(gs, Ss.Call.fn(c)) == Some{Se.Fun.of(m0, Ss.Call.fn(c), Gc.Tree.count(Ss.Call.trees(c)), c0)} : Maybe<&2, Nt.Fun>}, body: Body(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}, gs, c, m0, c0), wrap: Wrap(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}, gs, b, bk, ns, cuts, c)) -> At(y, max, st, ps, gs, b, cs, q, run, i, nw, rs, tk, ns, bk, cuts, own, o, ws, h, c, n):
  +n0 = Gc.Tree.count(Ss.Call.trees(c))
  +th2 = {(%Equal.sym(Ss.Call, Sa.Now.on(nw, Sa.Rows.role(b, rs)), c, eb) : Mw.Found(gs, _, m0, Nt.Home.rt{}, b, c0, bk, Nil{}); Inl{e0}) : Mw.Found(gs, Sa.Now.on(nw, Sa.Rows.role(b, rs)), m0, Nt.Home.rt{}, b, c0, bk, Nil{})}
  ended((o2 => ws2 => h2 => Sa.Main.runs(He.Of(y, max, st, ps, gs, b, cs, q), run, i, nw, rs, tk, o2, ws2, h2)), Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}, max, gs, b, ns, bk, cuts, own, c, m0, n0, c0, Nil{}, n, Ss.Go.run(n, o, ws, Ss.Here.state(h), gs), k => rt.goes(y, max, st, ps, gs, b, cs, q, run, i, nw, rs, tk, bk, ns, cuts, c, eb, m0, c0, body, wrap, n, Ss.Go.run(n, o, ws, Ss.Here.state(h), gs), k),
    (%eb : Mw.Walk((o2 => ws2 => h2 => Sa.Main.runs(He.Of(y, max, st, ps, gs, b, cs, q), run, i, nw, rs, tk, o2, ws2, h2)), max, gs, m0, Gc.Tree.count(Ss.Call.trees(_)), b, c0, bk, Nil{}, n, Ss.Go.run(n, o, ws, Ss.Here.state(h), gs));
      Mw.walk(y, max, st, ps, gs, b, cs, q, run, i, nw, rs, tk, fx, pays, asks, o, ws, h, main, (%Equal.sym(Ss.Call, Sa.Now.on(nw, Sa.Rows.role(b, rs)), c, eb) : Gc.Le(Gc.Tree.count(Ss.Call.trees(_)), U32.to_nat(40)); few), m0, small, c0, bk, Nil{}, Nt.Home.rt{}, th2, n)))

def eval.body(+x: Ss.Fix, +gs: Funs(), +fx: Ss.Fix.fine(x), +ag: Hv.Fine(gs), +v: Fl.Val, +fs: Fms(), +ws: Wds(), +h: Ss.Here, +m: Nat, hd: Held(x, Ss.Call.eval{v, fs}, ws, h), +room: Ss.Here.room(h, Nat.add(3n, Fl.Split.room()))) -> Rd9.Round(gs, h, x, Sn.Code.steps(x), 1n, m, Ss.Call.eval{v, fs}, Nt.Ins.run(m, Dp.Eval.code(), ws, Ss.Here.state(h), gs)):
  (+live, (+all, +good)) = hd
  Re9.body(gs, ag, x, fx, m, v, fs, good, h, live, room, ws, all)

def apply.body(+x: Ss.Fix, +gs: Funs(), +fx: Ss.Fix.fine(x), +t: Bool, +v: Fl.Val, +u: Fl.Val, +fs: Fms(), +ws: Wds(), +h: Ss.Here, +m: Nat, hd: Held(x, Ss.Call.apply{t, v, u, fs}, ws, h), +room: Ss.Here.room(h, 3n)) -> Rd9.Round(gs, h, x, Sn.Code.steps(x), 1n, m, Ss.Call.apply{t, v, u, fs}, Nt.Ins.run(m, Dp.Apply.code(t), ws, Ss.Here.state(h), gs)):
  (+live, (+all, +good)) = hd
  Ra9.body(gs, t, x, fx, m, v, u, fs, good, h, live, room, ws, all)

def call.body(+x: Ss.Fix, +gs: Funs(), +fx: Ss.Fix.fine(x), +t: Bool, +lb: List<&2, Word(8n)>, +v: Fl.Val, +u: Fl.Val, +fs: Fms(), +ws: Wds(), +h: Ss.Here, +m: Nat, hd: Held(x, Ss.Call.call{t, lb, v, u, fs}, ws, h), +room: Ss.Here.room(h, 3n)) -> Rd9.Round(gs, h, x, Sn.Code.steps(x), 1n, m, Ss.Call.call{t, lb, v, u, fs}, Nt.Ins.run(m, Dp.Call.code(t), ws, Ss.Here.state(h), gs)):
  (+live, (+all, +good)) = hd
  Rl9.body(gs, t, x, fx, m, lb, v, u, fs, good, h, live, room, ws, all)

def linked(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, +gs: Funs(), asks: He.Asks(y, pays, b, gs)) -> Gc.Funs.in(Cm.Funs(b, y, pays), gs):
  (_, (_, li)) = asks
  li

def comes.few(+y: Rt.Layout, +max: Nat, +st: Bls(), +ps: Pts(), +gs: Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +i: Sa.Place, +nw: Sa.Now, +rs: List<&2, Sa.Row>, +tk: Ro.Talk, +ns: Nm.Names, +bk: Nat, +cuts: List<&2, Cu.Cut>, +own: Bls(), +fx: Ss.Fix.fine(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}), +ag: Hv.Fine(gs), +pays: Py.Pays, +asks: He.Asks(y, pays, b, gs), +fit: Ss.T(Fd.Fit(Ss.Fix.bs(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}), Fs.Room.most())), l0: Lifts(own, Ss.Fix.bs(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps})), l1: Lifts(own, Ss.Fix.bs(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps})), l2: Lifts(own, Ss.Fix.bs(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps})), hs: Haves(own, gs, b, bk, ns, cuts), +o: Ss.Go, +ws: Wds(), +h: Ss.Here, +main: Sa.Main.runs(He.Of(y, max, st, ps, gs, b, cs, q), run, i, nw, rs, tk, o, ws, h), c: Ss.Call, nd: Not.done(c),
  +eb: {Sa.Now.on(nw, Sa.Rows.role(b, rs)) == c : Ss.Call}, +names: {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, +suits: Ss.T(Ss.Go.suits(o, c)), +hd: Held(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}, c, ws, h), +n: Nat, few: Wf.Fits(Ss.Fix.bs(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}), c)) -> At(y, max, st, ps, gs, b, cs, q, run, i, nw, rs, tk, ns, bk, cuts, own, o, ws, h, c, n):
  match c nd few:
    case Ss.Call.done{+v} nd _:
      Empty.absurd(At(y, max, st, ps, gs, b, cs, q, run, i, nw, rs, tk, ns, bk, cuts, own, o, ws, h, Ss.Call.done{v}, n), nd)
    case Ss.Call.block{+f, +w, +vs, +fs} _ Inl{e}:
      Inr{Inl{e}}
    case Ss.Call.eval{+v, +fs} _ Inl{e}:
      Inr{Inl{e}}
    case Ss.Call.apply{+t, +v, +u, +fs} _ Inl{e}:
      Inr{Inl{e}}
    case Ss.Call.call{+t, +lb, +v, +u, +fs} _ Inl{e}:
      Inr{Inl{e}}
    case Ss.Call.block{+f, +w, +vs, +fs} _ Inr{+l}:
      block.at(y, max, st, ps, gs, b, cs, q, run, i, nw, rs, tk, ns, bk, cuts, own, fx, ag, pays, asks, o, ws, h, main, f, w, vs, fs, eb, K.lt.le(Gc.Tree.count(Ss.Call.trees(Ss.Call.block{f, w, vs, fs})), 41n, l), n, names, suits, hd,
        entry(Nt.Fn.is_eq(Cu.Hook.fn(), f), Fl.Block.find(own, f), own, Ss.Fix.bs(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}), gs, b, bk, ns, cuts, f, w, vs, fs, fit, l0, l1, l2, hs, {==}, {==}))
    case Ss.Call.eval{+v, +fs} _ Inr{+l}:
      +c1 = {Ss.Call.eval{v, fs} : Ss.Call}
      rt.at(y, max, st, ps, gs, b, cs, q, run, i, nw, rs, tk, ns, bk, cuts, own, fx, pays, asks, o, ws, h, main, c1, eb, K.lt.le(Gc.Tree.count(Ss.Call.trees(c1)), 41n, l), n, Nat.add(3n, Fl.Split.room()), Few(), Dp.Eval.code(), eval.found(b, y, pays, gs, linked(b, y, pays, gs, asks)), +ws2 => +h2 => +m => hd2 => +room => eval.body(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}, gs, fx, ag, v, fs, ws2, h2, m, hd2, room), +h2 => +m => +e => r => r)
    case Ss.Call.apply{+t, +v, +u, +fs} _ Inr{+l}:
      +c1 = {Ss.Call.apply{t, v, u, fs} : Ss.Call}
      rt.at(y, max, st, ps, gs, b, cs, q, run, i, nw, rs, tk, ns, bk, cuts, own, fx, pays, asks, o, ws, h, main, c1, eb, K.lt.le(Gc.Tree.count(Ss.Call.trees(c1)), 41n, l), n, 3n, three(), Dp.Apply.code(t), apply.found(t, b, y, pays, gs, linked(b, y, pays, gs, asks)), +ws2 => +h2 => +m => hd2 => +room => apply.body(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}, gs, fx, t, v, u, fs, ws2, h2, m, hd2, room), +h2 => +m => +e => r => r)
    case Ss.Call.call{+t, +lb, +v, +u, +fs} _ Inr{+l}:
      +c1 = {Ss.Call.call{t, lb, v, u, fs} : Ss.Call}
      rt.at(y, max, st, ps, gs, b, cs, q, run, i, nw, rs, tk, ns, bk, cuts, own, fx, pays, asks, o, ws, h, main, c1, eb, K.lt.le(Gc.Tree.count(Ss.Call.trees(c1)), 41n, l), n, 3n, three(), Dp.Call.code(t), call.found(t, b, y, pays, gs, linked(b, y, pays, gs, asks)), +ws2 => +h2 => +m => hd2 => +room => call.body(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}, gs, fx, t, lb, v, u, fs, ws2, h2, m, hd2, room), +h2 => +m => +e => r => r)

def good.of(+x: Ss.Fix, +c: Ss.Call, +ws: Wds(), +h: Ss.Here, hd: Held(x, c, ws, h)) -> Ss.T(Ss.Call.is_good(c)):
  (_, (_, g)) = hd
  g

# FACT
def comes(+y: Rt.Layout, +max: Nat, +st: Bls(), +ps: Pts(), +gs: Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +i: Sa.Place, +nw: Sa.Now, +rs: List<&2, Sa.Row>, +tk: Ro.Talk, +ns: Nm.Names, +bk: Nat, +cuts: List<&2, Cu.Cut>, +own: Bls(), +fx: Ss.Fix.fine(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}), +ag: Hv.Fine(gs), +pays: Py.Pays, +asks: He.Asks(y, pays, b, gs), +fit: Ss.T(Fd.Fit(Ss.Fix.bs(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}), Fs.Room.most())), l0: Lifts(own, Ss.Fix.bs(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps})), l1: Lifts(own, Ss.Fix.bs(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps})), l2: Lifts(own, Ss.Fix.bs(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps})), hs: Haves(own, gs, b, bk, ns, cuts), +o: Ss.Go, +ws: Wds(), +h: Ss.Here, +main: Sa.Main.runs(He.Of(y, max, st, ps, gs, b, cs, q), run, i, nw, rs, tk, o, ws, h),
  nd: Not.done(Sa.Now.on(nw, Sa.Rows.role(b, rs))), +n: Nat) -> At(y, max, st, ps, gs, b, cs, q, run, i, nw, rs, tk, ns, bk, cuts, own, o, ws, h, Sa.Now.on(nw, Sa.Rows.role(b, rs)), n):
  (_, (_, (_, (_, (((+names, +suits), _), _))))) = main
  +hd = held.of(y, max, st, ps, gs, b, cs, q, run, i, nw, rs, tk, o, ws, h, main)
  comes.few(y, max, st, ps, gs, b, cs, q, run, i, nw, rs, tk, ns, bk, cuts, own, fx, ag, pays, asks, fit, l0, l1, l2, hs, o, ws, h, main, Sa.Now.on(nw, Sa.Rows.role(b, rs)), nd, {==}, names, suits, hd, n, Wf.few(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}, fx, Sa.Now.on(nw, Sa.Rows.role(b, rs)), good.of(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}, Sa.Now.on(nw, Sa.Rows.role(b, rs)), ws, h, hd)))
