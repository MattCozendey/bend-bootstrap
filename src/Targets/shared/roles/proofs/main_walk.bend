# A call of the program in a main runs the code of its function
# =============================================================
#
# The call c of a main (Main.runs of state.bend) is at a function that Select made with the code c0 and room for m0 words, and the main has it in one of its two
# forms (There of site_home.bend). FACT walk: after at most three steps of the machine less, the main is at c0 with this room, and the same facts hold there; or
# at c0 with its sites, the second code; or the step has ended, with no steps left or no memory. When there is no room, a collection comes first.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_does.bend as D
import ../../../../Compiler/Runtime/proofs/gc_enter.bend as En
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_locals.bend as Lo
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/impl.bend as Se
import ../../../../Compiler/Select/proofs/sim_begin.bend as Bg
import ../../../../Compiler/Select/proofs/sim_block.bend as Bk
import ../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../Pair/role.bend as Ro
import ../cut.bend as Cu
import ../main.bend as Ma
import ../pays.bend as Py
import ../slots.bend as Sl
import ./collect_here.bend as He
import ./collect_pure.bend as Cp
import ./collect_role.bend as Cr
import ./cut_hook.bend as Ch
import ./cut_step.bend as Cs
import ./mark.bend as Mk
import ./site_home.bend as H
import ./state.bend as Sa
import ./work_enter.bend as We

def Funs() -> Data:
  List<&2, Nt.Fun>

def Bls() -> Data:
  List<&2, Fl.Block>

def Pts() -> Data:
  List<&2, Fs.Part>

def Ws() -> Data:
  List<&2, Nt.Wd>

# Where the main is
# -----------------

# the main runs the code c with the room, and at most k steps less
def Goes(-Q: Ss.Go -> Ws() -> Ss.Here -> Data, +gs: Funs(), +m0: Nat, +c: Nt.Ins, +k: Nat, +n: Nat, +e: Nt.Res) -> Data:
  Hp.Ex(Ss.Go, o => Hp.Ex(Ws(), ws => Hp.Ex(Ss.Here, h => Hp.Ex(Nat, m => Gc.And({e == Nt.Ins.run(m, c, ws, Ss.Here.state(h), gs) : Nt.Res}, Gc.And(Ch.Left(k, n, m), Gc.And(Ss.Here.room(h, m0), Q(o, ws, h))))))))

# n0: how many locals the code starts with
def Codes(-Q: Ss.Go -> Ws() -> Ss.Here -> Data, +gs: Funs(), +m0: Nat, +n0: Nat, +b: Nat, +c0: Nt.Ins, +bk: Nat, +sw: H.Ws(), +k: Nat, +n: Nat, +e: Nt.Res) -> Data:
  Gc.Alt(Goes(Q, gs, m0, c0, k, n, e), Goes(Q, gs, m0, Ma.Site.ins(c0, b, bk, sw, n0, Nil{}), k, n, e))

# with the room
def Roomed(-Q: Ss.Go -> Ws() -> Ss.Here -> Data, +gs: Funs(), +m0: Nat, +n0: Nat, +b: Nat, +c0: Nt.Ins, +bk: Nat, +sw: H.Ws(), +n: Nat, +e: Nt.Res) -> Data:
  Gc.Alt(Gc.And({n == 0n : Nat}, {e == Nt.Res.more{} : Nt.Res}), Codes(Q, gs, m0, n0, b, c0, bk, sw, 1n, n, e))

def Big(+max: Nat) -> Nat:
  9n+Gc.Steps(max)

def Walk(-Q: Ss.Go -> Ws() -> Ss.Here -> Data, +max: Nat, +gs: Funs(), +m0: Nat, +n0: Nat, +b: Nat, +c0: Nt.Ins, +bk: Nat, +sw: H.Ws(), +n: Nat, +e: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(Big(max), n, e), Gc.Alt(Hp.Ex(Nt.State, z => {e == Nt.Res.ret{Nt.Status.memory(), z} : Nt.Res}), Codes(Q, gs, m0, n0, b, c0, bk, sw, 3n, n, e)))

# The first code
# --------------

def first.run(+n: Nat, +o: Ss.Go, +f: Nt.Fn, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +n0: Nat, +c: Nt.Ins, +ws: Ws(), +s: Nt.State, +gs: Funs(), +found: {Nt.Fun.find(gs, f) == Some{Nt.Fun{f, n0, c}} : Maybe<&2, Nt.Fun>}, +len: {Nv.Wds.length(ws) == n0 : Nat}) -> {Ss.Go.run(n, o, ws, s, gs) == Nt.Ins.run(n, c, ws, s, gs) : Nt.Res}:
  Equal.trans(Nt.Res, Ss.Go.run(n, o, ws, s, gs), Gc.Fn.run(n, f, ws, s, gs), Nt.Ins.run(n, c, ws, s, gs), Bg.go.run(0n, o, n, f, names, n0, c, ws, s, gs, found, len), Bg.fn.run(n, f, n0, c, ws, s, gs, found, len))

# the run of the code for a full nursery
def ask.code(n: Nat, +a: Nat, +f: Nt.Fn, +n0: Nat, +ws: Ws(), +len: {Nv.Wds.length(ws) == n0 : Nat}, +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +gs: Funs()) -> We.Asks(n, Nt.Ins.run(n, En.Code.ask(n0, a, f), ws, Hp.State.of(m, r, g), gs), n0, 1n+a, f, ws, Hp.State.of(m, r, g), gs):
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +s = Hp.State.of(m, r, g)
      +us = {[Nt.Wd.num{1n+a}, Nt.Wd.hdr{0n, f}] : Ws()}
      D.does.ok(En.Code.ask(n0, a, f), p, ws, s, gs, Gc.Fn.run(p, Nt.Fn.rt{Se.Rt.collect(n0)}, Cr.Ls(ws, 1n+a, f), s, gs), (Lo.app(ws, us), ((%len : {Nt.State.exps(s, Se.Exp.locs(_, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+a}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}]), ws) == Some{Lo.app(ws, us)} : Maybe<&2, Ws()>};
        En.locs.run(ws, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+a}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}], us, ws, m, r, g, En.gets.refl(ws), {==})), {==})))

# past the mark, and with no room
def first.asks(+n: Nat, +a: Nat, +f: Nt.Fn, +n0: Nat, +k: Nt.Fn, +c0: Nt.Ins, +ws: Ws(), +len: {Nv.Wds.length(ws) == n0 : Nat}, +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +gs: Funs(), +fits: {Nt.Nat.fits(Nat.add(1n+a, Gc.Regs.hp(r))) == True{} : Bool}, mark: Mk.Marked(r), +lt: Gc.Le(1n+Hp.Regs.lim(r), Nat.add(1n+a, Gc.Regs.hp(r)))) ->
  We.Asks(n, Nt.Ins.run(n, Mk.First(a, f, n0, k, c0), ws, Hp.State.of(m, r, g), gs), n0, 1n+a, f, ws, Hp.State.of(m, r, g), gs):
  (+at, (+e, +le)) = mark
  +s = Hp.State.of(m, r, g)
  +go = {Nt.Ins.jump{k, Se.Exp.locs(n0, 0n, Nil{})} : Nt.Ins}
  %Equal.sym(Nt.Res, Nt.Ins.run(n, Mk.First(a, f, n0, k, c0), ws, s, gs), Nt.Ins.run(n, En.Code.ask(n0, a, f), ws, s, gs), Equal.trans(Nt.Res, Nt.Ins.run(n, Mk.First(a, f, n0, k, c0), ws, s, gs), Nt.Ins.run(n, Rt.Lt(Rt.Reg(Nt.Reg.lim()), Mk.Exp.need(a), En.Code.ask(n0, a, f), go), ws, s, gs), Nt.Ins.run(n, En.Code.ask(n0, a, f), ws, s, gs),
    Mk.run.past(n, a, f, n0, k, c0, ws, m, r, g, gs, fits, at, e, K.le.trans(1n+at, 1n+Hp.Regs.lim(r), Nat.add(1n+a, Gc.Regs.hp(r)), le, lt)),
    En.if.yes(n, Nt.Test.lt{}, Nt.Exp.reg{Nt.Reg.lim()}, Mk.Exp.need(a), En.Code.ask(n0, a, f), go, ws, s, gs, En.room.test(m, r, g, a, ws, True{}, fits, K.le.lt(Hp.Regs.lim(r), Nat.add(1n+a, Gc.Regs.hp(r)), lt))))) : We.Asks(n, _, n0, 1n+a, f, ws, s, gs)
  ask.code(n, a, f, n0, ws, len, m, r, g, gs)

# past the mark with room and no steps
def past.zero(+a: Nat, +f: Nt.Fn, +n0: Nat, +k: Nt.Fn, +c0: Nt.Ins, +ws: Ws(), +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +gs: Funs(), +fits: {Nt.Nat.fits(Nat.add(1n+a, Gc.Regs.hp(r))) == True{} : Bool}, +at: Nat, +e: {Mk.Regs.next(r) == Nt.Wd.adr{at} : Nt.Wd}, +no: Mk.No.room(a, r, at), +room: Gc.Regs.room(r, 1n+a)) ->
  {Nt.Ins.run(0n, Mk.First(a, f, n0, k, c0), ws, Hp.State.of(m, r, g), gs) == Nt.Res.more{} : Nt.Res}:
  +s = Hp.State.of(m, r, g)
  +go = {Nt.Ins.jump{k, Se.Exp.locs(n0, 0n, Nil{})} : Nt.Ins}
  Equal.trans(Nt.Res, Nt.Ins.run(0n, Mk.First(a, f, n0, k, c0), ws, s, gs), Nt.Ins.run(0n, Rt.Lt(Rt.Reg(Nt.Reg.lim()), Mk.Exp.need(a), En.Code.ask(n0, a, f), go), ws, s, gs), Nt.Res.more{}, Mk.run.past(0n, a, f, n0, k, c0, ws, m, r, g, gs, fits, at, e, no),
    Equal.trans(Nt.Res, Nt.Ins.run(0n, Rt.Lt(Rt.Reg(Nt.Reg.lim()), Mk.Exp.need(a), En.Code.ask(n0, a, f), go), ws, s, gs), Nt.Ins.run(0n, go, ws, s, gs), Nt.Res.more{}, En.if.no(0n, Nt.Test.lt{}, Nt.Exp.reg{Nt.Reg.lim()}, Mk.Exp.need(a), En.Code.ask(n0, a, f), go, ws, s, gs, En.room.test(m, r, g, a, ws, False{}, fits, O.not.lt(Hp.Regs.lim(r), Nat.add(1n+a, Gc.Regs.hp(r)), En.room.to(r, 1n+a, room)))), {==}))

def app.nil(ws: Ws()) -> {Lo.app(ws, Nil{}) == ws : Ws()}:
  match ws:
    case Nil{}:
      {==}
    case Con{+w, +rest}:
      Equal.cong(Ws(), Ws(), x => Con{w, x}, Lo.app(rest, Nil{}), rest, app.nil(rest))

# FACT: with room, the first code runs c0, or the second code
def first.goes(z: Bool, n: Nat, -Q: Ss.Go -> Ws() -> Ss.Here -> Data, +o: Ss.Go, +a: Nat, +f: Nt.Fn, +n0: Nat, +k: Nt.Fn, +b: Nat, +c0: Nt.Ins, +bk: Nat, +sw: H.Ws(), +ws: Ws(), +len: {Nv.Wds.length(ws) == n0 : Nat}, +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +gs: Funs(), +found2: {Nt.Fun.find(gs, k) == Some{Nt.Fun{k, n0, Ma.Site.ins(c0, b, bk, sw, n0, Nil{})}} : Maybe<&2, Nt.Fun>},
  +fits: {Nt.Nat.fits(Nat.add(1n+a, Gc.Regs.hp(r))) == True{} : Bool}, +at: Nat, +mark: Mk.Mark.at(r, at), +qz: {Nat.is_lt(at, Nat.add(1n+a, Gc.Regs.hp(r))) == z : Bool}, +room: Gc.Regs.room(r, 1n+a), +have: Q(o, ws, Ss.Here{m, r, g, new, old})) -> Roomed(Q, gs, 1n+a, n0, b, c0, bk, sw, n, Nt.Ins.run(n, Mk.First(a, f, n0, k, c0), ws, Hp.State.of(m, r, g), gs)):
  match z n:
    case False{} +n:
      Inr{Inl{(o, (ws, (Ss.Here{m, r, g, new, old}, (n, (K.p2.fst({Nt.Ins.run(n, Mk.First(a, f, n0, k, c0), ws, Hp.State.of(m, r, g), gs) == Nt.Ins.run(n, c0, ws, Hp.State.of(m, r, g), gs) : Nt.Res}, Gc.Regs.room(r, 1n+a), Mk.run.free(n, a, f, n0, k, c0, ws, m, r, g, gs, fits, at, mark, K.lt.not(at, Nat.add(1n+a, Gc.Regs.hp(r)), qz))), ((K.le.refl(n), L.le.up(1n, n)), (room, have)))))))}}
    case True{} 0n:
      (+e, _) = mark
      Inl{({==}, past.zero(a, f, n0, k, c0, ws, m, r, g, gs, fits, at, e, K.lt.le(at, Nat.add(1n+a, Gc.Regs.hp(r)), qz), room))}
    case True{} 1n+(+p):
      (+e, _) = mark
      +s = Hp.State.of(m, r, g)
      +c2 = Ma.Site.ins(c0, b, bk, sw, n0, Nil{})
      Inr{Inr{(o, (ws, (Ss.Here{m, r, g, new, old}, (p, (Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Mk.First(a, f, n0, k, c0), ws, s, gs), Gc.Fn.run(p, k, Lo.app(ws, Nil{}), s, gs), Nt.Ins.run(p, c2, ws, s, gs), Mk.run.second(p, a, f, n0, k, c0, ws, len, m, r, g, gs, fits, at, e, K.lt.le(at, Nat.add(1n+a, Gc.Regs.hp(r)), qz), room),
        (%Equal.sym(Ws(), Lo.app(ws, Nil{}), ws, app.nil(ws)) : {Gc.Fn.run(p, k, _, s, gs) == Nt.Ins.run(p, c2, ws, s, gs) : Nt.Res}; Bg.fn.run(p, k, n0, c2, ws, s, gs, found2, len))), ((L.le.up(1n, p), K.le.refl(1n+p)), (room, have)))))))}}

# A call of a main
# ----------------

def Found(+gs: Funs(), +c: Ss.Call, +m0: Nat, +hm: Nt.Home, +b: Nat, +c0: Nt.Ins, +bk: Nat, +sw: H.Ws()) -> Data:
  H.There(gs, Ss.Call.fn(c), m0, Gc.Tree.count(Ss.Call.trees(c)), c0, hm, b, bk, sw)

def fits.of(+y: Rt.Layout, +max: Nat, +st: Bls(), +ps: Pts(), +fine: Ss.Fix.fine(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}), +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ss.Here.live(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}, Ss.Here{m, r, g, new, old}), +a: Nat, +small: Gc.Le(1n+a, U32.to_nat(Gc.Ask.most()))) -> {Nt.Nat.fits(Nat.add(1n+a, Gc.Regs.hp(r))) == True{} : Bool}:
  En.ask.fits(Sl.Layout.role(y), Bk.fine.layout(Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps, fine), Gc.Lim.none{}, max, r, g, new, old, Sh.live.out(Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps, m, r, g, new, old, live), a, small)

# with the room
def two.goes(+y: Rt.Layout, +max: Nat, +st: Bls(), +ps: Pts(), +gs: Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +i: Sa.Place, +nw: Sa.Now, +rs: List<&2, Sa.Row>, +t: Ro.Talk, +fine: Ss.Fix.fine(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}), +o: Ss.Go, +ws: Ws(), h: Ss.Here, +main: Sa.Main.runs(He.Of(y, max, st, ps, gs, b, cs, q), run, i, nw, rs, t, o, ws, h), +names: {Ss.Go.fn(o) == Some{Ss.Call.fn(Sa.Now.on(nw, Sa.Rows.role(b, rs)))} : Maybe<&2, Nt.Fn>}, +live: Ss.Here.live(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}, h), +all: Ss.Here.all(h, Ss.Call.trees(Sa.Now.on(nw, Sa.Rows.role(b, rs))), ws), marked: Mk.Here.marked(h), +a: Nat, +small: Gc.Le(1n+a, U32.to_nat(Gc.Ask.most())), +k: Nt.Fn, +c0: Nt.Ins, +bk: Nat, +sw: H.Ws(),
  +found: {Nt.Fun.find(gs, Ss.Call.fn(Sa.Now.on(nw, Sa.Rows.role(b, rs)))) == Some{Nt.Fun{Ss.Call.fn(Sa.Now.on(nw, Sa.Rows.role(b, rs))), Gc.Tree.count(Ss.Call.trees(Sa.Now.on(nw, Sa.Rows.role(b, rs)))), Mk.First(a, Ss.Call.fn(Sa.Now.on(nw, Sa.Rows.role(b, rs))), Gc.Tree.count(Ss.Call.trees(Sa.Now.on(nw, Sa.Rows.role(b, rs)))), k, c0)}} : Maybe<&2, Nt.Fun>}, +found2: {Nt.Fun.find(gs, k) == Some{Nt.Fun{k, Gc.Tree.count(Ss.Call.trees(Sa.Now.on(nw, Sa.Rows.role(b, rs)))), Ma.Site.ins(c0, b, bk, sw, Gc.Tree.count(Ss.Call.trees(Sa.Now.on(nw, Sa.Rows.role(b, rs)))), Nil{})}} : Maybe<&2, Nt.Fun>}, +room: Ss.Here.room(h, 1n+a), +n: Nat) -> Roomed((o2 => ws2 => h2 => Sa.Main.runs(He.Of(y, max, st, ps, gs, b, cs, q), run, i, nw, rs, t, o2, ws2, h2)), gs, 1n+a, Gc.Tree.count(Ss.Call.trees(Sa.Now.on(nw, Sa.Rows.role(b, rs)))), b, c0, bk, sw, n, Ss.Go.run(n, o, ws, Ss.Here.state(h), gs)):
  match h main live all marked room:
    case Ss.Here{+m, +r, +g, +new, +old} +main +live +all Tuple{+at, +mark} +room:
      +s = Hp.State.of(m, r, g)
      +len = Cp.all.count(Ss.Call.trees(Sa.Now.on(nw, Sa.Rows.role(b, rs))), m, new, old, ws, all)
      %Equal.sym(Nt.Res, Ss.Go.run(n, o, ws, s, gs), Nt.Ins.run(n, Mk.First(a, Ss.Call.fn(Sa.Now.on(nw, Sa.Rows.role(b, rs))), Gc.Tree.count(Ss.Call.trees(Sa.Now.on(nw, Sa.Rows.role(b, rs)))), k, c0), ws, s, gs), first.run(n, o, Ss.Call.fn(Sa.Now.on(nw, Sa.Rows.role(b, rs))), names, Gc.Tree.count(Ss.Call.trees(Sa.Now.on(nw, Sa.Rows.role(b, rs)))), Mk.First(a, Ss.Call.fn(Sa.Now.on(nw, Sa.Rows.role(b, rs))), Gc.Tree.count(Ss.Call.trees(Sa.Now.on(nw, Sa.Rows.role(b, rs)))), k, c0), ws, s, gs, found, len)) : Roomed((o2 => ws2 => h2 => Sa.Main.runs(He.Of(y, max, st, ps, gs, b, cs, q), run, i, nw, rs, t, o2, ws2, h2)), gs, 1n+a, Gc.Tree.count(Ss.Call.trees(Sa.Now.on(nw, Sa.Rows.role(b, rs)))), b, c0, bk, sw, n, _)
      first.goes(Nat.is_lt(at, Nat.add(1n+a, Gc.Regs.hp(r))), n, (o2 => ws2 => h2 => Sa.Main.runs(He.Of(y, max, st, ps, gs, b, cs, q), run, i, nw, rs, t, o2, ws2, h2)), o, a, Ss.Call.fn(Sa.Now.on(nw, Sa.Rows.role(b, rs))), Gc.Tree.count(Ss.Call.trees(Sa.Now.on(nw, Sa.Rows.role(b, rs)))), k, b, c0, bk, sw, ws, len, m, r, g, new, old, gs, found2, fits.of(y, max, st, ps, fine, m, r, g, new, old, live, a, small), at, mark, {==}, room, main)

def goes.of(+y: Rt.Layout, +max: Nat, +st: Bls(), +ps: Pts(), +gs: Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +i: Sa.Place, +nw: Sa.Now, +rs: List<&2, Sa.Row>, +t: Ro.Talk, +fine: Ss.Fix.fine(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}), +o: Ss.Go, +ws: Ws(), +h: Ss.Here, +main: Sa.Main.runs(He.Of(y, max, st, ps, gs, b, cs, q), run, i, nw, rs, t, o, ws, h), +names: {Ss.Go.fn(o) == Some{Ss.Call.fn(Sa.Now.on(nw, Sa.Rows.role(b, rs)))} : Maybe<&2, Nt.Fn>}, +live: Ss.Here.live(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}, h), +tight: Ss.Here.room(h, 0n), +all: Ss.Here.all(h, Ss.Call.trees(Sa.Now.on(nw, Sa.Rows.role(b, rs))), ws), +marked: Mk.Here.marked(h), +m0: Nat, +small: Gc.Le(m0, U32.to_nat(Gc.Ask.most())), +c0: Nt.Ins, +bk: Nat, +sw: H.Ws(), +hm: Nt.Home, th: Found(gs, Sa.Now.on(nw, Sa.Rows.role(b, rs)), m0, hm, b, c0, bk, sw), +room: Ss.Here.room(h, m0), +n: Nat) -> Roomed((o2 => ws2 => h2 => Sa.Main.runs(He.Of(y, max, st, ps, gs, b, cs, q), run, i, nw, rs, t, o2, ws2, h2)), gs, m0, Gc.Tree.count(Ss.Call.trees(Sa.Now.on(nw, Sa.Rows.role(b, rs)))), b, c0, bk, sw, n, Ss.Go.run(n, o, ws, Ss.Here.state(h), gs)):
  match th:
    case Inl{+e}:
      Inr{Inl{(o, (ws, (h, (n, (Cs.run.at(Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps, gs, fine, Sa.Now.on(nw, Sa.Rows.role(b, rs)), Ss.Call.fn(Sa.Now.on(nw, Sa.Rows.role(b, rs))), m0, small, c0, e, o, ws, h, n, names, live, all, room), ((K.le.refl(n), L.le.up(1n, n)), (room, main)))))))}}
    case Inr{Tuple{+a, Tuple{+v, Tuple{+ea, Tuple{+e1, +e2}}}}}:
      %Equal.sym(Nat, m0, 1n+a, ea) : Roomed((o2 => ws2 => h2 => Sa.Main.runs(He.Of(y, max, st, ps, gs, b, cs, q), run, i, nw, rs, t, o2, ws2, h2)), gs, _, Gc.Tree.count(Ss.Call.trees(Sa.Now.on(nw, Sa.Rows.role(b, rs)))), b, c0, bk, sw, n, Ss.Go.run(n, o, ws, Ss.Here.state(h), gs))
      two.goes(y, max, st, ps, gs, b, cs, q, run, i, nw, rs, t, fine, o, ws, h, main, names, live, all, marked, a, (%ea : Gc.Le(_, U32.to_nat(Gc.Ask.most())); small), Nt.Home.fn(hm, v), c0, bk, sw, e1, e2, (%ea : Ss.Here.room(h, _); room), n)

def goes(+y: Rt.Layout, +max: Nat, +st: Bls(), +ps: Pts(), +gs: Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +i: Sa.Place, +nw: Sa.Now, +rs: List<&2, Sa.Row>, +t: Ro.Talk, +fine: Ss.Fix.fine(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}), +o: Ss.Go, +ws: Ws(), +h: Ss.Here, +main: Sa.Main.runs(He.Of(y, max, st, ps, gs, b, cs, q), run, i, nw, rs, t, o, ws, h), +m0: Nat, +small: Gc.Le(m0, U32.to_nat(Gc.Ask.most())), +c0: Nt.Ins, +bk: Nat, +sw: H.Ws(), +hm: Nt.Home, th: Found(gs, Sa.Now.on(nw, Sa.Rows.role(b, rs)), m0, hm, b, c0, bk, sw), +room: Ss.Here.room(h, m0), +n: Nat) -> Roomed((o2 => ws2 => h2 => Sa.Main.runs(He.Of(y, max, st, ps, gs, b, cs, q), run, i, nw, rs, t, o2, ws2, h2)), gs, m0, Gc.Tree.count(Ss.Call.trees(Sa.Now.on(nw, Sa.Rows.role(b, rs)))), b, c0, bk, sw, n, Ss.Go.run(n, o, ws, Ss.Here.state(h), gs)):
  (_, (_, (_, ((+marked, _), (((+names, _), ((+live, +tight), (+all, _))), _))))) = main
  goes.of(y, max, st, ps, gs, b, cs, q, run, i, nw, rs, t, fine, o, ws, h, main, names, live, tight, all, marked, m0, small, c0, bk, sw, hm, th, room, n)

# With no room
# ------------

def Roomy(+gs: Funs(), +c: Ss.Call, +a: Nat, +o: Ss.Go, +ws: Ws(), +h: Ss.Here, +n: Nat) -> Data:
  Either<&2, &2, Ss.Here.room(h, a), We.Asks(n, Ss.Go.run(n, o, ws, Ss.Here.state(h), gs), Gc.Tree.count(Ss.Call.trees(c)), a, Ss.Call.fn(c), ws, Ss.Here.state(h), gs)>

def two.asks(+y: Rt.Layout, +max: Nat, +st: Bls(), +ps: Pts(), +gs: Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +i: Sa.Place, +nw: Sa.Now, +rs: List<&2, Sa.Row>, +t: Ro.Talk, +fine: Ss.Fix.fine(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}), +o: Ss.Go, +ws: Ws(), h: Ss.Here, +names: {Ss.Go.fn(o) == Some{Ss.Call.fn(Sa.Now.on(nw, Sa.Rows.role(b, rs)))} : Maybe<&2, Nt.Fn>}, +live: Ss.Here.live(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}, h), +all: Ss.Here.all(h, Ss.Call.trees(Sa.Now.on(nw, Sa.Rows.role(b, rs))), ws), +marked: Mk.Here.marked(h), +a: Nat, +small: Gc.Le(1n+a, U32.to_nat(Gc.Ask.most())), +k: Nt.Fn, +c0: Nt.Ins,
  +found: {Nt.Fun.find(gs, Ss.Call.fn(Sa.Now.on(nw, Sa.Rows.role(b, rs)))) == Some{Nt.Fun{Ss.Call.fn(Sa.Now.on(nw, Sa.Rows.role(b, rs))), Gc.Tree.count(Ss.Call.trees(Sa.Now.on(nw, Sa.Rows.role(b, rs)))), Mk.First(a, Ss.Call.fn(Sa.Now.on(nw, Sa.Rows.role(b, rs))), Gc.Tree.count(Ss.Call.trees(Sa.Now.on(nw, Sa.Rows.role(b, rs)))), k, c0)}} : Maybe<&2, Nt.Fun>}, +n: Nat) -> Roomy(gs, Sa.Now.on(nw, Sa.Rows.role(b, rs)), 1n+a, o, ws, h, n):
  match h live all marked:
    case Ss.Here{+m, +r, +g, +new, +old} +live +all +marked:
      +s = Hp.State.of(m, r, g)
      +len = Cp.all.count(Ss.Call.trees(Sa.Now.on(nw, Sa.Rows.role(b, rs))), m, new, old, ws, all)
      We.gate(Nat.is_lt(Hp.Regs.lim(r), Nat.add(1n+a, Gc.Regs.hp(r))), a, r, n, Ss.Go.run(n, o, ws, s, gs), Gc.Tree.count(Ss.Call.trees(Sa.Now.on(nw, Sa.Rows.role(b, rs)))), Ss.Call.fn(Sa.Now.on(nw, Sa.Rows.role(b, rs))), ws, s, gs, {==}, +lt =>
        (%Equal.sym(Nt.Res, Ss.Go.run(n, o, ws, s, gs), Nt.Ins.run(n, Mk.First(a, Ss.Call.fn(Sa.Now.on(nw, Sa.Rows.role(b, rs))), Gc.Tree.count(Ss.Call.trees(Sa.Now.on(nw, Sa.Rows.role(b, rs)))), k, c0), ws, s, gs), first.run(n, o, Ss.Call.fn(Sa.Now.on(nw, Sa.Rows.role(b, rs))), names, Gc.Tree.count(Ss.Call.trees(Sa.Now.on(nw, Sa.Rows.role(b, rs)))), Mk.First(a, Ss.Call.fn(Sa.Now.on(nw, Sa.Rows.role(b, rs))), Gc.Tree.count(Ss.Call.trees(Sa.Now.on(nw, Sa.Rows.role(b, rs)))), k, c0), ws, s, gs, found, len)) : We.Asks(n, _, Gc.Tree.count(Ss.Call.trees(Sa.Now.on(nw, Sa.Rows.role(b, rs)))), 1n+a, Ss.Call.fn(Sa.Now.on(nw, Sa.Rows.role(b, rs))), ws, s, gs);
          first.asks(n, a, Ss.Call.fn(Sa.Now.on(nw, Sa.Rows.role(b, rs))), Gc.Tree.count(Ss.Call.trees(Sa.Now.on(nw, Sa.Rows.role(b, rs)))), k, c0, ws, len, m, r, g, gs, fits.of(y, max, st, ps, fine, m, r, g, new, old, live, a, small), marked, lt)))

def plain.or(m0: Nat, +y: Rt.Layout, +max: Nat, +st: Bls(), +ps: Pts(), +gs: Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +i: Sa.Place, +nw: Sa.Now, +rs: List<&2, Sa.Row>, +t: Ro.Talk, +fine: Ss.Fix.fine(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}), +o: Ss.Go, +ws: Ws(), +h: Ss.Here, +names: {Ss.Go.fn(o) == Some{Ss.Call.fn(Sa.Now.on(nw, Sa.Rows.role(b, rs)))} : Maybe<&2, Nt.Fn>}, +live: Ss.Here.live(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}, h), +tight: Ss.Here.room(h, 0n), +all: Ss.Here.all(h, Ss.Call.trees(Sa.Now.on(nw, Sa.Rows.role(b, rs))), ws), +small: Gc.Le(m0, U32.to_nat(Gc.Ask.most())), +c0: Nt.Ins,
  +found: {Nt.Fun.find(gs, Ss.Call.fn(Sa.Now.on(nw, Sa.Rows.role(b, rs)))) == Some{Se.Fun.of(m0, Ss.Call.fn(Sa.Now.on(nw, Sa.Rows.role(b, rs))), Gc.Tree.count(Ss.Call.trees(Sa.Now.on(nw, Sa.Rows.role(b, rs)))), c0)} : Maybe<&2, Nt.Fun>}, +n: Nat) -> Roomy(gs, Sa.Now.on(nw, Sa.Rows.role(b, rs)), m0, o, ws, h, n):
  match m0:
    case 0n:
      Inl{tight}
    case 1n+(+a):
      Cs.asks.at(Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps, gs, fine, Sa.Now.on(nw, Sa.Rows.role(b, rs)), Ss.Call.fn(Sa.Now.on(nw, Sa.Rows.role(b, rs))), a, small, c0, found, o, ws, h, n, names, live, all)

def ask.of(+y: Rt.Layout, +max: Nat, +st: Bls(), +ps: Pts(), +gs: Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +i: Sa.Place, +nw: Sa.Now, +rs: List<&2, Sa.Row>, +t: Ro.Talk, +fine: Ss.Fix.fine(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}), +o: Ss.Go, +ws: Ws(), +h: Ss.Here, +names: {Ss.Go.fn(o) == Some{Ss.Call.fn(Sa.Now.on(nw, Sa.Rows.role(b, rs)))} : Maybe<&2, Nt.Fn>}, +live: Ss.Here.live(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}, h), +tight: Ss.Here.room(h, 0n), +all: Ss.Here.all(h, Ss.Call.trees(Sa.Now.on(nw, Sa.Rows.role(b, rs))), ws), +marked: Mk.Here.marked(h), +m0: Nat, +small: Gc.Le(m0, U32.to_nat(Gc.Ask.most())), +c0: Nt.Ins, +bk: Nat, +sw: H.Ws(), +hm: Nt.Home, th: Found(gs, Sa.Now.on(nw, Sa.Rows.role(b, rs)), m0, hm, b, c0, bk, sw), +n: Nat) -> Roomy(gs, Sa.Now.on(nw, Sa.Rows.role(b, rs)), m0, o, ws, h, n):
  match th:
    case Inl{+e}:
      plain.or(m0, y, max, st, ps, gs, b, cs, q, run, i, nw, rs, t, fine, o, ws, h, names, live, tight, all, small, c0, e, n)
    case Inr{Tuple{+a, Tuple{+v, Tuple{+ea, Tuple{+e1, _}}}}}:
      %Equal.sym(Nat, m0, 1n+a, ea) : Roomy(gs, Sa.Now.on(nw, Sa.Rows.role(b, rs)), _, o, ws, h, n)
      two.asks(y, max, st, ps, gs, b, cs, q, run, i, nw, rs, t, fine, o, ws, h, names, live, all, marked, a, (%ea : Gc.Le(_, U32.to_nat(Gc.Ask.most())); small), Nt.Home.fn(hm, v), c0, e1, n)

def ask(+y: Rt.Layout, +max: Nat, +st: Bls(), +ps: Pts(), +gs: Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +i: Sa.Place, +nw: Sa.Now, +rs: List<&2, Sa.Row>, +t: Ro.Talk, +fine: Ss.Fix.fine(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}), +o: Ss.Go, +ws: Ws(), +h: Ss.Here, +main: Sa.Main.runs(He.Of(y, max, st, ps, gs, b, cs, q), run, i, nw, rs, t, o, ws, h), +m0: Nat, +small: Gc.Le(m0, U32.to_nat(Gc.Ask.most())), +c0: Nt.Ins, +bk: Nat, +sw: H.Ws(), +hm: Nt.Home, th: Found(gs, Sa.Now.on(nw, Sa.Rows.role(b, rs)), m0, hm, b, c0, bk, sw), +n: Nat) -> Roomy(gs, Sa.Now.on(nw, Sa.Rows.role(b, rs)), m0, o, ws, h, n):
  (_, (_, (_, ((+marked, _), (((+names, _), ((+live, +tight), (+all, _))), _))))) = main
  ask.of(y, max, st, ps, gs, b, cs, q, run, i, nw, rs, t, fine, o, ws, h, names, live, tight, all, marked, m0, small, c0, bk, sw, hm, th, n)

# FACT walk
# ---------

def left.up(+j: Nat, +n: Nat, +m: Nat, l: Ch.Left(1n, n, m)) -> Ch.Left(3n, 2n+n, m):
  (lo, hi) = l
  (K.le.trans(m, n, 2n+n, lo, L.le.up(2n, n)), hi)

def goes.up(-Q: Ss.Go -> Ws() -> Ss.Here -> Data, +gs: Funs(), +m0: Nat, +c: Nt.Ins, +n: Nat, +e: Nt.Res, h: Goes(Q, gs, m0, c, 1n, n, e)) -> Goes(Q, gs, m0, c, 3n, 2n+n, e):
  (+o, (+ws, (+k, (+m, (q, (l, more)))))) = h
  (o, (ws, (k, (m, (q, (left.up(0n, n, m, l), more))))))

def left.same(+n: Nat, +m: Nat, l: Ch.Left(1n, n, m)) -> Ch.Left(3n, n, m):
  (lo, hi) = l
  (lo, K.le.trans(n, 1n+m, 3n+m, hi, L.le.up(2n, 1n+m)))

def goes.same(-Q: Ss.Go -> Ws() -> Ss.Here -> Data, +gs: Funs(), +m0: Nat, +c: Nt.Ins, +n: Nat, +e: Nt.Res, h: Goes(Q, gs, m0, c, 1n, n, e)) -> Goes(Q, gs, m0, c, 3n, n, e):
  (+o, (+ws, (+k, (+m, (q, (l, more)))))) = h
  (o, (ws, (k, (m, (q, (left.same(n, m, l), more))))))

def same.up(-Q: Ss.Go -> Ws() -> Ss.Here -> Data, +max: Nat, +gs: Funs(), +m0: Nat, +n0: Nat, +b: Nat, +c0: Nt.Ins, +bk: Nat, +sw: H.Ws(), +n: Nat, +e: Nt.Res, r: Roomed(Q, gs, m0, n0, b, c0, bk, sw, n, e)) -> Walk(Q, max, gs, m0, n0, b, c0, bk, sw, n, e):
  match r:
    case Inl{Tuple{+z, more}}:
      Inl{(more, (%Equal.sym(Nat, n, 0n, z) : Gc.Lt(_, Big(max)); {==}))}
    case Inr{Inl{g}}:
      Inr{Inr{Inl{goes.same(Q, gs, m0, c0, n, e, g)}}}
    case Inr{Inr{g}}:
      Inr{Inr{Inr{goes.same(Q, gs, m0, Ma.Site.ins(c0, b, bk, sw, n0, Nil{}), n, e, g)}}}

def then.up(-Q: Ss.Go -> Ws() -> Ss.Here -> Data, +max: Nat, +gs: Funs(), +m0: Nat, +n0: Nat, +b: Nat, +c0: Nt.Ins, +bk: Nat, +sw: H.Ws(), +n: Nat, +e: Nt.Res, r: Roomed(Q, gs, m0, n0, b, c0, bk, sw, n, e)) -> Walk(Q, max, gs, m0, n0, b, c0, bk, sw, 2n+n, e):
  match r:
    case Inl{Tuple{+z, more}}:
      Inl{(more, (%Equal.sym(Nat, n, 0n, z) : Gc.Lt(2n+_, Big(max)); {==}))}
    case Inr{Inl{g}}:
      Inr{Inr{Inl{goes.up(Q, gs, m0, c0, n, e, g)}}}
    case Inr{Inr{g}}:
      Inr{Inr{Inr{goes.up(Q, gs, m0, Ma.Site.ins(c0, b, bk, sw, n0, Nil{}), n, e, g)}}}

def after(+y: Rt.Layout, +max: Nat, +st: Bls(), +ps: Pts(), +gs: Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +i: Sa.Place, +nw: Sa.Now, +rs: List<&2, Sa.Row>, +t: Ro.Talk, +fine: Ss.Fix.fine(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}), +m0: Nat, +small: Gc.Le(m0, U32.to_nat(Gc.Ask.most())), +c0: Nt.Ins, +bk: Nat, +sw: H.Ws(), +hm: Nt.Home, +th: Found(gs, Sa.Now.on(nw, Sa.Rows.role(b, rs)), m0, hm, b, c0, bk, sw), +p: Nat, +e: Nt.Res, r: He.Asked((o2 => ws2 => h2 => Sa.Main.runs(He.Of(y, max, st, ps, gs, b, cs, q), run, i, nw, rs, t, o2, ws2, h2)), max, gs, Ss.Call.fn(Sa.Now.on(nw, Sa.Rows.role(b, rs))), m0, p, e)) -> Walk((o2 => ws2 => h2 => Sa.Main.runs(He.Of(y, max, st, ps, gs, b, cs, q), run, i, nw, rs, t, o2, ws2, h2)), max, gs, m0, Gc.Tree.count(Ss.Call.trees(Sa.Now.on(nw, Sa.Rows.role(b, rs)))), b, c0, bk, sw, 1n+p, e):
  match r:
    case Inl{Tuple{more, +lt}}:
      Inl{(more, K.lt.le.lt(p, Gc.Steps(max), 8n+Gc.Steps(max), lt, L.le.up(8n, Gc.Steps(max))))}
    case Inr{Inl{m}}:
      Inr{Inl{m}}
    case Inr{Inr{Tuple{+u, Tuple{+ws2, Tuple{+h2, Tuple{+ep, Tuple{+er, Tuple{+room, +main}}}}}}}}:
      +o2 = {Ss.Go.goto{Nt.Wd.hdr{0n, Ss.Call.fn(Sa.Now.on(nw, Sa.Rows.role(b, rs)))}} : Ss.Go}
      %Equal.sym(Nat, p, 1n+u, ep) : Walk((o2 => ws2 => h2 => Sa.Main.runs(He.Of(y, max, st, ps, gs, b, cs, q), run, i, nw, rs, t, o2, ws2, h2)), max, gs, m0, Gc.Tree.count(Ss.Call.trees(Sa.Now.on(nw, Sa.Rows.role(b, rs)))), b, c0, bk, sw, 1n+_, e)
      %Equal.sym(Nt.Res, e, Ss.Go.run(u, o2, ws2, Ss.Here.state(h2), gs), er) : Walk((o2 => ws2 => h2 => Sa.Main.runs(He.Of(y, max, st, ps, gs, b, cs, q), run, i, nw, rs, t, o2, ws2, h2)), max, gs, m0, Gc.Tree.count(Ss.Call.trees(Sa.Now.on(nw, Sa.Rows.role(b, rs)))), b, c0, bk, sw, 2n+u, _)
      then.up((o2 => ws2 => h2 => Sa.Main.runs(He.Of(y, max, st, ps, gs, b, cs, q), run, i, nw, rs, t, o2, ws2, h2)), max, gs, m0, Gc.Tree.count(Ss.Call.trees(Sa.Now.on(nw, Sa.Rows.role(b, rs)))), b, c0, bk, sw, u, Ss.Go.run(u, o2, ws2, Ss.Here.state(h2), gs), goes(y, max, st, ps, gs, b, cs, q, run, i, nw, rs, t, fine, o2, ws2, h2, main, m0, small, c0, bk, sw, hm, th, room, u))

def asked(n: Nat, +y: Rt.Layout, +max: Nat, +st: Bls(), +ps: Pts(), +gs: Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +i: Sa.Place, +nw: Sa.Now, +rs: List<&2, Sa.Row>, +t: Ro.Talk, +fine: Ss.Fix.fine(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}), +pays: Py.Pays, +asks: He.Asks(y, pays, b, gs), +o: Ss.Go, +ws: Ws(), +h: Ss.Here, +main: Sa.Main.runs(He.Of(y, max, st, ps, gs, b, cs, q), run, i, nw, rs, t, o, ws, h), +few: Gc.Le(Gc.Tree.count(Ss.Call.trees(Sa.Now.on(nw, Sa.Rows.role(b, rs)))), U32.to_nat(40)), +m0: Nat, +small: Gc.Le(m0, U32.to_nat(Gc.Ask.most())), +c0: Nt.Ins, +bk: Nat, +sw: H.Ws(), +hm: Nt.Home, +th: Found(gs, Sa.Now.on(nw, Sa.Rows.role(b, rs)), m0, hm, b, c0, bk, sw), +e: Nt.Res, k: We.Asks(n, e, Gc.Tree.count(Ss.Call.trees(Sa.Now.on(nw, Sa.Rows.role(b, rs)))), m0, Ss.Call.fn(Sa.Now.on(nw, Sa.Rows.role(b, rs))), ws, Ss.Here.state(h), gs)) -> Walk((o2 => ws2 => h2 => Sa.Main.runs(He.Of(y, max, st, ps, gs, b, cs, q), run, i, nw, rs, t, o2, ws2, h2)), max, gs, m0, Gc.Tree.count(Ss.Call.trees(Sa.Now.on(nw, Sa.Rows.role(b, rs)))), b, c0, bk, sw, n, e):
  match n k:
    case 0n more:
      Inl{(more, {==})}
    case 1n+(+p) +er:
      %Equal.sym(Nt.Res, e, Gc.Fn.run(p, Nt.Fn.rt{Se.Rt.collect(Gc.Tree.count(Ss.Call.trees(Sa.Now.on(nw, Sa.Rows.role(b, rs)))))}, Cr.Ls(ws, m0, Ss.Call.fn(Sa.Now.on(nw, Sa.Rows.role(b, rs)))), Ss.Here.state(h), gs), er) : Walk((o2 => ws2 => h2 => Sa.Main.runs(He.Of(y, max, st, ps, gs, b, cs, q), run, i, nw, rs, t, o2, ws2, h2)), max, gs, m0, Gc.Tree.count(Ss.Call.trees(Sa.Now.on(nw, Sa.Rows.role(b, rs)))), b, c0, bk, sw, 1n+p, _)
      after(y, max, st, ps, gs, b, cs, q, run, i, nw, rs, t, fine, m0, small, c0, bk, sw, hm, th, p, Gc.Fn.run(p, Nt.Fn.rt{Se.Rt.collect(Gc.Tree.count(Ss.Call.trees(Sa.Now.on(nw, Sa.Rows.role(b, rs)))))}, Cr.Ls(ws, m0, Ss.Call.fn(Sa.Now.on(nw, Sa.Rows.role(b, rs)))), Ss.Here.state(h), gs), He.runs(y, pays, max, st, ps, gs, b, asks, cs, q, run, i, nw, rs, t, o, ws, h, main, few, m0, small, p))

def gated(+y: Rt.Layout, +max: Nat, +st: Bls(), +ps: Pts(), +gs: Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +i: Sa.Place, +nw: Sa.Now, +rs: List<&2, Sa.Row>, +t: Ro.Talk, +fine: Ss.Fix.fine(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}), +pays: Py.Pays, +asks: He.Asks(y, pays, b, gs), +o: Ss.Go, +ws: Ws(), +h: Ss.Here, +main: Sa.Main.runs(He.Of(y, max, st, ps, gs, b, cs, q), run, i, nw, rs, t, o, ws, h), +few: Gc.Le(Gc.Tree.count(Ss.Call.trees(Sa.Now.on(nw, Sa.Rows.role(b, rs)))), U32.to_nat(40)), +m0: Nat, +small: Gc.Le(m0, U32.to_nat(Gc.Ask.most())), +c0: Nt.Ins, +bk: Nat, +sw: H.Ws(), +hm: Nt.Home, +th: Found(gs, Sa.Now.on(nw, Sa.Rows.role(b, rs)), m0, hm, b, c0, bk, sw), +n: Nat, g: Roomy(gs, Sa.Now.on(nw, Sa.Rows.role(b, rs)), m0, o, ws, h, n)) -> Walk((o2 => ws2 => h2 => Sa.Main.runs(He.Of(y, max, st, ps, gs, b, cs, q), run, i, nw, rs, t, o2, ws2, h2)), max, gs, m0, Gc.Tree.count(Ss.Call.trees(Sa.Now.on(nw, Sa.Rows.role(b, rs)))), b, c0, bk, sw, n, Ss.Go.run(n, o, ws, Ss.Here.state(h), gs)):
  match g:
    case Inl{+room}:
      same.up((o2 => ws2 => h2 => Sa.Main.runs(He.Of(y, max, st, ps, gs, b, cs, q), run, i, nw, rs, t, o2, ws2, h2)), max, gs, m0, Gc.Tree.count(Ss.Call.trees(Sa.Now.on(nw, Sa.Rows.role(b, rs)))), b, c0, bk, sw, n, Ss.Go.run(n, o, ws, Ss.Here.state(h), gs), goes(y, max, st, ps, gs, b, cs, q, run, i, nw, rs, t, fine, o, ws, h, main, m0, small, c0, bk, sw, hm, th, room, n))
    case Inr{k}:
      asked(n, y, max, st, ps, gs, b, cs, q, run, i, nw, rs, t, fine, pays, asks, o, ws, h, main, few, m0, small, c0, bk, sw, hm, th, Ss.Go.run(n, o, ws, Ss.Here.state(h), gs), k)

# FACT
def walk(+y: Rt.Layout, +max: Nat, +st: Bls(), +ps: Pts(), +gs: Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +i: Sa.Place, +nw: Sa.Now, +rs: List<&2, Sa.Row>, +t: Ro.Talk, +fine: Ss.Fix.fine(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, max, st, ps}), +pays: Py.Pays, +asks: He.Asks(y, pays, b, gs), +o: Ss.Go, +ws: Ws(), +h: Ss.Here, +main: Sa.Main.runs(He.Of(y, max, st, ps, gs, b, cs, q), run, i, nw, rs, t, o, ws, h), +few: Gc.Le(Gc.Tree.count(Ss.Call.trees(Sa.Now.on(nw, Sa.Rows.role(b, rs)))), U32.to_nat(40)), +m0: Nat, +small: Gc.Le(m0, U32.to_nat(Gc.Ask.most())), +c0: Nt.Ins, +bk: Nat, +sw: H.Ws(), +hm: Nt.Home, +th: Found(gs, Sa.Now.on(nw, Sa.Rows.role(b, rs)), m0, hm, b, c0, bk, sw), +n: Nat) -> Walk((o2 => ws2 => h2 => Sa.Main.runs(He.Of(y, max, st, ps, gs, b, cs, q), run, i, nw, rs, t, o2, ws2, h2)), max, gs, m0, Gc.Tree.count(Ss.Call.trees(Sa.Now.on(nw, Sa.Rows.role(b, rs)))), b, c0, bk, sw, n, Ss.Go.run(n, o, ws, Ss.Here.state(h), gs)):
  gated(y, max, st, ps, gs, b, cs, q, run, i, nw, rs, t, fine, pays, asks, o, ws, h, main, few, m0, small, c0, bk, sw, hm, th, n, ask(y, max, st, ps, gs, b, cs, q, run, i, nw, rs, t, fine, o, ws, h, main, m0, small, c0, bk, sw, hm, th, n))
