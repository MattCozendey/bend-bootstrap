# The cut of a frame comes to its hook
# ====================================
#
# FACT law: Cut.law of steps.bend, for the main that the builder gives. The facts of this main come from Main.is_of, the function of the cut from cut_role.bend, the way of
# the cut in Flow from cut_way.bend, and its run from cut_step.bend. fits, laid and room: what the memory of a target gives.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/impl.bend as Se
import ../../../../Compiler/Select/proofs/layout.bend as Lm
import ../../../../Compiler/Select/proofs/sim_block.bend as Bk
import ../../../../Compiler/Select/proofs/sim_found.bend as Fd
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/valid.bend as V
import ../../../Pair/body.bend as Bo
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../../../Pair/tuning.bend as Tu
import ../../../Wasm/tuning.bend as Tune
import ../../../Spirv/tuning.bend as Stu
import ../../../shared/target.bend as Tg
import ../block.bend as Bl
import ../collect.bend as Co
import ../cut.bend as Cu
import ../main.bend as Ma
import ../names.bend as Nm
import ../pays.bend as Py
import ../slots.bend as Sl
import ./any/fine.bend as Hv
import ./asks_role.bend as As
import ./built.bend as Bt
import ./closed.bend as Cl
import ./collect_laid.bend as La
import ./collect_room.bend as Rm
import ./cut_role.bend as Cr
import ./cut_step.bend as Cs
import ./cut_way.bend as Cw
import ./home_found.bend as Hf
import ./hook_source.bend as Hs
import ./main_end_spec.bend as Me
import ./main_row_spec.bend as Ms
import ./main_settle.bend as Sm
import ./role_fine.bend as Rf
import ./state.bend as Sa
import ./steps.bend as Sb
import ./stubs.bend as St
import ./talk_held.bend as Th
import ./valid_hook.bend as Vh
import ./valid_roles.bend as Vr
import ./value_main.bend as Vm
import ./layout_fits.bend as Lf
import ./valid_big.bend as Bg

def Bls() -> Data:
  List<&2, Fl.Block>

def Pts() -> Data:
  List<&2, Fs.Part>

def Bytes() -> Data:
  Tg.Bytes()

# what the slots of the target have
def Slots.room(+y: Rt.Layout) -> Data:
  +a = Rt.Layout.start(y)
  +c = U32.to_nat(Sl.Slots.count())
  +z = Sl.Layout.role(y)
  Gc.And(Gc.Le(40n, a), Gc.And(Gc.Le(Nat.add(c, Nat.add(a, c)), Rt.Layout.start(z)), Gc.Le(Nat.add(c, Nat.add(a, c)), Rt.Layout.old(z))))

# The blocks and the functions
# ----------------------------

# those of Flow, as the role has them
def First.of(~limits: Cfg.Limits, +st: Bls()) -> Bls():
  +s2 = Se.Home.blocks(~limits, st)
  St.Cat(s2, Sa.Stubs(St.Next(s2)))

def slots.in(+b: Nat, +y: Rt.Layout, +pays: Py.Pays, +a: Nat, +c: Nat, +ds: List<&2, Nt.Fun>, +bs: List<&2, Nt.Fun>, +gs: Cl.Funs(), h: Gc.Funs.in(Ma.Role.funs(b, y, pays, Sl.Slots{a, c}, ds, bs), gs)) -> Sm.Slots.linked(b, a, c, gs):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{free, Tuple{trim, _}}}}}}}}}}:
      (free, trim)

def slots.of(~memory: Rt.Layout, +q: Fs.Prog, +names: Bo.Names, +x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, h: Ms.Main.built(Sb.Main.made(~memory, q), names, Sa.Role{x, gs, b, Sl.Slots.of(memory), cs, pg})) ->
  Sm.Slots.linked(b, Rt.Layout.start(memory), U32.to_nat(Sl.Slots.count()), gs):
  (_, (_, (_, (_, fs)))) = h
  slots.in(b, Sl.Layout.role(memory), Tu.pays(), Rt.Layout.start(memory), U32.to_nat(Sl.Slots.count()), Co.Collect.funs(Ma.Code.collect(b), memory), Bl.Block.funs(Ma.Code.block(b), Nm.Prog.names(q), Bl.No()), gs, fs)

def hook.in(+B: Bls(), h: Hf.Founds([Vh.Hook.block(Cu.End.value{})], B)) -> Vm.Has.hook(B):
  (e, _) = h
  e

def fits.in(+g: Nt.Fn, +n: Nat, +d: Fl.Code, h: Fd.Found(Fl.Block{g, Fl.Way.frame{}, n, d}, g, Fs.Room.most())) -> Ss.T(Fl.Code.fits(d, U32.to_nat(Fs.Room.most()))):
  (a, _) = h
  K.and.r(Fl.Way.fits(Fl.Way.frame{}, n), Fl.Code.fits(d, U32.to_nat(Fs.Room.most())), Bk.fits.of(g, Fl.Way.frame{}, n, d, Fs.Room.most(), a))

# The values of the frame
# -----------------------

def eq.if(b: Bool, +n: Nat, +m: Nat, +c: Fl.Code, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +e: {Nat.is_eq(n, m) == b : Bool}, no: {Fl.Step.start(b, c, vs, fs) == Fl.Step.wrong{} : Fl.Step} -> Empty) -> {n == m : Nat}:
  match b:
    case True{}:
      K.eq.nat(n, m, e)
    case False{}:
      Empty.absurd({n == m : Nat}, no({==}))

# the block of a frame takes as many values as are there, or the source program is wrong
def long(+bs: Bls(), +u: Nt.Fn, +n: Nat, +c: Fl.Code, +v: Fl.Val, +vs: Fl.Val, +ks: List<&2, Fl.Frame>, +h: {Fl.Block.find(bs, u) == Some{Fl.Block{u, Fl.Way.frame{}, n, c}} : Maybe<&2, Fl.Block>}, right: Vm.Right(bs, Fl.Step.ret(bs, v, Con{Fl.Frame{u, vs}, ks}))) -> {n == 1n+Fl.Val.length(vs) : Nat}:
  eq.if(Nat.is_eq(n, 1n+Fl.Val.length(vs)), n, 1n+Fl.Val.length(vs), c, Fl.Val.con{v, vs}, ks, {==}, e =>
    right(0n)((%Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(bs, u), Some{Fl.Block{u, Fl.Way.frame{}, n, c}}, h) : {Fl.Step.enter(_, Fl.Way.frame{}, Fl.Val.con{v, vs}, ks) == Fl.Step.wrong{} : Fl.Step}; e)))

def Cut.with(+bs: Bls(), +B: Bls(), +gs: Cl.Funs(), +u: Nt.Fn, +g: Nt.Fn, +n: Nat, +c: Fl.Code, +d: Fl.Code) -> Data:
  Gc.And({Fl.Block.find(bs, u) == Some{Fl.Block{u, Fl.Way.frame{}, n, c}} : Maybe<&2, Fl.Block>}, Gc.And({Cu.Code.cut(c, n, [0n], Cu.End.value{}) == Some{d} : Maybe<&2, Fl.Code>},
    Gc.And({Fl.Block.find(B, g) == Some{Fl.Block{g, Fl.Way.frame{}, n, d}} : Maybe<&2, Fl.Block>}, {Nt.Fun.find(gs, g) == Some{Se.Block.fun(Fl.Block{g, Fl.Way.frame{}, n, d})} : Maybe<&2, Nt.Fun>})))

def Cut.long(+bs: Bls(), +B: Bls(), +gs: Cl.Funs(), +u: Nt.Fn, +g: Nt.Fn, +vs: Fl.Val) -> Data:
  Hp.Ex(Fl.Code, c => Hp.Ex(Fl.Code, d => Cut.with(bs, B, gs, u, g, 1n+Fl.Val.length(vs), c, d)))

def long.cut(+bs: Bls(), +B: Bls(), +gs: Cl.Funs(), +u: Nt.Fn, +g: Nt.Fn, +v: Fl.Val, +vs: Fl.Val, +ks: List<&2, Fl.Frame>, h: Cr.Cut.is(bs, B, gs, u, g), right: Vm.Right(bs, Fl.Step.ret(bs, v, Con{Fl.Frame{u, vs}, ks}))) -> Cut.long(bs, B, gs, u, g, vs):
  (+n, (+c, (+d, (+h1, (+h2, (+h3, +h4)))))) = h
  +e = {long(bs, u, n, c, v, vs, ks, h1, right) : {n == 1n+Fl.Val.length(vs) : Nat}}
  (c, (d, (%e : Cut.with(bs, B, gs, u, g, _, c, d); (h1, (h2, (h3, h4))))))

# The run
# -------

# Safe.law of steps.bend, once for each use of it: a function is used once
def Three(~limits: Cfg.Limits) -> Type:
  Sb.Safe.law(~limits) & Sb.Safe.law(~limits) & Sb.Safe.law(~limits)

def Four(~limits: Cfg.Limits) -> Type:
  Sb.Safe.law(~limits) & Three(~limits)

def safe(~limits: Cfg.Limits, s: Sb.Safe.law(~limits), +q: Fs.Prog, +w: Bytes(), +i: Bytes(), +us: List<&2, Bytes()>, +good: Sb.Run.good(~limits, Ro.Run{q, w, i, us})) -> Fs.Safe(q, i, us):
  +n => x => s(Ro.Run{q, w, i, us})(good)((n, x))

# the source program is not wrong where it gives v to the frame
def right.at(~limits: Cfg.Limits, s: Sb.Safe.law(~limits), +q: Fs.Prog, +w: Bytes(), +i: Bytes(), +us: List<&2, Bytes()>, +good: Sb.Run.good(~limits, Ro.Run{q, w, i, us}), +p: Sa.Place, +z: Fl.Step, +at: Sa.Run.at(Ro.Run{q, w, i, us}, p, z)) -> Vm.Right(Fs.Prog.blocks(q), z):
  Hs.right.of(Ro.Run{q, w, i, us}, p, z, at, safe(~limits, s, q, w, i, us, good))

# what the value y of an offer o is, but that it is a term
def Gives.for(+q: Fs.Prog, +w: Bytes(), +i: Bytes(), +us: List<&2, Bytes()>, +o: Pa.Offer, +v: Fl.Val) -> Type:
  @+path: Pa.Path -> @+k: Nat -> @+t: Pa.Offer -> Pa.Fork.at(q, i, us, path, k, t) -> Ro.Offer.is_like(o, t) ->
    Sigma<Nc.Beside, b => {Pa.Offer.beside(k, Fs.Prog.blocks(q), t) == Some{b} : Maybe<&2, Nc.Beside>} &
      (@+f: Fl.Frame -> @+fs: List<&2, Fl.Frame> -> Ro.Beside.is_safe(Fs.Prog.blocks(q), b, f, fs) -> Sigma<Fl.Val, u => Ro.Level.is_like(v, u) & Nc.Beside.gives(Fs.Prog.blocks(q), b, u)>)>

# LEMMA: with the code c of the frame and d of the cut
def coded(~memory: Rt.Layout, ~limits: Cfg.Limits, s: Three(~limits), +fits: V.T(Lm.Layout.fits(Sl.Layout.role(memory))), +laid: Rm.Laid(memory), +room: Slots.room(memory), +src: Rup.Source, +max: Nat, +names: Bo.Names, +st: Bls(), +ps: Pts(), +w: Bytes(), +i: Bytes(), +us: List<&2, Bytes()>, +good: Sb.Run.good(~limits, Ro.Run{Fs.Prog{st, ps}, w, i, us}), +e: {Ma.Prog.main(~memory, ~limits, ~Tu.pays(), Fs.Prog{st, ps}) == Some{src} : Maybe<&2, Rup.Source>}, +fine: Rf.Role.fine(Rf.Main.role(~memory, ~limits, Fs.Prog{st, ps}, src, Gc.Lim.none{}, max)),
  +built: Ms.Main.built(Sb.Main.made(~memory, Fs.Prog{st, ps}), names, Rf.Main.role(~memory, ~limits, Fs.Prog{st, ps}, src, Gc.Lim.none{}, max)), +t: Ro.Talk, +p: Sa.Place, +v: Fl.Val, +y: Fl.Val, +u: Nt.Fn, +vs: Fl.Val, +g1: Nt.Fn, +path: Pa.Path, +pk: Nat, +real: Pa.Offer, +o1: Pa.Offer, +tk: Th.Now, +rs: List<&2, Sa.Row>, +term: Ss.T(Fl.Val.is_term(y)), gives: Gives.for(Fs.Prog{st, ps}, w, i, us, o1, y), mr: Th.Mines.right(Ro.Run{Fs.Prog{st, ps}, w, i, us}, Sa.Rows.mines(rs)), +o: Ss.Go, +ws: List<&2, Nt.Wd>, +h: Ss.Here, +main: Sa.Main.cuts(Rf.Main.role(~memory, ~limits, Fs.Prog{st, ps}, src, Gc.Lim.none{}, max), Ro.Run{Fs.Prog{st, ps}, w, i, us}, p, v, y, Fl.Frame{u, vs}, Sa.Held{g1, path, pk, real, Th.Mine{o1, tk}}, rs, t, o, ws, h), +n: Nat,
  z: Cut.long(Fs.Prog.blocks(Fs.Prog{st, ps}), Fs.Prog.blocks(Rf.Prog.stubbed(Rf.Flow(~limits, Fs.Prog{st, ps}, Cu.End.value{}))), Rf.Src.funs(~memory, src), u, g1, vs)) -> Sb.Main.next(names, Rf.Main.role(~memory, ~limits, Fs.Prog{st, ps}, src, Gc.Lim.none{}, max), Ro.Run{Fs.Prog{st, ps}, w, i, us}, t, Sb.Cuts.far(p), Cs.Big(Rf.Main.role(~memory, ~limits, Fs.Prog{st, ps}, src, Gc.Lim.none{}, max)), n, Ss.Go.run(n, o, ws, Ss.Here.state(h), Rf.Src.funs(~memory, src))):
  (s1, (s2, s3)) = s
  (+at, ((+held, _), _)) = main
  (+c, (+d, (+h1, (+h2, (+h3, +h4))))) = z
  +q = {Fs.Prog{st, ps} : Fs.Prog}
  +ok = {Bt.ok(~limits, q, w, i, us, good) : V.T(Fs.Prog.is_ok(q))}
  +gs = Rf.Src.funs(~memory, src)
  +st2 = First.of(~limits, st)
  +ps2 = Rf.Homes(~limits, ps, Cu.End.value{})
  +B = Fs.Prog.blocks(Rf.Prog.stubbed(Rf.Flow(~limits, Fs.Prog{st, ps}, Cu.End.value{})))
  +b = Rf.First(~limits, q)
  +cs = Rf.Prog.cuts(q, Cu.End.value{})
  +m = {1n+Fl.Val.length(vs) : Nat}
  +js = Sa.Rows.role(b, rs)
  +ks = Sa.Rows.real(rs)
  +ret = Fl.Step.ret(Fs.Prog.blocks(q), v, Con{Fl.Frame{u, vs}, ks})
  +ff = {L.fst(Ss.Fix.fine(Ss.Fix{Sl.Layout.role(memory), Gc.Lim.none{}, max, First.of(~limits, st), Rf.Homes(~limits, ps, Cu.End.value{})}), Hv.Fine(gs), fine) : Ss.Fix.fine(Ss.Fix{Sl.Layout.role(memory), Gc.Lim.none{}, max, First.of(~limits, st), Rf.Homes(~limits, ps, Cu.End.value{})})}
  +hk = {hook.in(B, K.p2.snd(Hf.Founds(Cu.Cuts.blocks(cs), B), Hf.Founds([Vh.Hook.block(Cu.End.value{})], B), Rf.has.stubbed(~limits, q, Cu.End.value{}, Rf.flow(~limits, q, Cu.End.value{}, ok, Vr.main.apart(~memory, ~limits, q, src, e))))) : Vm.Has.hook(B)}
  Cs.cut(names, memory, max, st2, ps2, gs, b, cs, q, ((Cr.hook(~memory, ~limits, fits, src, st, ps, ok, e), slots.of(~memory, q, names, Ss.Fix{Sl.Layout.role(memory), Gc.Lim.none{}, max, First.of(~limits, st), Rf.Homes(~limits, ps, Cu.End.value{})}, gs, b, cs, q, built)), (ff, (L.snd(Ss.Fix.fine(Ss.Fix{Sl.Layout.role(memory), Gc.Lim.none{}, max, First.of(~limits, st), Rf.Homes(~limits, ps, Cu.End.value{})}), Hv.Fine(gs), fine), (room, hk)))),
    Tu.pays(), As.main(~memory, ~limits, laid, q, src, e, Gc.Lim.none{}, max, fine), w, i, us, t, p, v, y, u, vs, Sa.Held{g1, path, pk, real, Th.Mine{o1, tk}}, rs, c, d,
    (h2, (fits.in(g1, m, d, Fd.found(B, g1, Fl.Block{g1, Fl.Way.frame{}, m, d}, Fs.Room.most(), Bk.fine.fit(Sl.Layout.role(memory), Gc.Lim.none{}, max, st2, ps2, ff), h3)), Bk.found.fun(g1, Fl.Way.frame{}, m, d, gs, h4))),
    term, right.at(~limits, s1, q, w, i, us, good, p, ret, at), mr,
    Cw.answer.follows(q, w, i, us, cs, u, vs, g1, path, pk, real, o1, Th.Now.value{y}, v, y, held, (term, gives), B, hk, u, m, c, d, (h1, h2), js, ks, p, ((ok, safe(~limits, s2, q, w, i, us, good)), (safe(~limits, s3, q, w, i, us, good), at))),
    o, ws, h, main, n)

# LEMMA: the frame has a cut
def framed(~memory: Rt.Layout, ~limits: Cfg.Limits, s: Four(~limits), +fits: V.T(Lm.Layout.fits(Sl.Layout.role(memory))), +laid: Rm.Laid(memory), +room: Slots.room(memory), +src: Rup.Source, +max: Nat, +names: Bo.Names, +st: Bls(), +ps: Pts(), +w: Bytes(), +i: Bytes(), +us: List<&2, Bytes()>, +good: Sb.Run.good(~limits, Ro.Run{Fs.Prog{st, ps}, w, i, us}), +e: {Ma.Prog.main(~memory, ~limits, ~Tu.pays(), Fs.Prog{st, ps}) == Some{src} : Maybe<&2, Rup.Source>}, +fine: Rf.Role.fine(Rf.Main.role(~memory, ~limits, Fs.Prog{st, ps}, src, Gc.Lim.none{}, max)),
  +built: Ms.Main.built(Sb.Main.made(~memory, Fs.Prog{st, ps}), names, Rf.Main.role(~memory, ~limits, Fs.Prog{st, ps}, src, Gc.Lim.none{}, max)), +t: Ro.Talk, +p: Sa.Place, +v: Fl.Val, +y: Fl.Val, +u: Nt.Fn, +vs: Fl.Val, +g1: Nt.Fn, +path: Pa.Path, +pk: Nat, +real: Pa.Offer, +o1: Pa.Offer, +tk: Th.Now, +rs: List<&2, Sa.Row>, +o: Ss.Go, +ws: List<&2, Nt.Wd>, +h: Ss.Here, +main: Sa.Main.cuts(Rf.Main.role(~memory, ~limits, Fs.Prog{st, ps}, src, Gc.Lim.none{}, max), Ro.Run{Fs.Prog{st, ps}, w, i, us}, p, v, y, Fl.Frame{u, vs}, Sa.Held{g1, path, pk, real, Th.Mine{o1, tk}}, rs, t, o, ws, h), mr: Th.Mines.right(Ro.Run{Fs.Prog{st, ps}, w, i, us}, Con{Th.Mine{o1, Th.Now.value{y}}, Sa.Rows.mines(rs)}), +n: Nat) -> Sb.Main.next(names, Rf.Main.role(~memory, ~limits, Fs.Prog{st, ps}, src, Gc.Lim.none{}, max), Ro.Run{Fs.Prog{st, ps}, w, i, us}, t, Sb.Cuts.far(p), Cs.Big(Rf.Main.role(~memory, ~limits, Fs.Prog{st, ps}, src, Gc.Lim.none{}, max)), n, Ss.Go.run(n, o, ws, Ss.Here.state(h), Rf.Src.funs(~memory, src))):
  (s1, more) = s
  (+at, (((+has, _), _), _)) = main
  ((+term, gives), mines) = mr
  +q = {Fs.Prog{st, ps} : Fs.Prog}
  +ks = Sa.Rows.real(rs)
  coded(~memory, ~limits, more, fits, laid, room, src, max, names, st, ps, w, i, us, good, e, fine, built, t, p, v, y, u, vs, g1, path, pk, real, o1, tk, rs, term, gives, mines, o, ws, h, main, n,
    long.cut(Fs.Prog.blocks(q), Fs.Prog.blocks(Rf.Prog.stubbed(Rf.Flow(~limits, Fs.Prog{st, ps}, Cu.End.value{}))), Rf.Src.funs(~memory, src), u, g1, v, vs, ks, Cr.main(~memory, ~limits, fits, src, q, Bt.ok(~limits, q, w, i, us, good), e, u, g1, Fl.Val.length(vs), has), right.at(~limits, s1, q, w, i, us, good, p, Fl.Step.ret(Fs.Prog.blocks(q), v, Con{Fl.Frame{u, vs}, ks}), at)))

def by.frame(~memory: Rt.Layout, ~limits: Cfg.Limits, s: Four(~limits), +fits: V.T(Lm.Layout.fits(Sl.Layout.role(memory))), +laid: Rm.Laid(memory), +room: Slots.room(memory), +src: Rup.Source, +max: Nat, +names: Bo.Names, +st: Bls(), +ps: Pts(), +w: Bytes(), +i: Bytes(), +us: List<&2, Bytes()>, +good: Sb.Run.good(~limits, Ro.Run{Fs.Prog{st, ps}, w, i, us}), +e: {Ma.Prog.main(~memory, ~limits, ~Tu.pays(), Fs.Prog{st, ps}) == Some{src} : Maybe<&2, Rup.Source>}, +fine: Rf.Role.fine(Rf.Main.role(~memory, ~limits, Fs.Prog{st, ps}, src, Gc.Lim.none{}, max)),
  +built: Ms.Main.built(Sb.Main.made(~memory, Fs.Prog{st, ps}), names, Rf.Main.role(~memory, ~limits, Fs.Prog{st, ps}, src, Gc.Lim.none{}, max)), +t: Ro.Talk, +p: Sa.Place, +v: Fl.Val, +y: Fl.Val, f: Fl.Frame, j: Sa.Held, +rs: List<&2, Sa.Row>, +o: Ss.Go, +ws: List<&2, Nt.Wd>, +h: Ss.Here, main: Sa.Main.cuts(Rf.Main.role(~memory, ~limits, Fs.Prog{st, ps}, src, Gc.Lim.none{}, max), Ro.Run{Fs.Prog{st, ps}, w, i, us}, p, v, y, f, j, rs, t, o, ws, h),
  mr: Th.Mines.right(Ro.Run{Fs.Prog{st, ps}, w, i, us}, Sa.Rows.mines(Con{Sa.Row{f, Some{Sa.Held.end(j, y)}}, rs})), +n: Nat) -> Sb.Main.next(names, Rf.Main.role(~memory, ~limits, Fs.Prog{st, ps}, src, Gc.Lim.none{}, max), Ro.Run{Fs.Prog{st, ps}, w, i, us}, t, Sb.Cuts.far(p), Cs.Big(Rf.Main.role(~memory, ~limits, Fs.Prog{st, ps}, src, Gc.Lim.none{}, max)), n, Ss.Go.run(n, o, ws, Ss.Here.state(h), Rf.Src.funs(~memory, src))):
  match f j main mr:
    case Fl.Frame{+u, +vs} Sa.Held{+g1, +path, +pk, +real, Th.Mine{+o1, +tk}} +main mr:
      framed(~memory, ~limits, s, fits, laid, room, src, max, names, st, ps, w, i, us, good, e, fine, built, t, p, v, y, u, vs, g1, path, pk, real, o1, tk, rs, o, ws, h, main, mr, n)

def by.role(~memory: Rt.Layout, ~limits: Cfg.Limits, s: Four(~limits), +fits: V.T(Lm.Layout.fits(Sl.Layout.role(memory))), +laid: Rm.Laid(memory), +room: Slots.room(memory), +src: Rup.Source, +max: Nat, +names: Bo.Names, +r: Sa.Role, +st: Bls(), +ps: Pts(), +w: Bytes(), +i: Bytes(), +us: List<&2, Bytes()>, +good: Sb.Run.good(~limits, Ro.Run{Fs.Prog{st, ps}, w, i, us}), +e: {Ma.Prog.main(~memory, ~limits, ~Tu.pays(), Fs.Prog{st, ps}) == Some{src} : Maybe<&2, Rup.Source>}, +er: {r == Rf.Main.role(~memory, ~limits, Fs.Prog{st, ps}, src, Gc.Lim.none{}, max) : Sa.Role}, fine: Rf.Role.fine(r),
  built: Ms.Main.built(Sb.Main.made(~memory, Fs.Prog{st, ps}), names, r), +t: Ro.Talk, +p: Sa.Place, +v: Fl.Val, +y: Fl.Val, +f: Fl.Frame, +j: Sa.Held, +rs: List<&2, Sa.Row>, +o: Ss.Go, +ws: List<&2, Nt.Wd>, +h: Ss.Here, main: Sa.Main.cuts(r, Ro.Run{Fs.Prog{st, ps}, w, i, us}, p, v, y, f, j, rs, t, o, ws, h),
  mr: Th.Mines.right(Ro.Run{Fs.Prog{st, ps}, w, i, us}, Sa.Rows.mines(Con{Sa.Row{f, Some{Sa.Held.end(j, y)}}, rs})), +n: Nat) -> Sb.Main.next(names, r, Ro.Run{Fs.Prog{st, ps}, w, i, us}, t, Sb.Cuts.far(p), Cs.Big(r), n, Ss.Go.run(n, o, ws, Ss.Here.state(h), Me.Role.funs(r))):
  +R = Rf.Main.role(~memory, ~limits, Fs.Prog{st, ps}, src, Gc.Lim.none{}, max)
  %Equal.sym(Sa.Role, r, R, er) : Sb.Main.next(names, _, Ro.Run{Fs.Prog{st, ps}, w, i, us}, t, Sb.Cuts.far(p), Cs.Big(_), n, Ss.Go.run(n, o, ws, Ss.Here.state(h), Me.Role.funs(_)))
  by.frame(~memory, ~limits, s, fits, laid, room, src, max, names, st, ps, w, i, us, good, e, (%er : Rf.Role.fine(_); fine), (%er : Ms.Main.built(Sb.Main.made(~memory, Fs.Prog{st, ps}), names, _); built), t, p, v, y, f, j, rs, o, ws, h,
    (%er : Sa.Main.cuts(_, Ro.Run{Fs.Prog{st, ps}, w, i, us}, p, v, y, f, j, rs, t, o, ws, h); main), mr, n)

# FACT
def cut(~memory: Rt.Layout, ~limits: Cfg.Limits, s: Four(~limits), +fits: V.T(Lm.Layout.fits(Sl.Layout.role(memory))), +laid: Rm.Laid(memory), +room: Slots.room(memory), +src: Rup.Source, +max: Nat, +names: Bo.Names, +r: Sa.Role, run: Ro.Run, of: Sb.Main.is_of(~memory, ~limits, src, max, names, r, run),
  +t: Ro.Talk, +p: Sa.Place, +v: Fl.Val, +y: Fl.Val, +f: Fl.Frame, +j: Sa.Held, +rs: List<&2, Sa.Row>, +o: Ss.Go, +ws: List<&2, Nt.Wd>, +h: Ss.Here, main: Sa.Main.cuts(r, run, p, v, y, f, j, rs, t, o, ws, h),
  mr: Th.Mines.right(run, Sa.Rows.mines(Con{Sa.Row{f, Some{Sa.Held.end(j, y)}}, rs})), +n: Nat) -> Sb.Main.next(names, r, run, t, Sb.Cuts.far(p), Cs.Big(r), n, Ss.Go.run(n, o, ws, Ss.Here.state(h), Me.Role.funs(r))):
  match run of main mr:
    case Ro.Run{Fs.Prog{+st, +ps}, +w, +i, +us} Tuple{Tuple{+good, +e}, Tuple{+er, Tuple{fine, Tuple{built, _}}}} main mr:
      by.role(~memory, ~limits, s, fits, laid, room, src, max, names, r, st, ps, w, i, us, good, e, er, fine, built, t, p, v, y, f, j, rs, o, ws, h, main, mr, n)

# For the targets
# ---------------

# FACT: Cut.law of steps.bend
def wasm(s: Four(~Tune.limits())) -> Sb.Cut.law(~Tune.layout(), ~Tune.limits(), ~(r => Cs.Big(r))):
  +src => +max => +names => +r => +run => of => +t => +p => +v => +y => +f => +j => +rs => +o => +ws => +h => main => mr => +n =>
    cut(~Tune.layout(), ~Tune.limits(), s, Bg.fits.at(~Tune.layout(), Tune.layout(), {==}, Lf.wasm()), La.wasm(), ({==}, ({==}, {==})), src, max, names, r, run, of, t, p, v, y, f, j, rs, o, ws, h, main, mr, n)

def spirv(s: Four(~Stu.limits())) -> Sb.Cut.law(~Stu.layout(), ~Stu.limits(), ~(r => Cs.Big(r))):
  +src => +max => +names => +r => +run => of => +t => +p => +v => +y => +f => +j => +rs => +o => +ws => +h => main => mr => +n =>
    cut(~Stu.layout(), ~Stu.limits(), s, Bg.fits.at(~Stu.layout(), Stu.layout(), {==}, Lf.spirv()), La.spirv(), ({==}, ({==}, {==})), src, max, names, r, run, of, t, p, v, y, f, j, rs, o, ws, h, main, mr, n)
