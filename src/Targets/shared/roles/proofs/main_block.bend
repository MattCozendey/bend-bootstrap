# Main.block.law: a call of the program in a main
# ===============================================
#
# LAW block.law: the text of steps.bend, from Safe.law, and from Turns.live of never_live.bend, which an offer needs. The main at a call comes to its code (main_comes.bend), and from there to the next call,
# to an offer (main_offers.bend), or to its end (main_round.bend). When Flow made no step, the next call is nearer to a block, so this goes on at most three times.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/impl.bend as Se
import ../../../../Compiler/Select/proofs/layout.bend as Lm
import ../../../../Compiler/Select/proofs/join_spec.bend as Js
import ../../../../Compiler/Select/proofs/sim_round.bend as Rk
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/valid.bend as V
import ../../../Pair/body.bend as Bo
import ../../../Pair/role.bend as Ro
import ../../../Pair/tuning.bend as Tu
import ../../../Wasm/tuning.bend as Tune
import ../../../Spirv/tuning.bend as Stu
import ../../target.bend as Tg
import ../cut.bend as Cu
import ../main.bend as Ma
import ../names.bend as Nm
import ../slots.bend as Sl
import ./built.bend as Bt
import ./collect_laid.bend as La
import ./collect_room.bend as Rm
import ./cut_law.bend as Lw
import ./cut_ok.bend as Ck
import ./cut_step.bend as Cs
import ./main_comes.bend as Cm
import ./main_end_spec.bend as Me
import ./main_next_call.bend as Nc
import ./main_round.bend as Rd
import ./role_blocks.bend as Rb
import ./role_call.bend as Rc
import ./role_fine.bend as Rf
import ./role_has.bend as Rh
import ./state.bend as Sa
import ./steps.bend as Sb
import ./talk_held.bend as Th
import ./valid_hook.bend as H
import ./valid_main.bend as Vm
import ./valid_roles.bend as Vr
import ./value_main.bend as Va
import ./work_block.bend as Wb
import ./names_spec.bend as Ns
import ./call_spec.bend as Cs2
import ./any/site.bend as Kx
import ./kinds_live.bend as Kl
import ./main_offers.bend as Of
import ./main_row_spec.bend as Ms
import ./never_held.bend as Nh
import ./never_live.bend as Nl
import ./site_homes.bend as Hs
import ../../../../Compiler/Select/proofs/lanes_spec.bend as Ln
import ./layout_fits.bend as Lf
import ./valid_big.bend as Bg

def Bls() -> Data:
  List<&2, Fl.Block>

def Pts() -> Data:
  List<&2, Fs.Part>

def Bytes() -> Data:
  Tg.Bytes()

# What the main of the builder has
# --------------------------------

# its blocks without the stubs have those of the program
def own.has(~limits: Cfg.Limits, +st: Bls(), +ps: Pts(), +ok: V.T(Fs.Prog.is_ok(Fs.Prog{st, ps}))) -> Rc.Has(Js.New(~limits, Fs.Prog{st, ps}), Fs.Prog.blocks(Rf.Flow(~limits, Fs.Prog{st, ps}, Cu.End.value{}))):
  +e = {Cu.End.value{} : Cu.End}
  +qs = Ck.Own(Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, e)), [H.Hook.block(e)])
  %K.app.nil(Fl.Block, Se.Home.blocks(~limits, st)) : Rc.Has(Js.New(~limits, Fs.Prog{st, ps}), Fs.Prog.blocks(Fs.Prog{_, List.append(&2, Fs.Part, Js.Parts.join(~limits, ps), qs)}))
  Rh.a_role_has_the_blocks(~limits, st, ps, Nil{}, qs, Unit{}, ok)

def known(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: V.T(Lm.Layout.fits(Sl.Layout.role(memory))), +laid: Rm.Laid(memory), +room: Lw.Slots.room(memory), +src: Rup.Source, +max: Nat, +names: Bo.Names, +st: Bls(), +ps: Pts(), +w: Bytes(), +i: Bytes(), +us: List<&2, Bytes()>, +good: Sb.Run.good(~limits, Ro.Run{Fs.Prog{st, ps}, w, i, us}), +e: {Ma.Prog.main(~memory, ~limits, ~Tu.pays(), Fs.Prog{st, ps}) == Some{src} : Maybe<&2, Rup.Source>}, +fine: Rf.Role.fine(Rf.Main.role(~memory, ~limits, Fs.Prog{st, ps}, src, Gc.Lim.none{}, max))) -> Rd.Known(~limits, Ss.Fix{Sl.Layout.role(memory), Gc.Lim.none{}, max, Lw.First.of(~limits, st), Rf.Homes(~limits, ps, Cu.End.value{})}, Rf.First(~limits, Fs.Prog{st, ps}), Sl.Slots.of(memory), Fs.Prog{st, ps}, Fs.Prog.blocks(Rf.Flow(~limits, Fs.Prog{st, ps}, Cu.End.value{}))):
  (+fx, _) = fine
  +ok = {Bt.ok(~limits, Fs.Prog{st, ps}, w, i, us, good) : V.T(Fs.Prog.is_ok(Fs.Prog{st, ps}))}
  +ap = {Vr.main.apart(~memory, ~limits, Fs.Prog{st, ps}, src, e) : V.T(Ck.Apart(Fs.Prog{st, ps}))}
  (Cs.fits.of(memory, max, Lw.First.of(~limits, st), Rf.Homes(~limits, ps, Cu.End.value{}), fx, room), (ok, (Rb.main.has(~memory, ~limits, Fs.Prog{st, ps}, src, Gc.Lim.none{}, max, ok),
    (Rf.has.join(~limits, Fs.Prog{st, ps}, Cu.End.value{}, Rf.flow(~limits, Fs.Prog{st, ps}, Cu.End.value{}, ok, ap)), (Rd.hook.none(st, ps, ok, ap), own.has(~limits, st, ps, ok))))))

# Safe.law of steps.bend, once for each use of it: a function is used once
def Safes(~limits: Cfg.Limits, k: Nat) -> Type:
  match k:
    case 0n:
      Unit
    case 1n+j:
      Sb.Safe.law(~limits) & Safes(~limits, j)

# the source program is right at the call
def right(~limits: Cfg.Limits, safe: Sb.Safe.law(~limits), +st: Bls(), +ps: Pts(), +w: Bytes(), +i: Bytes(), +us: List<&2, Bytes()>, +good: Sb.Run.good(~limits, Ro.Run{Fs.Prog{st, ps}, w, i, us}), +p: Sa.Place, +z: Fl.Step, +at: Sa.Run.at(Ro.Run{Fs.Prog{st, ps}, w, i, us}, p, z)) -> Va.Right(Fs.Prog.blocks(Fs.Prog{st, ps}), z):
  Lw.right.at(~limits, safe, Fs.Prog{st, ps}, w, i, us, good, p, z, at)

# The chain
# ---------

# enough steps for the calls of ranks below k
def Steps(+max: Nat, +x: Ss.Fix, k: Nat) -> Nat:
  match k:
    case 0n:
      0n
    case 1n+j:
      Nat.add(Rd.One(max, x), Steps(max, x, j))

def rest(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: V.T(Lm.Layout.fits(Sl.Layout.role(memory))), +laid: Rm.Laid(memory), +room: Lw.Slots.room(memory), +src: Rup.Source, +max: Nat, +names: Bo.Names, +st: Bls(), +ps: Pts(), +w: Bytes(), +i: Bytes(), +us: List<&2, Bytes()>, +good: Sb.Run.good(~limits, Ro.Run{Fs.Prog{st, ps}, w, i, us}), +e: {Ma.Prog.main(~memory, ~limits, ~Tu.pays(), Fs.Prog{st, ps}) == Some{src} : Maybe<&2, Rup.Source>}, +fine: Rf.Role.fine(Rf.Main.role(~memory, ~limits, Fs.Prog{st, ps}, src, Gc.Lim.none{}, max)), +t: Ro.Talk, +p: Sa.Place, k: Nat, safe: Safes(~limits, k)) -> Rd.Rest(names, Ss.Fix{Sl.Layout.role(memory), Gc.Lim.none{}, max, Lw.First.of(~limits, st), Rf.Homes(~limits, ps, Cu.End.value{})}, Rf.Src.funs(~memory, src), Rf.First(~limits, Fs.Prog{st, ps}), Sl.Slots.of(memory), Rf.Prog.cuts(Fs.Prog{st, ps}, Cu.End.value{}), Fs.Prog{st, ps}, w, i, us, t, p, Vm.Size(Rf.First(~limits, Fs.Prog{st, ps}), Nm.Prog.names(Fs.Prog{st, ps})), Nm.Prog.names(Fs.Prog{st, ps}), Rf.Prog.cuts(Fs.Prog{st, ps}, Cu.End.value{}), k, Steps(max, Ss.Fix{Sl.Layout.role(memory), Gc.Lim.none{}, max, Lw.First.of(~limits, st), Rf.Homes(~limits, ps, Cu.End.value{})}, k)):
  match k safe:
    case 0n _:
      +n0 => +rs => +ic => +lt => mr => offer => +o => +ws => +h => +main => +n => K.lt.zero(Rd.Out(names, Rf.Main.role(~memory, ~limits, Fs.Prog{st, ps}, src, Gc.Lim.none{}, max), Ro.Run{Fs.Prog{st, ps}, w, i, us}, t, Sb.Runs.far(p, n0, rs), 0n, n, Ss.Go.run(n, o, ws, Ss.Here.state(h), Rf.Src.funs(~memory, src))), Rk.Call.rank(Nc.Base.call(n0, rs)), lt)
    case 1n+(+j) Tuple{s1, more}:
      +n0 => +rs => +ic => +lt => mr => offer => +o => +ws => +h => +main => +n =>
        Rd.one(~limits, names, Ss.Fix{Sl.Layout.role(memory), Gc.Lim.none{}, max, Lw.First.of(~limits, st), Rf.Homes(~limits, ps, Cu.End.value{})}, Rf.Src.funs(~memory, src), Rf.First(~limits, Fs.Prog{st, ps}), Sl.Slots.of(memory), Rf.Prog.cuts(Fs.Prog{st, ps}, Cu.End.value{}), Fs.Prog{st, ps}, w, i, us, t, p, n0, rs, Fs.Prog.blocks(Rf.Flow(~limits, Fs.Prog{st, ps}, Cu.End.value{})), known(~memory, ~limits, fits, laid, room, src, max, names, st, ps, w, i, us, good, e, fine), ic,
          right(~limits, s1, st, ps, w, i, us, good, p, Ss.Call.step(Fs.Prog.blocks(Fs.Prog{st, ps}), Sa.Now.on(n0, Sa.Rows.real(rs))), Nc.runs.at(Ss.Fix{Sl.Layout.role(memory), Gc.Lim.none{}, max, Lw.First.of(~limits, st), Rf.Homes(~limits, ps, Cu.End.value{})}, Rf.Src.funs(~memory, src), Rf.First(~limits, Fs.Prog{st, ps}), Sl.Slots.of(memory), Rf.Prog.cuts(Fs.Prog{st, ps}, Cu.End.value{}), Fs.Prog{st, ps}, Ro.Run{Fs.Prog{st, ps}, w, i, us}, p, n0, rs, t, o, ws, h, main)),
          mr, max, Vm.Size(Rf.First(~limits, Fs.Prog{st, ps}), Nm.Prog.names(Fs.Prog{st, ps})), Nm.Prog.names(Fs.Prog{st, ps}), Rf.Prog.cuts(Fs.Prog{st, ps}, Cu.End.value{}), offer, j, Steps(max, Ss.Fix{Sl.Layout.role(memory), Gc.Lim.none{}, max, Lw.First.of(~limits, st), Rf.Homes(~limits, ps, Cu.End.value{})}, j), lt,
          rest(~memory, ~limits, fits, laid, room, src, max, names, st, ps, w, i, us, good, e, fine, t, p, j, more), n, Ss.Go.run(n, o, ws, Ss.Here.state(h), Rf.Src.funs(~memory, src)),
          Cm.at(~memory, ~limits, fits, laid, src, max, st, ps, Bt.ok(~limits, Fs.Prog{st, ps}, w, i, us, good), e, fine, Ro.Run{Fs.Prog{st, ps}, w, i, us}, t, p, n0, rs, ic, o, ws, h, main, n))

# An offer
# --------

# each place of the program goes on
def places(~limits: Cfg.Limits, live: Nl.Turns.live(~limits, False{}), +st: Bls(), +ps: Pts(), +w: Bytes(), +i: Bytes(), +us: List<&2, Bytes()>, +good: Sb.Run.good(~limits, Ro.Run{Fs.Prog{st, ps}, w, i, us})) -> Nh.All(Fs.Prog.blocks(Fs.Prog{st, ps}), i, us):
  Nl.all(Fs.Prog.blocks(Fs.Prog{st, ps}), Nl.has.app(Fs.Prog{st, ps}), i, us, Kl.turns(~limits, False{}, Fs.Prog{st, ps}, w, i, us, live, good))

def asked(~memory: Rt.Layout, ~limits: Cfg.Limits, +src: Rup.Source, +max: Nat, +names: Bo.Names, +st: Bls(), +ps: Pts(), kn: Rd.Known(~limits, Ss.Fix{Sl.Layout.role(memory), Gc.Lim.none{}, max, Lw.First.of(~limits, st), Rf.Homes(~limits, ps, Cu.End.value{})}, Rf.First(~limits, Fs.Prog{st, ps}), Sl.Slots.of(memory), Fs.Prog{st, ps}, Fs.Prog.blocks(Rf.Flow(~limits, Fs.Prog{st, ps}, Cu.End.value{}))), +fb: List<&2, Bo.Func>, +en: {names == Ns.Names.of(Nm.Prog.names(Fs.Prog{st, ps}), fb) : Bo.Names}, +nd: Cs2.Cuts.named(Rf.Prog.cuts(Fs.Prog{st, ps}, Cu.End.value{}), Nm.Prog.names(Fs.Prog{st, ps}), fb), +cs2: List<&2, Cu.Cut>, +mid: Hs.Mid(cs2, Rf.Prog.cuts(Fs.Prog{st, ps}, Cu.End.value{}))) -> Of.Known(~limits, names, Ss.Fix{Sl.Layout.role(memory), Gc.Lim.none{}, max, Lw.First.of(~limits, st), Rf.Homes(~limits, ps, Cu.End.value{})}, Rf.First(~limits, Fs.Prog{st, ps}), Sl.Slots.of(memory), st, ps, fb, cs2):
  (+ft, (+ok, (+has, _))) = kn
  ((ok, (has, ft)), ((en, nd), mid))

def offered(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: V.T(Lm.Layout.fits(Sl.Layout.role(memory))), +laid: Rm.Laid(memory), +room: Lw.Slots.room(memory), +src: Rup.Source, +max: Nat, +names: Bo.Names, +st: Bls(), +ps: Pts(), +w: Bytes(), +i: Bytes(), +us: List<&2, Bytes()>, +good: Sb.Run.good(~limits, Ro.Run{Fs.Prog{st, ps}, w, i, us}), +e: {Ma.Prog.main(~memory, ~limits, ~Tu.pays(), Fs.Prog{st, ps}) == Some{src} : Maybe<&2, Rup.Source>}, +fine: Rf.Role.fine(Rf.Main.role(~memory, ~limits, Fs.Prog{st, ps}, src, Gc.Lim.none{}, max)), all: Nh.All(Fs.Prog.blocks(Fs.Prog{st, ps}), i, us), built: Ms.Main.built(Sb.Main.made(~memory, Fs.Prog{st, ps}), names, Rf.Main.role(~memory, ~limits, Fs.Prog{st, ps}, src, Gc.Lim.none{}, max)), +t: Ro.Talk, +p: Sa.Place, +n0: Sa.Now, +rs: Nc.Rows(), +ic: Sb.Now.is_call(n0, rs), mr: Th.Mines.right(Ro.Run{Fs.Prog{st, ps}, w, i, us}, Sa.Rows.mines(rs)),
  right0: Va.Right(Fs.Prog.blocks(Fs.Prog{st, ps}), Ss.Call.step(Fs.Prog.blocks(Fs.Prog{st, ps}), Sa.Now.on(n0, Sa.Rows.real(rs)))), +f: Nt.Fn, +w1: Fl.Way, +vs: Fl.Val, +eb: {Nc.Base.call(n0, rs) == Ss.Call.block{f, w1, vs, Nil{}} : Ss.Call}, +h0: Ss.Here, +r0: Nc.Runs(Ss.Fix{Sl.Layout.role(memory), Gc.Lim.none{}, max, Lw.First.of(~limits, st), Rf.Homes(~limits, ps, Cu.End.value{})}, Rf.Src.funs(~memory, src), Rf.First(~limits, Fs.Prog{st, ps}), Sl.Slots.of(memory), Rf.Prog.cuts(Fs.Prog{st, ps}, Cu.End.value{}), Fs.Prog{st, ps}, Ro.Run{Fs.Prog{st, ps}, w, i, us}, p, n0, rs, t, h0),
  +cs2: List<&2, Cu.Cut>, +mid: Hs.Mid(cs2, Rf.Prog.cuts(Fs.Prog{st, ps}, Cu.End.value{})), +k0: Nat, +s0: Fl.State, +d: Ss.Call, +n: Nat, +m: Nat, +e1: Nt.Res, +ph: Ss.Path(k0, Ss.Fix.bs(Ss.Fix{Sl.Layout.role(memory), Gc.Lim.none{}, max, Lw.First.of(~limits, st), Rf.Homes(~limits, ps, Cu.End.value{})}), Ss.Call.step(Ss.Fix.bs(Ss.Fix{Sl.Layout.role(memory), Gc.Lim.none{}, max, Lw.First.of(~limits, st), Rf.Homes(~limits, ps, Cu.End.value{})}), Sa.Now.on(n0, Sa.Rows.role(Rf.First(~limits, Fs.Prog{st, ps}), rs))), s0), +tl: {Ss.Tail.call(s0) == Some{d} : Maybe<&2, Ss.Call>}, +fu: Rk.Fuel(n, 1n, m),
  of: Rd.Offers(Kx.Gs{Rf.Src.funs(~memory, src), Rf.First(~limits, Fs.Prog{st, ps}), Vm.Size(Rf.First(~limits, Fs.Prog{st, ps}), Nm.Prog.names(Fs.Prog{st, ps})), Ma.Cuts.waits(cs2, Nm.Prog.names(Fs.Prog{st, ps})), Nil{}}, h0, Ss.Fix{Sl.Layout.role(memory), Gc.Lim.none{}, max, Lw.First.of(~limits, st), Rf.Homes(~limits, ps, Cu.End.value{})}, d, m, e1)) -> Sb.Main.offers(names, Rf.Main.role(~memory, ~limits, Fs.Prog{st, ps}, src, Gc.Lim.none{}, max), Ro.Run{Fs.Prog{st, ps}, w, i, us}, t, Sb.Runs.far(p, n0, rs), 1n, n, e1):
  match built of:
    case Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{+fb, Tuple{+en, +nd}}}}, _}} Tuple{+xs, Tuple{+h, Tuple{+o, +fa}}}:
      +c0 = {Ss.Call.block{f, w1, vs, Nil{}} : Ss.Call}
      +rs0 = Nc.Base.rows(n0, rs)
      +raw = Fs.Prog.blocks(Fs.Prog{st, ps})
      Of.offers(~limits, names, Ss.Fix{Sl.Layout.role(memory), Gc.Lim.none{}, max, Lw.First.of(~limits, st), Rf.Homes(~limits, ps, Cu.End.value{})}, Rf.Src.funs(~memory, src), Rf.First(~limits, Fs.Prog{st, ps}), Sl.Slots.of(memory), st, ps, fb, cs2, asked(~memory, ~limits, src, max, names, st, ps, known(~memory, ~limits, fits, laid, room, src, max, names, st, ps, w, i, us, good, e, fine), fb, en, nd, cs2, mid), w, i, us, all, p, n0, rs, t, h0, f, w1, vs, rs0,
        ((%eb : {Ss.Call.step(raw, Sa.Now.on(n0, Sa.Rows.real(rs))) == Ss.Call.step(raw, Ln.Call.over(_, Sa.Rows.real(rs0))) : Fl.Step};
          Equal.cong(Ss.Call, Fl.Step, z => Ss.Call.step(raw, z), Sa.Now.on(n0, Sa.Rows.real(rs)), Ln.Call.over(Nc.Base.call(n0, rs), Sa.Rows.real(rs0)), Rd.base.real(Rf.First(~limits, Fs.Prog{st, ps}), n0, rs, ic))), Nc.base.mines(n0, rs)),
        Rd.rows.fine(Ss.Fix{Sl.Layout.role(memory), Gc.Lim.none{}, max, Lw.First.of(~limits, st), Rf.Homes(~limits, ps, Cu.End.value{})}, Rf.Src.funs(~memory, src), Rf.First(~limits, Fs.Prog{st, ps}), Sl.Slots.of(memory), Rf.Prog.cuts(Fs.Prog{st, ps}, Cu.End.value{}), Fs.Prog{st, ps}, Ro.Run{Fs.Prog{st, ps}, w, i, us}, p, n0, rs, t, h0, r0), r0, mr, right0, n, m, e1, fu, d, xs, h, fa, o, k0, s0,
        (%eb : Ss.Path(k0, Ss.Fix.bs(Ss.Fix{Sl.Layout.role(memory), Gc.Lim.none{}, max, Lw.First.of(~limits, st), Rf.Homes(~limits, ps, Cu.End.value{})}), Ss.Call.step(Ss.Fix.bs(Ss.Fix{Sl.Layout.role(memory), Gc.Lim.none{}, max, Lw.First.of(~limits, st), Rf.Homes(~limits, ps, Cu.End.value{})}), Ln.Call.over(_, Sa.Rows.role(Rf.First(~limits, Fs.Prog{st, ps}), rs0))), s0); %Rd.base.role(Rf.First(~limits, Fs.Prog{st, ps}), n0, rs, ic) : Ss.Path(k0, Ss.Fix.bs(Ss.Fix{Sl.Layout.role(memory), Gc.Lim.none{}, max, Lw.First.of(~limits, st), Rf.Homes(~limits, ps, Cu.End.value{})}), Ss.Call.step(Ss.Fix.bs(Ss.Fix{Sl.Layout.role(memory), Gc.Lim.none{}, max, Lw.First.of(~limits, st), Rf.Homes(~limits, ps, Cu.End.value{})}), _), s0); ph), tl)

# FACT: Offer.from of main_round.bend, for the main of a program
def offer(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: V.T(Lm.Layout.fits(Sl.Layout.role(memory))), +laid: Rm.Laid(memory), +room: Lw.Slots.room(memory), live: Nl.Turns.live(~limits, False{}), +src: Rup.Source, +max: Nat, +names: Bo.Names, +st: Bls(), +ps: Pts(), +w: Bytes(), +i: Bytes(), +us: List<&2, Bytes()>, of: Sb.Main.is_of(~memory, ~limits, src, max, names, Rf.Main.role(~memory, ~limits, Fs.Prog{st, ps}, src, Gc.Lim.none{}, max), Ro.Run{Fs.Prog{st, ps}, w, i, us}), +t: Ro.Talk, +p: Sa.Place) -> Rd.Offer.from(names, Ss.Fix{Sl.Layout.role(memory), Gc.Lim.none{}, max, Lw.First.of(~limits, st), Rf.Homes(~limits, ps, Cu.End.value{})}, Rf.Src.funs(~memory, src), Rf.First(~limits, Fs.Prog{st, ps}), Sl.Slots.of(memory), Rf.Prog.cuts(Fs.Prog{st, ps}, Cu.End.value{}), Fs.Prog{st, ps}, w, i, us, t, p, Vm.Size(Rf.First(~limits, Fs.Prog{st, ps}), Nm.Prog.names(Fs.Prog{st, ps})), Nm.Prog.names(Fs.Prog{st, ps}), Rf.Prog.cuts(Fs.Prog{st, ps}, Cu.End.value{})):
  ((+good, +e), (_, (+fine, (+built, _)))) = of
  +n0 => +rs => +ic => mr => rt => +f => +w1 => +vs => +eb => +h0 => +r0 => +cs2 => +mid => +k0 => +s0 => +d => +n => +m => +e1 => +ph => _ => +tl => +fu => +o =>
    offered(~memory, ~limits, fits, laid, room, src, max, names, st, ps, w, i, us, good, e, fine, places(~limits, live, st, ps, w, i, us, good), built, t, p, n0, rs, ic, mr, rt, f, w1, vs, eb, h0, r0, cs2, mid, k0, s0, d, n, m, e1, ph, tl, fu, o)

# The law
# -------

# the steps of a main for one stretch
def Most(r: Sa.Role) -> Nat:
  match r:
    case Sa.Role{+x, _, _, _, _, _}:
      Steps(Ss.Fix.max(x), x, 3n)

def at(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: V.T(Lm.Layout.fits(Sl.Layout.role(memory))), +laid: Rm.Laid(memory), +room: Lw.Slots.room(memory), safe: Safes(~limits, 3n), live: Nl.Turns.live(~limits, False{}), +src: Rup.Source, +max: Nat, +names: Bo.Names, +st: Bls(), +ps: Pts(), +w: Bytes(), +i: Bytes(), +us: List<&2, Bytes()>, +of: Sb.Main.is_of(~memory, ~limits, src, max, names, Rf.Main.role(~memory, ~limits, Fs.Prog{st, ps}, src, Gc.Lim.none{}, max), Ro.Run{Fs.Prog{st, ps}, w, i, us}), +t: Ro.Talk, +p: Sa.Place, +n0: Sa.Now, +rs: Nc.Rows(), +ic: Sb.Now.is_call(n0, rs), +o: Ss.Go, +ws: Nc.Wds(), +h: Ss.Here,
  +main: Sa.Main.runs(Rf.Main.role(~memory, ~limits, Fs.Prog{st, ps}, src, Gc.Lim.none{}, max), Ro.Run{Fs.Prog{st, ps}, w, i, us}, p, n0, rs, t, o, ws, h), mr: Th.Mines.right(Ro.Run{Fs.Prog{st, ps}, w, i, us}, Sa.Rows.mines(rs)), +n: Nat) -> Rd.Out(names, Rf.Main.role(~memory, ~limits, Fs.Prog{st, ps}, src, Gc.Lim.none{}, max), Ro.Run{Fs.Prog{st, ps}, w, i, us}, t, Sb.Runs.far(p, n0, rs), Steps(max, Ss.Fix{Sl.Layout.role(memory), Gc.Lim.none{}, max, Lw.First.of(~limits, st), Rf.Homes(~limits, ps, Cu.End.value{})}, 3n), n, Ss.Go.run(n, o, ws, Ss.Here.state(h), Rf.Src.funs(~memory, src))):
  ((+good, +e), (_, (+fine, _))) = of
  rest(~memory, ~limits, fits, laid, room, src, max, names, st, ps, w, i, us, good, e, fine, t, p, 3n, safe)(n0)(rs)(ic)(Wb.rank(Nc.Base.call(n0, rs)))(mr)(offer(~memory, ~limits, fits, laid, room, live, src, max, names, st, ps, w, i, us, of, t, p))(o)(ws)(h)(main)(n)

def of.role(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: V.T(Lm.Layout.fits(Sl.Layout.role(memory))), +laid: Rm.Laid(memory), +room: Lw.Slots.room(memory), safe: Safes(~limits, 3n), live: Nl.Turns.live(~limits, False{}), +src: Rup.Source, +max: Nat, +names: Bo.Names, +r: Sa.Role, run: Ro.Run, of: Sb.Main.is_of(~memory, ~limits, src, max, names, r, run), +t: Ro.Talk, +p: Sa.Place, +n0: Sa.Now, +rs: Nc.Rows(), +ic: Sb.Now.is_call(n0, rs), +o: Ss.Go, +ws: Nc.Wds(), +h: Ss.Here,
  main: Sa.Main.runs(r, run, p, n0, rs, t, o, ws, h), mr: Th.Mines.right(run, Sa.Rows.mines(rs)), +n: Nat) -> Rd.Out(names, r, run, t, Sb.Runs.far(p, n0, rs), Most(r), n, Ss.Go.run(n, o, ws, Ss.Here.state(h), Me.Role.funs(r))):
  match run of main mr:
    case Ro.Run{Fs.Prog{+st, +ps}, +w, +i, +us} Tuple{+g1, Tuple{+er, +more}} main mr:
      %Equal.sym(Sa.Role, r, Rf.Main.role(~memory, ~limits, Fs.Prog{st, ps}, src, Gc.Lim.none{}, max), er) : Rd.Out(names, _, Ro.Run{Fs.Prog{st, ps}, w, i, us}, t, Sb.Runs.far(p, n0, rs), Most(_), n, Ss.Go.run(n, o, ws, Ss.Here.state(h), Me.Role.funs(_)))
      at(~memory, ~limits, fits, laid, room, safe, live, src, max, names, st, ps, w, i, us, (%er : Sb.Main.is_of(~memory, ~limits, src, max, names, _, Ro.Run{Fs.Prog{st, ps}, w, i, us}); (g1, (er, more))), t, p, n0, rs, ic, o, ws, h, (%er : Sa.Main.runs(_, Ro.Run{Fs.Prog{st, ps}, w, i, us}, p, n0, rs, t, o, ws, h); main), mr, n)

# LAW: Main.block.law of steps.bend, from Safe.law and Turns.live of never_live.bend
def wasm(safe: Safes(~Tune.limits(), 3n), live: Nl.Turns.live(~Tune.limits(), False{})) -> Sb.Main.block.law(~Tune.layout(), ~Tune.limits(), ~(r => Most(r))):
  +src => +max => +names => +r => +run => of => +t => +p => +c => +rs => +ic => +o => +ws => +h => main => mr => +n =>
    of.role(~Tune.layout(), ~Tune.limits(), Bg.fits.at(~Tune.layout(), Tune.layout(), {==}, Lf.wasm()), La.wasm(), ({==}, ({==}, {==})), safe, live, src, max, names, r, run, of, t, p, c, rs, ic, o, ws, h, main, mr, n)

def spirv(safe: Safes(~Stu.limits(), 3n), live: Nl.Turns.live(~Stu.limits(), False{})) -> Sb.Main.block.law(~Stu.layout(), ~Stu.limits(), ~(r => Most(r))):
  +src => +max => +names => +r => +run => of => +t => +p => +c => +rs => +ic => +o => +ws => +h => main => mr => +n =>
    of.role(~Stu.layout(), ~Stu.limits(), Bg.fits.at(~Stu.layout(), Stu.layout(), {==}, Lf.spirv()), La.spirv(), ({==}, ({==}, {==})), safe, live, src, max, names, r, run, of, t, p, c, rs, ic, o, ws, h, main, mr, n)
