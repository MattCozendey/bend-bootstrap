# Main.block.law: a call of the program in a main
# ===============================================
#
# LAW block.law: the text of steps.bend, from the fact of an offer (Offer.law) and Safe.law. The main at a call comes to its code (main_comes.bend), and from there to the next call,
# to an offer, or to its end (main_round.bend). When Flow made no step, the next call is nearer to a block, so this goes on at most three times.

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

# The law
# -------

# what is said of an offer of the main of a program
def Offer.law(~memory: Rt.Layout, ~limits: Cfg.Limits) -> Type:
  @+src: Rup.Source -> @+max: Nat -> @+names: Bo.Names -> @+st: Bls() -> @+ps: Pts() -> @+w: Bytes() -> @+i: Bytes() -> @+us: List<&2, Bytes()> -> Sb.Main.is_of(~memory, ~limits, src, max, names, Rf.Main.role(~memory, ~limits, Fs.Prog{st, ps}, src, Gc.Lim.none{}, max), Ro.Run{Fs.Prog{st, ps}, w, i, us}) ->
  @+t: Ro.Talk -> @+p: Sa.Place -> Rd.Offer.from(names, Ss.Fix{Sl.Layout.role(memory), Gc.Lim.none{}, max, Lw.First.of(~limits, st), Rf.Homes(~limits, ps, Cu.End.value{})}, Rf.Src.funs(~memory, src), Rf.First(~limits, Fs.Prog{st, ps}), Sl.Slots.of(memory), Rf.Prog.cuts(Fs.Prog{st, ps}, Cu.End.value{}), Fs.Prog{st, ps}, w, i, us, t, p, Vm.Size(Rf.First(~limits, Fs.Prog{st, ps}), Nm.Prog.names(Fs.Prog{st, ps})), Nm.Prog.names(Fs.Prog{st, ps}), Rf.Prog.cuts(Fs.Prog{st, ps}, Cu.End.value{}))

# the steps of a main for one stretch
def Most(r: Sa.Role) -> Nat:
  match r:
    case Sa.Role{+x, _, _, _, _, _}:
      Steps(Ss.Fix.max(x), x, 3n)

def at(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: V.T(Lm.Layout.fits(Sl.Layout.role(memory))), +laid: Rm.Laid(memory), +room: Lw.Slots.room(memory), safe: Safes(~limits, 3n), offer: Offer.law(~memory, ~limits), +src: Rup.Source, +max: Nat, +names: Bo.Names, +st: Bls(), +ps: Pts(), +w: Bytes(), +i: Bytes(), +us: List<&2, Bytes()>, +of: Sb.Main.is_of(~memory, ~limits, src, max, names, Rf.Main.role(~memory, ~limits, Fs.Prog{st, ps}, src, Gc.Lim.none{}, max), Ro.Run{Fs.Prog{st, ps}, w, i, us}), +t: Ro.Talk, +p: Sa.Place, +n0: Sa.Now, +rs: Nc.Rows(), +ic: Sb.Now.is_call(n0, rs), +o: Ss.Go, +ws: Nc.Wds(), +h: Ss.Here,
  +main: Sa.Main.runs(Rf.Main.role(~memory, ~limits, Fs.Prog{st, ps}, src, Gc.Lim.none{}, max), Ro.Run{Fs.Prog{st, ps}, w, i, us}, p, n0, rs, t, o, ws, h), mr: Th.Mines.right(Ro.Run{Fs.Prog{st, ps}, w, i, us}, Sa.Rows.mines(rs)), +n: Nat) -> Rd.Out(names, Rf.Main.role(~memory, ~limits, Fs.Prog{st, ps}, src, Gc.Lim.none{}, max), Ro.Run{Fs.Prog{st, ps}, w, i, us}, t, Sb.Runs.far(p, n0, rs), Steps(max, Ss.Fix{Sl.Layout.role(memory), Gc.Lim.none{}, max, Lw.First.of(~limits, st), Rf.Homes(~limits, ps, Cu.End.value{})}, 3n), n, Ss.Go.run(n, o, ws, Ss.Here.state(h), Rf.Src.funs(~memory, src))):
  ((+good, +e), (_, (+fine, _))) = of
  rest(~memory, ~limits, fits, laid, room, src, max, names, st, ps, w, i, us, good, e, fine, t, p, 3n, safe)(n0)(rs)(ic)(Wb.rank(Nc.Base.call(n0, rs)))(mr)(offer(src)(max)(names)(st)(ps)(w)(i)(us)(of)(t)(p))(o)(ws)(h)(main)(n)

def of.role(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: V.T(Lm.Layout.fits(Sl.Layout.role(memory))), +laid: Rm.Laid(memory), +room: Lw.Slots.room(memory), safe: Safes(~limits, 3n), offer: Offer.law(~memory, ~limits), +src: Rup.Source, +max: Nat, +names: Bo.Names, +r: Sa.Role, run: Ro.Run, of: Sb.Main.is_of(~memory, ~limits, src, max, names, r, run), +t: Ro.Talk, +p: Sa.Place, +n0: Sa.Now, +rs: Nc.Rows(), +ic: Sb.Now.is_call(n0, rs), +o: Ss.Go, +ws: Nc.Wds(), +h: Ss.Here,
  main: Sa.Main.runs(r, run, p, n0, rs, t, o, ws, h), mr: Th.Mines.right(run, Sa.Rows.mines(rs)), +n: Nat) -> Rd.Out(names, r, run, t, Sb.Runs.far(p, n0, rs), Most(r), n, Ss.Go.run(n, o, ws, Ss.Here.state(h), Me.Role.funs(r))):
  match run of main mr:
    case Ro.Run{Fs.Prog{+st, +ps}, +w, +i, +us} Tuple{+g1, Tuple{+er, +more}} main mr:
      %Equal.sym(Sa.Role, r, Rf.Main.role(~memory, ~limits, Fs.Prog{st, ps}, src, Gc.Lim.none{}, max), er) : Rd.Out(names, _, Ro.Run{Fs.Prog{st, ps}, w, i, us}, t, Sb.Runs.far(p, n0, rs), Most(_), n, Ss.Go.run(n, o, ws, Ss.Here.state(h), Me.Role.funs(_)))
      at(~memory, ~limits, fits, laid, room, safe, offer, src, max, names, st, ps, w, i, us, (%er : Sb.Main.is_of(~memory, ~limits, src, max, names, _, Ro.Run{Fs.Prog{st, ps}, w, i, us}); (g1, (er, more))), t, p, n0, rs, ic, o, ws, h, (%er : Sa.Main.runs(_, Ro.Run{Fs.Prog{st, ps}, w, i, us}, p, n0, rs, t, o, ws, h); main), mr, n)

# LAW: Main.block.law of steps.bend, from Safe.law and what is said of an offer
def wasm(safe: Safes(~Tune.limits(), 3n), offer: Offer.law(~Tune.layout(), ~Tune.limits())) -> Sb.Main.block.law(~Tune.layout(), ~Tune.limits(), ~(r => Most(r))):
  +src => +max => +names => +r => +run => of => +t => +p => +c => +rs => +ic => +o => +ws => +h => main => mr => +n =>
    of.role(~Tune.layout(), ~Tune.limits(), {==}, La.wasm(), ({==}, ({==}, {==})), safe, offer, src, max, names, r, run, of, t, p, c, rs, ic, o, ws, h, main, mr, n)

def spirv(safe: Safes(~Stu.limits(), 3n), offer: Offer.law(~Stu.layout(), ~Stu.limits())) -> Sb.Main.block.law(~Stu.layout(), ~Stu.limits(), ~(r => Most(r))):
  +src => +max => +names => +r => +run => of => +t => +p => +c => +rs => +ic => +o => +ws => +h => main => mr => +n =>
    of.role(~Stu.layout(), ~Stu.limits(), {==}, La.spirv(), ({==}, ({==}, {==})), safe, offer, src, max, names, r, run, of, t, p, c, rs, ic, o, ws, h, main, mr, n)
