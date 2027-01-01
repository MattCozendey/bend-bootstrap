# A main of the builder at a call
# ===============================
#
# FACT comes: main_calls.bend for the main that the builder gives (Main.is_of of steps.bend): at each call of the program (Now.is_call), for each number of steps.
# This is Main.block.law up to the ends of the code; what follows a call or an offer is not here.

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
import ../../../../Compiler/Select/proofs/sim_block.bend as Bk
import ../../../../Compiler/Select/proofs/sim_found.bend as Fd
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/valid.bend as V
import ../../../Pair/body.bend as Bo
import ../../../Pair/role.bend as Ro
import ../../../Pair/tuning.bend as Tu
import ../../../Wasm/tuning.bend as Tune
import ../../../Spirv/tuning.bend as Stu
import ../cut.bend as Cu
import ../main.bend as Ma
import ../names.bend as Nm
import ../pays.bend as Py
import ../slots.bend as Sl
import ./any/fine.bend as Hv
import ./asks_role.bend as As
import ./built.bend as Bt
import ./collect_laid.bend as La
import ./collect_room.bend as Rm
import ./main_end_spec.bend as Me
import ./role_fine.bend as Rf
import ./state.bend as Sa
import ./steps.bend as Sb
import ./stubs.bend as St
import ./valid_roles.bend as Vr
import ../../../shared/target.bend as Tg
import ./main_calls.bend as Mc
import ./main_there.bend as Mt
import ./more_run.bend as M
import ../../../../Compiler/Select/proofs/found.bend as Fo
import ../../../../Compiler/Select/proofs/find.bend as F
import ../../../../Compiler/Select/proofs/join_blocks.bend as Jb
import ../../../../Compiler/Select/proofs/join_spec.bend as J
import ./valid_main.bend as Vm
import ./layout_fits.bend as Lf
import ./valid_big.bend as Bg

def Bls() -> Data:
  List<&2, Fl.Block>

def Bytes() -> Data:
  Tg.Bytes()

def Pts() -> Data:
  List<&2, Fs.Part>

# The blocks with the stubs
# -------------------------

def same.some(a: Maybe<&2, Fl.Block>, +c: Maybe<&2, Fl.Block>, +x: Fl.Block, s: M.Same(a, c), e: {a == Some{x} : Maybe<&2, Fl.Block>}) -> {c == Some{x} : Maybe<&2, Fl.Block>}:
  match a:
    case Some{+z}:
      %s : {_ == Some{x} : Maybe<&2, Fl.Block>}
      e
    case None{}:
      K.none.some(Fl.Block, {c == Some{x} : Maybe<&2, Fl.Block>}, x, e)

def lifts(+s2: Bls(), +p2: Pts(), +nm: V.T(Fs.Parts.are_named(p2))) -> Mc.Lifts(Fs.Prog.blocks(Fs.Prog{s2, p2}), Fs.Prog.blocks(St.Stubbed(s2, p2))):
  +y => e =>
    (+f = F.Name.of(y);
      %Equal.sym(Bls(), J.Raw(St.Stubbed(s2, p2)), St.Now(St.Front(s2), St.Next(s2), p2), St.raw.now(s2, St.Next(s2), p2)) : {Fl.Block.find(_, f) == Some{y} : Maybe<&2, Fl.Block>};
      same.some(Fl.Block.find(St.Was(St.Front(s2), p2), f), Fl.Block.find(St.Now(St.Front(s2), St.Next(s2), p2), f), y, St.grows(St.Front(s2), St.Next(s2), p2, nm, f), (%St.raw.was(s2, p2) : {Fl.Block.find(_, f) == Some{y} : Maybe<&2, Fl.Block>}; e)))

# The call
# --------

def call.done(d: Ss.Call, +fs: List<&2, Fl.Frame>, +rs: List<&2, Sa.Row>, h: Sb.Now.is_call(Sa.Now.call{d}, rs)) -> Mc.Not.done(Sa.Call.on(d, fs)):
  match d:
    case Ss.Call.done{_}:
      h
    case Ss.Call.block{_, _, _, _}:
      Unit{}
    case Ss.Call.eval{_, _}:
      Unit{}
    case Ss.Call.apply{_, _, _, _}:
      Unit{}
    case Ss.Call.call{_, _, _, _, _}:
      Unit{}

def not.done(+b: Nat, c: Sa.Now, rs: List<&2, Sa.Row>, h: Sb.Now.is_call(c, rs)) -> Mc.Not.done(Sa.Now.on(c, Sa.Rows.role(b, rs))):
  match c rs h:
    case Sa.Now.call{+d} +rs h:
      call.done(d, Sa.Rows.role(b, rs), rs, h)
    case Sa.Now.give{+v} Nil{} h:
      Empty.absurd(Mc.Not.done(Sa.Now.on(Sa.Now.give{v}, Sa.Rows.role(b, Nil{}))), h)
    case Sa.Now.give{+v} Con{Sa.Row{+f, Some{+j}}, +rest} h:
      Empty.absurd(Mc.Not.done(Sa.Now.on(Sa.Now.give{v}, Sa.Rows.role(b, Con{Sa.Row{f, Some{j}}, rest}))), h)
    case Sa.Now.give{_} Con{Sa.Row{Fl.Frame{_, _}, None{}}, _} _:
      Unit{}

# The main
# --------

# e is the main at c with n steps
def Comes(~memory: Rt.Layout, ~limits: Cfg.Limits, +q: Fs.Prog, +src: Rup.Source, +max: Nat, +run: Ro.Run, +t: Ro.Talk, +p: Sa.Place, +c: Sa.Now, +rs: List<&2, Sa.Row>, +n: Nat, +e: Nt.Res) -> Data:
  match q:
    case Fs.Prog{+st, +ps}:
      +b = Rf.First(~limits, Fs.Prog{st, ps})
      +ns = Nm.Prog.names(Fs.Prog{st, ps})
      Mc.Comes(o2 => ws2 => h2 => Sa.Main.runs(Rf.Main.role(~memory, ~limits, Fs.Prog{st, ps}, src, Gc.Lim.none{}, max), run, p, c, rs, t, o2, ws2, h2), Rf.Fix.of(Sl.Layout.role(memory), Gc.Lim.none{}, max, Rf.Prog.stubbed(Rf.Flow(~limits, Fs.Prog{st, ps}, Cu.End.value{}))), max, Rf.Src.funs(~memory, src), b, ns, Vm.Size(b, ns), Rf.Prog.cuts(Fs.Prog{st, ps}, Cu.End.value{}), Fs.Prog.blocks(Rf.Flow(~limits, Fs.Prog{st, ps}, Cu.End.value{})), Sa.Now.on(c, Sa.Rows.role(b, rs)), n, e)

def of.fix(+y: Rt.Layout, +max: Nat, +st: Bls(), +ps: Pts(), fx: Ss.Fix.fine(Ss.Fix{y, Gc.Lim.none{}, max, st, ps})) -> Ss.T(Fd.Fit(Fs.Prog.blocks(Fs.Prog{st, ps}), Fs.Room.most())):
  Bk.fine.fit(y, Gc.Lim.none{}, max, st, ps, fx)

def at(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: V.T(Lm.Layout.fits(Sl.Layout.role(memory))), +laid: Rm.Laid(memory), +src: Rup.Source, +max: Nat, +st: Bls(), +ps: Pts(), +ok: V.T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +e: {Ma.Prog.main(~memory, ~limits, ~Tu.pays(), Fs.Prog{st, ps}) == Some{src} : Maybe<&2, Rup.Source>}, +fine: Rf.Role.fine(Rf.Main.role(~memory, ~limits, Fs.Prog{st, ps}, src, Gc.Lim.none{}, max)),
  +run: Ro.Run, +t: Ro.Talk, +p: Sa.Place, +c: Sa.Now, +rs: List<&2, Sa.Row>, +ic: Sb.Now.is_call(c, rs), +o: Ss.Go, +ws: List<&2, Nt.Wd>, +h: Ss.Here, +main: Sa.Main.runs(Rf.Main.role(~memory, ~limits, Fs.Prog{st, ps}, src, Gc.Lim.none{}, max), run, p, c, rs, t, o, ws, h), +n: Nat) -> Comes(~memory, ~limits, Fs.Prog{st, ps}, src, max, run, t, p, c, rs, n, Ss.Go.run(n, o, ws, Ss.Here.state(h), Rf.Src.funs(~memory, src))):
  (+fx, +ag) = fine
  +s2 = Se.Home.blocks(~limits, st)
  +p2 = Rf.Homes(~limits, ps, Cu.End.value{})
  +s3 = St.Cat(s2, Sa.Stubs(St.Next(s2)))
  +b = Rf.First(~limits, Fs.Prog{st, ps})
  +ns = Nm.Prog.names(Fs.Prog{st, ps})
  +fl = {Rf.flow(~limits, Fs.Prog{st, ps}, Cu.End.value{}, ok, Vr.main.apart(~memory, ~limits, Fs.Prog{st, ps}, src, e)) : V.T(Fs.Prog.is_ok(Rf.Flow(~limits, Fs.Prog{st, ps}, Cu.End.value{})))}
  +nm = Jb.ok.parts(s2, p2, J.Raw(Fs.Prog{s2, p2}), fl)
  +gs = Rf.Src.funs(~memory, src)
  Mc.comes(memory, max, s3, p2, gs, b, Rf.Prog.cuts(Fs.Prog{st, ps}, Cu.End.value{}), Fs.Prog{st, ps}, run, p, c, rs, t, ns, Vm.Size(b, ns), Rf.Prog.cuts(Fs.Prog{st, ps}, Cu.End.value{}), Fs.Prog.blocks(Rf.Flow(~limits, Fs.Prog{st, ps}, Cu.End.value{})), fx, ag, Tu.pays(), As.main(~memory, ~limits, laid, Fs.Prog{st, ps}, src, e, Gc.Lim.none{}, max, fine),
    of.fix(Sl.Layout.role(memory), max, s3, p2, fx), lifts(s2, p2, nm), lifts(s2, p2, nm), lifts(s2, p2, nm), +f => +no => +x => +g => Mt.there(~memory, ~limits, fits, src, Fs.Prog{st, ps}, ok, e, f, no, x, g), o, ws, h, main, not.done(b, c, rs, ic), n)

# FACT
def comes(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: V.T(Lm.Layout.fits(Sl.Layout.role(memory))), +laid: Rm.Laid(memory), +src: Rup.Source, +max: Nat, +names: Bo.Names, +r: Sa.Role, +q: Fs.Prog, +w: Bytes(), +i: Bytes(), +us: List<&2, Bytes()>, of: Sb.Main.is_of(~memory, ~limits, src, max, names, r, Ro.Run{q, w, i, us}),
  +t: Ro.Talk, +p: Sa.Place, +c: Sa.Now, +rs: List<&2, Sa.Row>, +ic: Sb.Now.is_call(c, rs), +o: Ss.Go, +ws: List<&2, Nt.Wd>, +h: Ss.Here, main: Sa.Main.runs(r, Ro.Run{q, w, i, us}, p, c, rs, t, o, ws, h), +n: Nat) -> Comes(~memory, ~limits, q, src, max, Ro.Run{q, w, i, us}, t, p, c, rs, n, Ss.Go.run(n, o, ws, Ss.Here.state(h), Me.Role.funs(r))):
  match q of main:
    case Fs.Prog{+st, +ps} Tuple{Tuple{+good, +e}, Tuple{+er, Tuple{+fine, _}}} main:
      %Equal.sym(Sa.Role, r, Rf.Main.role(~memory, ~limits, Fs.Prog{st, ps}, src, Gc.Lim.none{}, max), er) : Comes(~memory, ~limits, Fs.Prog{st, ps}, src, max, Ro.Run{Fs.Prog{st, ps}, w, i, us}, t, p, c, rs, n, Ss.Go.run(n, o, ws, Ss.Here.state(h), Me.Role.funs(_)))
      at(~memory, ~limits, fits, laid, src, max, st, ps, Bt.ok(~limits, Fs.Prog{st, ps}, w, i, us, good), e, (%er : Rf.Role.fine(_); fine), Ro.Run{Fs.Prog{st, ps}, w, i, us}, t, p, c, rs, ic, o, ws, h, (%er : Sa.Main.runs(_, Ro.Run{Fs.Prog{st, ps}, w, i, us}, p, c, rs, t, o, ws, h); main), n)

# with the numbers of the targets, so that the solver sees them
def wasm(+src: Rup.Source, +max: Nat, +names: Bo.Names, +r: Sa.Role, +q: Fs.Prog, +w: Bytes(), +i: Bytes(), +us: List<&2, Bytes()>, of: Sb.Main.is_of(~Tune.layout(), ~Tune.limits(), src, max, names, r, Ro.Run{q, w, i, us}), +t: Ro.Talk, +p: Sa.Place, +c: Sa.Now, +rs: List<&2, Sa.Row>, +ic: Sb.Now.is_call(c, rs), +o: Ss.Go, +ws: List<&2, Nt.Wd>, +h: Ss.Here,
  main: Sa.Main.runs(r, Ro.Run{q, w, i, us}, p, c, rs, t, o, ws, h), +n: Nat) -> Comes(~Tune.layout(), ~Tune.limits(), q, src, max, Ro.Run{q, w, i, us}, t, p, c, rs, n, Ss.Go.run(n, o, ws, Ss.Here.state(h), Me.Role.funs(r))):
  comes(~Tune.layout(), ~Tune.limits(), Bg.fits.at(~Tune.layout(), Tune.layout(), {==}, Lf.wasm()), La.wasm(), src, max, names, r, q, w, i, us, of, t, p, c, rs, ic, o, ws, h, main, n)

def spirv(+src: Rup.Source, +max: Nat, +names: Bo.Names, +r: Sa.Role, +q: Fs.Prog, +w: Bytes(), +i: Bytes(), +us: List<&2, Bytes()>, of: Sb.Main.is_of(~Stu.layout(), ~Stu.limits(), src, max, names, r, Ro.Run{q, w, i, us}), +t: Ro.Talk, +p: Sa.Place, +c: Sa.Now, +rs: List<&2, Sa.Row>, +ic: Sb.Now.is_call(c, rs), +o: Ss.Go, +ws: List<&2, Nt.Wd>, +h: Ss.Here,
  main: Sa.Main.runs(r, Ro.Run{q, w, i, us}, p, c, rs, t, o, ws, h), +n: Nat) -> Comes(~Stu.layout(), ~Stu.limits(), q, src, max, Ro.Run{q, w, i, us}, t, p, c, rs, n, Ss.Go.run(n, o, ws, Ss.Here.state(h), Me.Role.funs(r))):
  comes(~Stu.layout(), ~Stu.limits(), Bg.fits.at(~Stu.layout(), Stu.layout(), {==}, Lf.spirv()), La.spirv(), src, max, names, r, q, w, i, us, of, t, p, c, rs, ic, o, ws, h, main, n)
