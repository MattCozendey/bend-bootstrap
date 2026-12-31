# The builder of the roles gives what the steps ask for
# =====================================================
#
# FACT main, worker: what Prog.main and Prog.worker give for the program of a book is what the laws of the stretches take (Main.is_of and
# Work.is_of of steps.bend): Main.built.law and Work.built.law. fits: what the memory of the target gives.
# The builder looks at all numbers of names itself (Names.are_few): the labels, the frames, and that the number of a frame has 32 bits.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/impl.bend as Se
import ../../../../Compiler/Select/proofs/layout.bend as Lm
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/valid.bend as V
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_layout.bend as Gl
import ../../../Pair/role.bend as Ro
import ../../../Pair/tuning.bend as Tu
import ../../../Wasm/tuning.bend as Tune
import ../../../Spirv/tuning.bend as Stu
import ../../label.bend as Lb
import ../../target.bend as T
import ../codec.bend as Cd
import ../cut.bend as Cu
import ../main.bend as Ma
import ../names.bend as Nm
import ../slots.bend as Sl
import ../worker.bend as Wo
import ./call_names.bend as Cn
import ./call_spec.bend as C
import ./closed.bend as Cl
import ./cut_ok.bend as Ck
import ./main_end_spec.bend as Me
import ./main_row_spec.bend as Ms
import ./names_fine.bend as Nf
import ./names_spec.bend as Ns
import ./role_fine.bend as Rf
import ./state.bend as Sa
import ./steps.bend as Sp
import ./stubs.bend as Sb
import ./valid_base.bend as Ba
import ./valid_grow.bend as G
import ./valid_hook.bend as H
import ./valid_main.bend as Vm
import ./valid_main_homes.bend as Mh
import ./valid_main_rt.bend as Tm
import ./valid_role.bend as R
import ./valid_roles.bend as Vr
import ./layout_fits.bend as Lf
import ./valid_work.bend as Vw
import ./valid_work_rt.bend as Tw
import ./work_row_spec.bend as Ws

def Funs() -> Data:
  List<&2, Nt.Fun>

def Pts() -> Data:
  List<&2, Fs.Part>

# The program of a book
# ---------------------

def ok(~limits: Cfg.Limits, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, good: Sp.Run.good(~limits, Ro.Run{q, p, i, rs})) -> V.T(Fs.Prog.is_ok(q)):
  match good:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{x, _}}}}}}}:
      x

# What the builder looks at
# -------------------------

def labels.few(ns: Nm.Names, h: {Nm.Names.are_few(ns) == True{} : Bool}) -> Ns.Names.few(ns):
  match ns h:
    case Nm.Names{+ls, +gs, _, +fs} e:
      Cn.lt.fits(List.length(&2, Nm.Name(), Lb.Labels.others(ls)), K.and.l(Nm.Labels.are_few(ls), Nm.Labels.are_few(gs) && Nm.Fns.are_small(fs), e))

# FACT: the names of a role that is built
def names.fine(+p: Fs.Prog, +h: {Nm.Names.are_few(Nm.Prog.names(p)) == True{} : Bool}) -> Ns.Names.fine(Nm.Prog.names(p)):
  Ns.names.fine(p, labels.few(Nm.Prog.names(p), h))

# what the memory y of a target gives. y is erased, so the kernel does not write out its numbers in this type
def Fits(-y: Rt.Layout) -> Data:
  Gc.And(V.T(Lm.Layout.fits(Sl.Layout.role(y))), Gc.And(Gc.Layout.fine(Sl.Layout.role(y)), Gc.And(Ws.Slots.fit(y), Me.Slots.below(Sl.Slots.of(y), Sl.Layout.role(y)))))

# The functions of a role
# -----------------------

def own.of(+r: Funs(), +rs: Funs(), +ss: Funs(), +gl: Funs(), +ps: List<&2, Nt.Part>, +hs: List<&2, Nt.Part>, +m: {R.Len(rs) == 127n : Nat}, +num: R.Numbers(gl, Ba.At(ss)), h: Ba.Has(r, rs, ss, gl, ps, hs)) -> Gc.Funs.in(gl, Ba.All(rs, ss, gl, hs)):
  match h:
    case Tuple{+a, _}:
      Ba.seg(rs, ss, gl, hs, m, G.part.named(Nt.Home.rt{}, R.New(rs, ss, gl), hs, a), 0n, gl, Nil{}, Equal.sym(Funs(), R.Cat(gl, Nil{}), gl, K.app.nil(Nt.Fun, gl)), num)

# rs: its runtime, r: the one before, ss: the functions that start it, gl: its own ones. ps: the homes of the ordinary program, hs: its homes
def own.in(+r: Funs(), +rs: Funs(), +ss: Funs(), +gl: Funs(), +ps: List<&2, Nt.Part>, +hs: List<&2, Nt.Part>, +l: {R.Len(r) == 127n : Nat}, +m: {R.Len(rs) == 127n : Nat}, +same: V.T(R.are.same(r, rs)), +num: R.Numbers(gl, Ba.At(ss)),
  g: R.Good(R.Cat(r, ss), ps), gh: G.Grown(ps, hs)) -> Gc.Funs.in(gl, Ba.All(rs, ss, gl, hs)):
  match g:
    case Tuple{+n, _}:
      own.of(r, rs, ss, gl, ps, hs, m, num, Ba.names(r, rs, ss, gl, ps, hs, l, same, num, n, gh))

# the functions of a source are one list, for the kernel: in Funs.in it would write out the list again for each function
def main.list(~memory: Rt.Layout, ~limits: Cfg.Limits, +ss: Funs(), +ps: Pts(), +b: Nat, +ns: Nm.Names) -> {Ba.All(Tm.Funs(b, memory), ss, Vm.Gl(b, memory, ns), Vm.Hs(~limits, ps, b, memory, ns)) == Rf.Src.funs(~memory, Vm.Source(~memory, ~limits, ss, ps, b, ns)) : Funs()}:
  {==}

def main.cats(~memory: Rt.Layout, ~limits: Cfg.Limits, +ss: Funs(), +ps: Pts(), +b: Nat, +ns: Nm.Names) -> {Rf.Fcat(Rf.Fcat(Tm.Funs(b, memory), Rf.Fcat(ss, Vm.Gl(b, memory, ns))), Nt.Parts.funs(Vm.Hs(~limits, ps, b, memory, ns))) == Rf.Src.funs(~memory, Vm.Source(~memory, ~limits, ss, ps, b, ns)) : Funs()}:
  {==}

def work.list(~memory: Rt.Layout, ~limits: Cfg.Limits, +ss: Funs(), +ps: Pts(), +b: Nat, +ns: Nm.Names) -> {Ba.All(Tw.Funs(b, memory), ss, Vw.Gl(b, memory, ns, Vw.Qs(ps, ns)), Vw.Hs(~limits, ps, b)) == Rf.Src.funs(~memory, Vw.Source(~memory, ~limits, ss, ps, b, ns)) : Funs()}:
  {==}

def main.in(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: V.T(Lm.Layout.fits(Sl.Layout.role(memory))), +st: List<&2, Fl.Block>, +ps: Pts(), +ns: Nm.Names, +ok: V.T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +a: V.T(Ck.Apart(Fs.Prog{st, ps}))) ->
  Gc.Funs.in(Vm.Gl(Ba.At(Se.Home.funs(~limits, st)), memory, ns), Rf.Src.funs(~memory, Vm.Source(~memory, ~limits, Se.Home.funs(~limits, st), ps, Ba.At(Se.Home.funs(~limits, st)), ns))):
  +ss = Se.Home.funs(~limits, st)
  +b = Ba.At(ss)
  +e = {Cu.End.value{} : Cu.End}
  +z = Sl.Layout.role(memory)
  %main.list(~memory, ~limits, ss, ps, b, ns) : Gc.Funs.in(Vm.Gl(b, memory, ns), _)
  own.in(Rt.Runtime.funs.of(z), Tm.Funs(b, memory), ss, Vm.Gl(b, memory, ns), H.Was(~limits, ps, e), Vm.Hs(~limits, ps, b, memory, ns), {==}, {==}, Tm.same(b, memory), Vm.numbers(b, memory, ns),
    Vr.ordinary(~limits, z, fits, Fs.Prog{st, ps}, e, Ck.more(Fs.Prog{st, ps}, e, ok, a)),
    H.grown(~limits, Mh.Sites(~limits, ps, 0n, b, Vm.Size(b, ns), ns), ps, e, Ma.Fun.answer(b, Sl.Slots.of(memory)), {==}, Mh.grown(~limits, ps, 0n, b, Vm.Size(b, ns), ns)))

def work.in(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: V.T(Lm.Layout.fits(Sl.Layout.role(memory))), +st: List<&2, Fl.Block>, +ps: Pts(), +ns: Nm.Names, +ok: V.T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +a: V.T(Ck.Apart(Fs.Prog{st, ps}))) ->
  Gc.Funs.in(Vw.Gl(Ba.At(Se.Home.funs(~limits, st)), memory, ns, Vw.Qs(ps, ns)), Rf.Src.funs(~memory, Vw.Source(~memory, ~limits, Se.Home.funs(~limits, st), ps, Ba.At(Se.Home.funs(~limits, st)), ns))):
  +ss = Se.Home.funs(~limits, st)
  +b = Ba.At(ss)
  +e = {Cu.End.call{} : Cu.End}
  +z = Sl.Layout.role(memory)
  %work.list(~memory, ~limits, ss, ps, b, ns) : Gc.Funs.in(Vw.Gl(b, memory, ns, Vw.Qs(ps, ns)), _)
  own.in(Rt.Runtime.funs.of(z), Tw.Funs(b, memory), ss, Vw.Gl(b, memory, ns, Vw.Qs(ps, ns)), H.Was(~limits, ps, e), Vw.Hs(~limits, ps, b), {==}, {==}, Tw.same(b, memory), Vw.numbers(b, memory, ns, Vw.Qs(ps, ns)),
    Vr.ordinary(~limits, z, fits, Fs.Prog{st, ps}, e, Ck.more(Fs.Prog{st, ps}, e, ok, a)),
    H.grown(~limits, Cu.Parts.funs(~limits, ps), ps, e, Wo.Fun.reply(b, Tu.pays()), {==}, R.grown.refl(Cu.Parts.funs(~limits, ps))))

# What the rows and the ends call
# -------------------------------

# the functions gs of a main: its own ones, those of the runtime that it changes, and those that it keeps
def Main.funs(+y: Rt.Layout, +ns: Nm.Names, +b: Nat, +st: List<&2, Fl.Block>, +qs: Pts(), +gs: Funs()) -> Data:
  Gc.And(Gc.Funs.in(Vm.Gl(b, y, ns), gs), Gc.And({Nt.Fun.find(gs, Nt.Fn.rt{Rt.Rt.run()}) == Some{Ma.Fun.run(b)} : Maybe<&2, Nt.Fun>},
    Me.Funs.end(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, 0n, st, qs}, Sl.Layout.role(y), gs, b, Tu.pays())))

def agree(+b: Nat, +y: Rt.Layout, +st: List<&2, Fl.Block>, +qs: Pts(), +as: Funs(), +bs: Funs()) -> Cl.Agree(Me.Us(), Me.Us(), Ss.Fix.fs(Ss.Fix{Sl.Layout.role(y), Gc.Lim.none{}, 0n, st, qs}), Rf.Fcat(Rf.Fcat(Tm.Funs(b, y), as), bs)):
  (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))))))

def field.in(+b: Nat, +y: Rt.Layout, +ns: Nm.Names, +gs: Funs(), h: Gc.Funs.in(Vm.Gl(b, y, ns), gs)) -> Me.Is.fun(gs, Cd.Code.field.write(Ma.Code.codec(b)), Cd.Fun.field.write(Ma.Code.codec(b))):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{x, _}}}}}}}}}}}}}}}}:
      x

def main.has(+b: Nat, +y: Rt.Layout, +ns: Nm.Names, +st: List<&2, Fl.Block>, +qs: Pts(), +as: Funs(), +bs: Funs(), +low: Gc.Le(Rt.Rt.start(), b), +h: Gc.Funs.in(Vm.Gl(b, y, ns), Rf.Fcat(Rf.Fcat(Tm.Funs(b, y), as), bs))) -> Main.funs(y, ns, b, st, qs, Rf.Fcat(Rf.Fcat(Tm.Funs(b, y), as), bs)):
  (h, ({==}, ((agree(b, y, st, qs, as, bs), low), ({==}, ({==}, ({==}, field.in(b, y, ns, Rf.Fcat(Rf.Fcat(Tm.Funs(b, y), as), bs), h)))))))

def Work.funs(+y: Rt.Layout, +ns: Nm.Names, +b: Nat, +ps: Pts(), +gs: Funs()) -> Data:
  Gc.And({Nt.Fun.find(gs, Nt.Fn.rt{Rt.Rt.run()}) == Some{Wo.Fun.run(b)} : Maybe<&2, Nt.Fun>}, Gc.Funs.in(Vw.Gl(b, y, ns, Vw.Qs(ps, ns)), gs))

# What Prog.main and Prog.worker give
# -----------------------------------

def main.with(~memory: Rt.Layout, ~limits: Cfg.Limits, +st: List<&2, Fl.Block>, +ps: Pts(), +ns: Nm.Names, +s2: List<&2, Fl.Block>, +qs: Pts(), few: Bool, +src: Rup.Source,
  +h: Gc.Funs.in(Vm.Gl(Ba.At(Se.Home.funs(~limits, st)), memory, ns), Rf.Src.funs(~memory, Vm.Source(~memory, ~limits, Se.Home.funs(~limits, st), ps, Ba.At(Se.Home.funs(~limits, st)), ns))),
  e: {Ma.Main.with(~memory, ~limits, ~Tu.pays(), Se.Home.funs(~limits, st), ps, Ba.At(Se.Home.funs(~limits, st)), ns, few) == Some{src} : Maybe<&2, Rup.Source>}) -> Main.funs(memory, ns, Ba.At(Se.Home.funs(~limits, st)), s2, qs, Rf.Src.funs(~memory, src)):
  match few e:
    case True{} e:
      +ss = Se.Home.funs(~limits, st)
      +b = Ba.At(ss)
      +all = {Rf.Fcat(Rf.Fcat(Tm.Funs(b, memory), Rf.Fcat(ss, Vm.Gl(b, memory, ns))), Nt.Parts.funs(Vm.Hs(~limits, ps, b, memory, ns))) : Funs()}
      +cats = {main.cats(~memory, ~limits, ss, ps, b, ns) : {all == Rf.Src.funs(~memory, Vm.Source(~memory, ~limits, ss, ps, b, ns)) : Funs()}}
      +h2 = {(%Equal.sym(Funs(), all, Rf.Src.funs(~memory, Vm.Source(~memory, ~limits, ss, ps, b, ns)), cats) : Gc.Funs.in(Vm.Gl(b, memory, ns), _); h) : Gc.Funs.in(Vm.Gl(b, memory, ns), all)}
      Rf.src.some(Ma.Main.of(~memory, ~limits, ~Tu.pays(), ss, ps, b, ns, Vm.Blocks(b, ns)), src, r => Main.funs(memory, ns, b, s2, qs, Rf.Src.funs(~memory, r)), e,
        (%Vm.source.eq(~memory, ~limits, ss, ps, b, ns) : Main.funs(memory, ns, b, s2, qs, Rf.Src.funs(~memory, _));
          (%cats : Main.funs(memory, ns, b, s2, qs, _);
            main.has(b, memory, ns, s2, qs, Rf.Fcat(ss, Vm.Gl(b, memory, ns)), Nt.Parts.funs(Vm.Hs(~limits, ps, b, memory, ns)), K.le.of_zero(R.Len(ss)), h2))))
    case False{} e:
      K.none.some(Rup.Source, Main.funs(memory, ns, Ba.At(Se.Home.funs(~limits, st)), s2, qs, Rf.Src.funs(~memory, src)), src, e)

def work.with(~memory: Rt.Layout, ~limits: Cfg.Limits, +st: List<&2, Fl.Block>, +ps: Pts(), +ns: Nm.Names, few: Bool, +src: Rup.Source,
  +h: Gc.Funs.in(Vw.Gl(Ba.At(Se.Home.funs(~limits, st)), memory, ns, Vw.Qs(ps, ns)), Rf.Src.funs(~memory, Vw.Source(~memory, ~limits, Se.Home.funs(~limits, st), ps, Ba.At(Se.Home.funs(~limits, st)), ns))),
  e: {Wo.Worker.with(~memory, ~limits, ~Tu.pays(), Se.Home.funs(~limits, st), ps, Ba.At(Se.Home.funs(~limits, st)), ns, few) == Some{src} : Maybe<&2, Rup.Source>}) -> Work.funs(memory, ns, Ba.At(Se.Home.funs(~limits, st)), ps, Rf.Src.funs(~memory, src)):
  match few e:
    case True{} e:
      +ss = Se.Home.funs(~limits, st)
      +b = Ba.At(ss)
      Rf.src.some(Vw.Source(~memory, ~limits, ss, ps, b, ns), src, r => Work.funs(memory, ns, b, ps, Rf.Src.funs(~memory, r)), e, ({==}, h))
    case False{} e:
      K.none.some(Rup.Source, Work.funs(memory, ns, Ba.At(Se.Home.funs(~limits, st)), ps, Rf.Src.funs(~memory, src)), src, e)

# The laws
# --------

# all of it together. x is the main's own Fix, which Rf.Main.role comes to when the program is written out
def main.join(~memory: Rt.Layout, ~limits: Cfg.Limits, +src: Rup.Source, +max: Nat, +st: List<&2, Fl.Block>, +ps: Pts(), +p: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>,
  +good: Sp.Run.good(~limits, Ro.Run{Fs.Prog{st, ps}, p, i, rs}), +e: {Ma.Prog.main(~memory, ~limits, ~Tu.pays(), Fs.Prog{st, ps}) == Some{src} : Maybe<&2, Rup.Source>}, +slots: Ms.Slots.fit(memory), +below: Me.Slots.below(Sl.Slots.of(memory), Sl.Layout.role(memory)),
  fine: Rf.Role.fine(Rf.Main.role(~memory, ~limits, Fs.Prog{st, ps}, src, Gc.Lim.none{}, max)), +names: Ns.Names.fine(Nm.Prog.names(Fs.Prog{st, ps})),
  +cuts: C.Cuts.named(Cu.Parts.cuts(ps, 0n, Cu.End.value{}), Nm.Prog.names(Fs.Prog{st, ps}), Ns.Names.funcs(Nm.Prog.names(Fs.Prog{st, ps}))),
  funs: Main.funs(memory, Nm.Prog.names(Fs.Prog{st, ps}), Ba.At(Se.Home.funs(~limits, st)), List.append(&2, Fl.Block, Se.Home.blocks(~limits, st), Sa.Stubs(Sb.Next(Se.Home.blocks(~limits, st)))), Rf.Homes(~limits, ps, Cu.End.value{}), Rf.Src.funs(~memory, src))) ->
  Sp.Main.is_of(~memory, ~limits, src, max, Ns.Names.law(Nm.Prog.names(Fs.Prog{st, ps})), Rf.Main.role(~memory, ~limits, Fs.Prog{st, ps}, src, Gc.Lim.none{}, max), Ro.Run{Fs.Prog{st, ps}, p, i, rs}):
  match fine funs:
    case Tuple{+fix, +hv} Tuple{+own, Tuple{+run, +end}}:
      +us = Ns.Names.funcs(Nm.Prog.names(Fs.Prog{st, ps}))
      ((good, e), ({==}, ((fix, hv), ((({==}, ({==}, slots)), ((({==}, {==}), (names, (us, ({==}, cuts)))), (fix, (run, own)))), ((fix, {==}), ((end, below), ({==}, {==})))))))

def main.of(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: Fits(memory), +src: Rup.Source, +max: Nat, +st: List<&2, Fl.Block>, +ps: Pts(), +p: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>,
  +good: Sp.Run.good(~limits, Ro.Run{Fs.Prog{st, ps}, p, i, rs}), +ok: V.T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +few: {(Cu.Parts.are_apart(ps) && Nm.Names.are_few(Nm.Prog.names(Fs.Prog{st, ps}))) == True{} : Bool},
  +e: {Ma.Prog.main(~memory, ~limits, ~Tu.pays(), Fs.Prog{st, ps}) == Some{src} : Maybe<&2, Rup.Source>}) ->
  Sp.Main.is_of(~memory, ~limits, src, max, Ns.Names.law(Nm.Prog.names(Fs.Prog{st, ps})), Rf.Main.role(~memory, ~limits, Fs.Prog{st, ps}, src, Gc.Lim.none{}, max), Ro.Run{Fs.Prog{st, ps}, p, i, rs}):
  match fits:
    case Tuple{+fit, Tuple{+lay, Tuple{Tuple{_, +slots}, +below}}}:
      +q = {Fs.Prog{st, ps} : Fs.Prog}
      +ns = Nm.Prog.names(q)
      +s2 = Se.Home.blocks(~limits, st)
      +fn = {Cu.End.value{} : Cu.End}
      +fine = {Rf.main(~memory, ~limits, lay, q, ok, src, e, Gc.Lim.none{}, max) : Rf.Role.fine(Rf.Main.role(~memory, ~limits, q, src, Gc.Lim.none{}, max))}
      main.join(~memory, ~limits, src, max, st, ps, p, i, rs, good, e, slots, below, fine,
        names.fine(q, K.and.r(Cu.Parts.are_apart(ps), Nm.Names.are_few(ns), few)), Cn.built(st, ps, Cu.End.value{}, K.and.r(Cu.Parts.are_apart(ps), Nm.Names.are_few(ns), few)),
        main.with(~memory, ~limits, st, ps, ns, List.append(&2, Fl.Block, s2, Sa.Stubs(Sb.Next(s2))), Rf.Homes(~limits, ps, fn), Cu.Parts.are_apart(ps) && Nm.Names.are_few(ns), src, main.in(~memory, ~limits, fit, st, ps, ns, ok, K.and.l(Cu.Parts.are_apart(ps), Nm.Names.are_few(ns), few)), e))

def work.join(~memory: Rt.Layout, ~limits: Cfg.Limits, +src: Rup.Source, +max: Nat, +st: List<&2, Fl.Block>, +ps: Pts(), +p: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>,
  +good: Sp.Run.good(~limits, Ro.Run{Fs.Prog{st, ps}, p, i, rs}), +e: {Wo.Prog.worker(~memory, ~limits, ~Tu.pays(), Fs.Prog{st, ps}) == Some{src} : Maybe<&2, Rup.Source>}, +slots: Ws.Slots.fit(memory),
  fine: Rf.Role.fine(Rf.Work.role(~memory, ~limits, Fs.Prog{st, ps}, src, Gc.Lim.none{}, max)), +names: Ns.Names.fine(Nm.Prog.names(Fs.Prog{st, ps})),
  +cuts: C.Cuts.named(Cu.Parts.cuts(ps, 0n, Cu.End.call{}), Nm.Prog.names(Fs.Prog{st, ps}), Ns.Names.funcs(Nm.Prog.names(Fs.Prog{st, ps}))),
  funs: Work.funs(memory, Nm.Prog.names(Fs.Prog{st, ps}), Ba.At(Se.Home.funs(~limits, st)), ps, Rf.Src.funs(~memory, src))) ->
  Sp.Work.is_of(~memory, ~limits, src, max, Ns.Names.law(Nm.Prog.names(Fs.Prog{st, ps})), Rf.Work.role(~memory, ~limits, Fs.Prog{st, ps}, src, Gc.Lim.none{}, max), Ro.Run{Fs.Prog{st, ps}, p, i, rs}):
  match fine:
    case Tuple{+fix, +hv}:
      +us = Ns.Names.funcs(Nm.Prog.names(Fs.Prog{st, ps}))
      ((good, e), ({==}, ((fix, hv), (({==}, ({==}, slots)), ((names, (us, ({==}, cuts))), (fix, funs))))))

def work.of(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: Fits(memory), +src: Rup.Source, +max: Nat, +st: List<&2, Fl.Block>, +ps: Pts(), +p: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>,
  +good: Sp.Run.good(~limits, Ro.Run{Fs.Prog{st, ps}, p, i, rs}), +ok: V.T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +few: {(Cu.Parts.are_apart(ps) && Nm.Names.are_few(Nm.Prog.names(Fs.Prog{st, ps}))) == True{} : Bool},
  +e: {Wo.Prog.worker(~memory, ~limits, ~Tu.pays(), Fs.Prog{st, ps}) == Some{src} : Maybe<&2, Rup.Source>}) ->
  Sp.Work.is_of(~memory, ~limits, src, max, Ns.Names.law(Nm.Prog.names(Fs.Prog{st, ps})), Rf.Work.role(~memory, ~limits, Fs.Prog{st, ps}, src, Gc.Lim.none{}, max), Ro.Run{Fs.Prog{st, ps}, p, i, rs}):
  match fits:
    case Tuple{+fit, Tuple{+lay, Tuple{+slots, _}}}:
      +q = {Fs.Prog{st, ps} : Fs.Prog}
      +ns = Nm.Prog.names(q)
      +n1 = {K.and.r(Cu.Parts.are_apart(ps), Nm.Names.are_few(ns), few) : {Nm.Names.are_few(ns) == True{} : Bool}}
      work.join(~memory, ~limits, src, max, st, ps, p, i, rs, good, e, slots, Rf.worker(~memory, ~limits, lay, q, ok, src, e, Gc.Lim.none{}, max), names.fine(q, n1), Cn.built(st, ps, Cu.End.call{}, n1),
        work.with(~memory, ~limits, st, ps, ns, Cu.Parts.are_apart(ps) && Nm.Names.are_few(ns), src, work.in(~memory, ~limits, fit, st, ps, ns, ok, K.and.l(Cu.Parts.are_apart(ps), Nm.Names.are_few(ns), few)), e))

# FACT: Main.built.law of steps.bend
def main(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: Fits(memory), +src: Rup.Source, +max: Nat, q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +good: Sp.Run.good(~limits, Ro.Run{q, p, i, rs}),
  +e: {Ma.Prog.main(~memory, ~limits, ~Tu.pays(), q) == Some{src} : Maybe<&2, Rup.Source>}) -> Sp.Main.is_of(~memory, ~limits, src, max, Ns.Names.law(Nm.Prog.names(q)), Rf.Main.role(~memory, ~limits, q, src, Gc.Lim.none{}, max), Ro.Run{q, p, i, rs}):
  match q:
    case Fs.Prog{+st, +ps}:
      +ss = Se.Home.funs(~limits, st)
      +ns = Nm.Prog.names(Fs.Prog{st, ps})
      main.of(~memory, ~limits, fits, src, max, st, ps, p, i, rs, good, ok(~limits, Fs.Prog{st, ps}, p, i, rs, good), Vr.main.few(~memory, ~limits, Cu.Parts.are_apart(ps) && Nm.Names.are_few(ns), ss, ps, Ba.At(ss), ns, src, e), e)

# FACT: and Work.built.law
def worker(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: Fits(memory), +src: Rup.Source, +max: Nat, q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +good: Sp.Run.good(~limits, Ro.Run{q, p, i, rs}),
  +e: {Wo.Prog.worker(~memory, ~limits, ~Tu.pays(), q) == Some{src} : Maybe<&2, Rup.Source>}) -> Sp.Work.is_of(~memory, ~limits, src, max, Ns.Names.law(Nm.Prog.names(q)), Rf.Work.role(~memory, ~limits, q, src, Gc.Lim.none{}, max), Ro.Run{q, p, i, rs}):
  match q:
    case Fs.Prog{+st, +ps}:
      +ss = Se.Home.funs(~limits, st)
      +ns = Nm.Prog.names(Fs.Prog{st, ps})
      work.of(~memory, ~limits, fits, src, max, st, ps, p, i, rs, good, ok(~limits, Fs.Prog{st, ps}, p, i, rs, good), Vr.worker.few(~memory, ~limits, Cu.Parts.are_apart(ps) && Nm.Names.are_few(ns), ss, ps, Ba.At(ss), ns, src, e), e)

# With the numbers of the targets
# -------------------------------

# as fits.at of valid_big.bend
def fits.at(~memory: Rt.Layout, +y: Rt.Layout, +e: {y == memory : Rt.Layout}, h: Fits(y)) -> Fits(memory):
  %e : Fits(_)
  h

def fits.wasm() -> Fits(Tune.layout()):
  (Lf.wasm(), (Rf.layout.wasm(), (({==}, ({==}, {==})), ({==}, ({==}, {==})))))

def fits.spirv() -> Fits(Stu.layout()):
  (Lf.spirv(), (Gl.fine(Sl.Layout.role(Stu.layout()), {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}), (({==}, ({==}, {==})), ({==}, ({==}, {==})))))

def main.wasm() -> Sp.Main.built.law(~Tune.layout(), ~Tune.limits()):
  src => max => q => p => i => rs => good => e => main(~Tune.layout(), ~Tune.limits(), fits.at(~Tune.layout(), Tune.layout(), {==}, fits.wasm()), src, max, q, p, i, rs, good, e)

def worker.wasm() -> Sp.Work.built.law(~Tune.layout(), ~Tune.limits()):
  src => max => q => p => i => rs => good => e => worker(~Tune.layout(), ~Tune.limits(), fits.at(~Tune.layout(), Tune.layout(), {==}, fits.wasm()), src, max, q, p, i, rs, good, e)

def main.spirv() -> Sp.Main.built.law(~Stu.layout(), ~Stu.limits()):
  src => max => q => p => i => rs => good => e => main(~Stu.layout(), ~Stu.limits(), fits.at(~Stu.layout(), Stu.layout(), {==}, fits.spirv()), src, max, q, p, i, rs, good, e)

def worker.spirv() -> Sp.Work.built.law(~Stu.layout(), ~Stu.limits()):
  src => max => q => p => i => rs => good => e => worker(~Stu.layout(), ~Stu.limits(), fits.at(~Stu.layout(), Stu.layout(), {==}, fits.spirv()), src, max, q, p, i, rs, good, e)
