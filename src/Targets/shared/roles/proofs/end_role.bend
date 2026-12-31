# The main of a program has the functions that the laws on its turns ask for
# ==========================================================================
#
# FACT main: Funs.end of main_end_spec.bend is true for what Prog.main gives. The functions of the runtime are there as in any program with
# the layout of the role, but for those that a main changes; and the writer of the codec is at its number.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/valid.bend as V
import ../../../../Compiler/Select/proofs/layout.bend as Lm
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../Pair/tuning.bend as Tu
import ../../../Wasm/tuning.bend as Tune
import ../codec.bend as Cd
import ../cut.bend as Cu
import ../main.bend as Ma
import ../names.bend as Nm
import ../pays.bend as Py
import ../slots.bend as Sl2
import ./closed.bend as Cl
import ./cut_ok.bend as Ck
import ./main_end_spec.bend as Es
import ./role_fine.bend as Rf
import ./state.bend as Sa
import ./valid_base.bend as Ba
import ./valid_blocks.bend as Bk
import ./valid_grow.bend as G
import ./valid_hook.bend as H
import ./valid_main.bend as Vm
import ./valid_main_homes.bend as Mh
import ./valid_main_rt.bend as Tm
import ./valid_role.bend as R
import ./valid_roles.bend as Vr
import ./layout_fits.bend as Lf
import ./valid_big.bend as Bg

# The functions
# -------------

# all functions of the program that src stands for
def Src.funs(src: Rup.Source) -> Cl.Funs():
  match src:
    case Rup.Source{rs, ss, ps}:
      List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, rs, ss), Nt.Parts.funs(ps))

# those of the runtime, in front of any others
def runtime.same(+b: Nat, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +as: Cl.Funs(), +bs: Cl.Funs()) -> Cl.Agree(Es.Us(), Es.Us(), Ss.Fix.fs(Ss.Fix{Sl2.Layout.role(y), q, max, st, ps}), R.Cat(R.Cat(Tm.Funs(b, y), as), bs)):
  (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))))))

def runtime.done(+b: Nat, +y: Rt.Layout, +as: Cl.Funs(), +bs: Cl.Funs()) -> Es.Is.fun(R.Cat(R.Cat(Tm.Funs(b, y), as), bs), Sl.Rt.done(), Es.Fun.off(Rt.Fun.done(Sl2.Layout.role(y)))):
  {==}

def runtime.output(+b: Nat, +y: Rt.Layout, +as: Cl.Funs(), +bs: Cl.Funs()) -> Es.Is.fun(R.Cat(R.Cat(Tm.Funs(b, y), as), bs), Rt.Rt.output(), Ma.Fun.output(b, Sl2.Layout.role(y))):
  {==}

def runtime.turn(+b: Nat, +y: Rt.Layout, +as: Cl.Funs(), +bs: Cl.Funs()) -> Es.Is.fun(R.Cat(R.Cat(Tm.Funs(b, y), as), bs), Rt.Rt.turn(), Ma.Fun.turn(Tu.pays())):
  {==}

# the writer of the codec
def second(+b: Nat, +fs: Cl.Funs(), h: Gc.Funs.in(Cd.Codec.funs(b), fs)) -> Es.Is.fun(fs, Cd.Code.field.write(b), Cd.Fun.field.write(b)):
  match h:
    case Tuple{_, Tuple{e, _}}:
      e

def writer(+rs: Cl.Funs(), +ss: Cl.Funs(), +hs: R.Parts(), +y: Rt.Layout, +ns: Nm.Names, +l: {R.Len(rs) == 127n : Nat}, +n: Ba.Named(rs, ss, Vm.Gl(Ba.At(ss), y, ns))) ->
  Es.Is.fun(Ba.All(rs, ss, Vm.Gl(Ba.At(ss), y, ns), hs), Cd.Code.field.write(Ma.Code.codec(Ba.At(ss))), Cd.Fun.field.write(Ma.Code.codec(Ba.At(ss)))):
  +b = Ba.At(ss)
  +cs = Cd.Codec.funs(Ma.Code.codec(b))
  second(Ma.Code.codec(b), Ba.All(rs, ss, Vm.Gl(b, y, ns), hs), Ba.seg(rs, ss, Vm.Gl(b, y, ns), hs, l, n, 14n, cs, R.Cat(Vm.Blocks(b, ns), Vm.Offs(b, y, ns)), {==}, Bk.codec.numbers(Ma.Code.codec(b))))

# The program
# -----------

def whole.ends(+rs: Cl.Funs(), +ss: Cl.Funs(), +hs: R.Parts(), +y: Rt.Layout, +ns: Nm.Names, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +er: {rs == Tm.Funs(Ba.At(ss), y) : Cl.Funs()}, +l: {R.Len(rs) == 127n : Nat}, +n: Ba.Named(rs, ss, Vm.Gl(Ba.At(ss), y, ns))) ->
  Es.Funs.end(Ss.Fix{Sl2.Layout.role(y), q, max, st, ps}, Sl2.Layout.role(y), Ba.All(rs, ss, Vm.Gl(Ba.At(ss), y, ns), hs), Ba.At(ss), Tu.pays()):
  +b = Ba.At(ss)
  +as = R.Cat(ss, Vm.Gl(b, y, ns))
  +bs = Nt.Parts.funs(hs)
  +w = writer(rs, ss, hs, y, ns, l, n)
  +x = {Ss.Fix{Sl2.Layout.role(y), q, max, st, ps} : Ss.Fix}
  ((((%Equal.sym(Cl.Funs(), rs, Tm.Funs(b, y), er) : Cl.Agree(Es.Us(), Es.Us(), Ss.Fix.fs(x), R.Cat(R.Cat(_, as), bs)); runtime.same(b, y, q, max, st, ps, as, bs))), K.le.add(127n, R.Len(ss))),
    ((%Equal.sym(Cl.Funs(), rs, Tm.Funs(b, y), er) : Es.Is.fun(R.Cat(R.Cat(_, as), bs), Sl.Rt.done(), Es.Fun.off(Rt.Fun.done(Sl2.Layout.role(y)))); runtime.done(b, y, as, bs)),
      ((%Equal.sym(Cl.Funs(), rs, Tm.Funs(b, y), er) : Es.Is.fun(R.Cat(R.Cat(_, as), bs), Rt.Rt.output(), Ma.Fun.output(b, Sl2.Layout.role(y))); runtime.output(b, y, as, bs)),
        ((%Equal.sym(Cl.Funs(), rs, Tm.Funs(b, y), er) : Es.Is.fun(R.Cat(R.Cat(_, as), bs), Rt.Rt.turn(), Ma.Fun.turn(Tu.pays())); runtime.turn(b, y, as, bs)), w))))

# Ends for the source src
def Ends(+y: Rt.Layout, +b: Nat, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, src: Rup.Source) -> Data:
  Es.Funs.end(Ss.Fix{Sl2.Layout.role(y), q, max, st, ps}, Sl2.Layout.role(y), Src.funs(src), b, Tu.pays())

# another name of the same layout, for the kernel: it must not open the program to see that the two are one
def ends.at(~memory: Rt.Layout, +y: Rt.Layout, +e: {y == memory : Rt.Layout}, +b: Nat, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +src: Rup.Source, h: Ends(memory, b, q, max, st, ps, src)) -> Ends(y, b, q, max, st, ps, src):
  %Equal.sym(Rt.Layout, y, memory, e) : Ends(_, b, q, max, st, ps, src)
  h

# the functions of a source are one list. In Funs.end the kernel would write out the list again for each function
def source.list(~memory: Rt.Layout, ~limits: Cfg.Limits, +ss: Cl.Funs(), +ps: List<&2, Fs.Part>, +b: Nat, +ns: Nm.Names) -> {Ba.All(Vm.Rs(b, memory), ss, Vm.Gl(b, memory, ns), Vm.Hs(~limits, ps, b, memory, ns)) == Src.funs(Vm.Source(~memory, ~limits, ss, ps, b, ns)) : Cl.Funs()}:
  {==}

def are.of(+r: Cl.Funs(), +rs: Cl.Funs(), +ss: Cl.Funs(), +gl: Cl.Funs(), +ps: R.Parts(), +hs: R.Parts(), h: Ba.Has(r, rs, ss, gl, ps, hs)) -> G.Are(R.Homes(R.New(rs, ss, gl), hs)):
  match h:
    case Tuple{a, _}:
      a

# st2, ps2: the blocks of the role, of which nothing is asked here
def made(~memory: Rt.Layout, ~limits: Cfg.Limits, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +ns: Nm.Names, +q: Gc.Lim, +max: Nat, +st2: List<&2, Fl.Block>, +ps2: List<&2, Fs.Part>, g: H.Law(~limits, Sl2.Layout.role(memory), Fs.Prog{st, ps}, Cu.End.value{})) ->
  Ends(memory, Ba.At(Sl.Home.funs(~limits, st)), q, max, st2, ps2, Vm.Source(~memory, ~limits, Sl.Home.funs(~limits, st), ps, Ba.At(Sl.Home.funs(~limits, st)), ns)):
  match g:
    case Tuple{+n, _}:
      +ss = Sl.Home.funs(~limits, st)
      +b = Ba.At(ss)
      +rs = Vm.Rs(b, memory)
      +gl = Vm.Gl(b, memory, ns)
      +r = Rt.Runtime.funs.of(Sl2.Layout.role(memory))
      +e = {Cu.End.value{} : Cu.End}
      +hs = Vm.Hs(~limits, ps, b, memory, ns)
      +has = {Ba.names(r, rs, ss, gl, H.Was(~limits, ps, e), hs, {==}, Tm.same(b, memory), Vm.numbers(b, memory, ns), n,
        H.grown(~limits, Mh.Sites(~limits, ps, 0n, b, Vm.Size(b, ns), ns), ps, e, Ma.Fun.answer(b, Sl2.Slots.of(memory)), {==}, Mh.grown(~limits, ps, 0n, b, Vm.Size(b, ns), ns))) : Ba.Has(r, rs, ss, gl, H.Was(~limits, ps, e), hs)}
      %source.list(~memory, ~limits, ss, ps, b, ns) : Es.Funs.end(Ss.Fix{Sl2.Layout.role(memory), q, max, st2, ps2}, Sl2.Layout.role(memory), _, b, Tu.pays())
      whole.ends(rs, ss, hs, memory, ns, q, max, st2, ps2, {==}, {==}, G.part.named(Nt.Home.rt{}, R.New(rs, ss, gl), hs, are.of(r, rs, ss, gl, H.Was(~limits, ps, e), hs, has)))

def with(~memory: Rt.Layout, ~limits: Cfg.Limits, +ss: Cl.Funs(), +ps: List<&2, Fs.Part>, +b: Nat, +ns: Nm.Names, few: Bool, +src: Rup.Source, +q: Gc.Lim, +max: Nat, +st2: List<&2, Fl.Block>, +ps2: List<&2, Fs.Part>, h: Ends(memory, b, q, max, st2, ps2, Vm.Source(~memory, ~limits, ss, ps, b, ns)), e: {Ma.Main.with(~memory, ~limits, ~Tu.pays(), ss, ps, b, ns, few) == Some{src} : Maybe<&2, Rup.Source>}) ->
  Ends(memory, b, q, max, st2, ps2, src):
  match few e:
    case True{} e:
      Rf.src.some(Ma.Main.of(~memory, ~limits, ~Tu.pays(), ss, ps, b, ns, Vm.Blocks(b, ns)), src, r => Ends(memory, b, q, max, st2, ps2, r), e,
        (%Vm.source.eq(~memory, ~limits, ss, ps, b, ns) : Ends(memory, b, q, max, st2, ps2, _); h))
    case False{} e:
      K.none.some(Rup.Source, Ends(memory, b, q, max, st2, ps2, src), src, e)

# the number of the first own function
def First(~limits: Cfg.Limits, p: Fs.Prog) -> Nat:
  match p:
    case Fs.Prog{st, _}:
      Ba.At(Sl.Home.funs(~limits, st))

def main.of(~memory: Rt.Layout, ~limits: Cfg.Limits, p: Fs.Prog, g: H.Law(~limits, Sl2.Layout.role(memory), p, Cu.End.value{}), +src: Rup.Source, e: {Ma.Prog.main(~memory, ~limits, ~Tu.pays(), p) == Some{src} : Maybe<&2, Rup.Source>}, +q: Gc.Lim, +max: Nat, +st2: List<&2, Fl.Block>, +ps2: List<&2, Fs.Part>) -> Ends(memory, First(~limits, p), q, max, st2, ps2, src):
  match p g e:
    case Fs.Prog{+st, +ps} g e:
      +ss = Sl.Home.funs(~limits, st)
      +ns = Nm.Prog.names(Fs.Prog{st, ps})
      with(~memory, ~limits, ss, ps, Ba.At(ss), ns, Cu.Parts.are_apart(ps) && Nm.Names.are_few(ns), src, q, max, st2, ps2, made(~memory, ~limits, st, ps, ns, q, max, st2, ps2, g), e)

# FACT: for the main of a well formed program p
def main(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: V.T(Lm.Layout.fits(Sl2.Layout.role(memory))), +p: Fs.Prog, +ok: V.T(Fs.Prog.is_ok(p)), +src: Rup.Source, +e: {Ma.Prog.main(~memory, ~limits, ~Tu.pays(), p) == Some{src} : Maybe<&2, Rup.Source>}, +q: Gc.Lim, +max: Nat, +st2: List<&2, Fl.Block>, +ps2: List<&2, Fs.Part>) ->
  Ends(memory, First(~limits, p), q, max, st2, ps2, src):
  main.of(~memory, ~limits, p, Vr.ordinary(~limits, Sl2.Layout.role(memory), fits, p, Cu.End.value{}, Ck.more(p, Cu.End.value{}, ok, Vr.main.apart(~memory, ~limits, p, src, e))), src, e, q, max, st2, ps2)

# In the memory of the WASM target
# --------------------------------

def main.wasm(+p: Fs.Prog, +ok: V.T(Fs.Prog.is_ok(p)), +src: Rup.Source, +e: {Ma.Prog.main(~Tune.layout(), ~Tune.limits(), ~Tu.pays(), p) == Some{src} : Maybe<&2, Rup.Source>}, +q: Gc.Lim, +max: Nat, +st2: List<&2, Fl.Block>, +ps2: List<&2, Fs.Part>) ->
  Ends(Tune.layout(), First(~Tune.limits(), p), q, max, st2, ps2, src):
  ends.at(~Tune.layout(), Tune.layout(), {==}, First(~Tune.limits(), p), q, max, st2, ps2, src,
    main(~Tune.layout(), ~Tune.limits(), Bg.fits.at(~Tune.layout(), Tune.layout(), {==}, Lf.wasm()), p, ok, src, e, q, max, st2, ps2))

# FACT: the slots are where the laws want them, and the first distance is small
def slots.wasm() -> Es.Slots.below(Sl2.Slots.of(Tune.layout()), Sl2.Layout.role(Tune.layout())):
  ({==}, ({==}, {==}))

def pays.small() -> Sa.Small(Py.Pays.first(Tu.pays())):
  {==}
