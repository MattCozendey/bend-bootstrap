# The hook of a role, by its name
# ===============================
#
# The builder gives each role its own function in place of the hook: Fun.answer to a main and Fun.reply to a helper. FACT main, worker: the functions of
# the role have this one under the name of the hook. b: the number of its first own function.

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
import ./valid_work.bend as Vw
import ./valid_work_rt.bend as Tw
import ./work_row_spec.bend as Ws

import ../../../../Compiler/Native/proofs/same.bend as Same
import ./valid_sub.bend as S
import ./valid_hook.bend as Vh
import ./built.bend as Bt
import ./layout_fits.bend as Lf
import ./valid_big.bend as Bg

def Funs() -> Data:
  List<&2, Nt.Fun>

def Is(+gs: Funs(), +f: Nt.Fn, +d: Nt.Fun) -> Data:
  {Nt.Fun.find(gs, f) == Some{d} : Maybe<&2, Nt.Fun>}

# The homes before it
# -------------------

def skip.if(b: Bool, +g: Nt.Fn, +m: Nat, +c: Nt.Ins, +ys: Funs(), +f: Nt.Fn, +d: Nt.Fun, +h: Nt.Home, +u: Nat, +e: {Nt.Fn.is_eq(g, f) == b : Bool}, +nm: V.T(Nt.Fn.is_eq(g, Nt.Home.fn(h, u))), +away: G.Away(f, h), +next: Is(ys, f, d)) ->
  {Nt.Fun.find.if(b, Nt.Fun{g, m, c}, z => Nt.Fun.find(ys, f)) == Some{d} : Maybe<&2, Nt.Fun>}:
  match b:
    case True{}:
      G.clash({Nt.Fun.find.if(True{}, Nt.Fun{g, m, c}, z => Nt.Fun.find(ys, f)) == Some{d} : Maybe<&2, Nt.Fun>}, Nt.Home.is_eq(S.Fn.home(f), h), away, (%Same.fn.eq(g, f, e) : V.T(Nt.Home.is_eq(S.Fn.home(_), h)); G.near(g, h, u, nm)))
    case False{}:
      next

# as skip of valid_grow.bend, with the function that is found
def skip(gs: Funs(), +t: Funs(), +f: Nt.Fn, +d: Nt.Fun, +h: Nt.Home, +u: Nat, +a: G.Named(gs, h, u), +away: G.Away(f, h), +i: Is(t, f, d)) -> Is(R.Cat(gs, t), f, d):
  match gs a:
    case Nil{} _:
      i
    case Con{Nt.Fun{+g, +m, +c}, +rest} +a:
      +x = Nt.Fn.is_eq(g, Nt.Home.fn(h, u))
      +y = Nt.Fun.are_of(rest, h, 1n+u)
      skip.if(Nt.Fn.is_eq(g, f), g, m, c, R.Cat(rest, t), f, d, h, u, {==}, K.and.l(x, y, a), away, skip(rest, t, f, d, h, 1n+u, K.and.r(x, y, a), away, i))

# a: the functions of the cuts
def in.homes(ps: List<&2, Nt.Part>, +a: Funs(), +n: Nat, +c: Nt.Ins, +nm: G.Are(Vh.With(ps, a, [Nt.Fun{Cu.Hook.fn(), n, c}]))) -> Is(Nt.Parts.funs(Vh.With(ps, a, [Nt.Fun{Cu.Hook.fn(), n, c}])), Cu.Hook.fn(), Nt.Fun{Cu.Hook.fn(), n, c}):
  match ps nm:
    case Nil{} +nm:
      +f = {[Nt.Fun{Cu.Hook.fn(), n, c}] : Funs()}
      skip(a, f, Cu.Hook.fn(), Nt.Fun{Cu.Hook.fn(), n, c}, Cu.Home.cuts(), 0n, G.part.named(Cu.Home.cuts(), a, [Nt.Part{Cu.Home.hook(), f}], nm), {==}, {==})
    case Con{Nt.Part{+i, +fs}, +rest} +nm:
      +b = {[Nt.Fun{Cu.Hook.fn(), n, c}] : Funs()}
      +more = Vh.With(rest, a, b)
      skip(fs, Nt.Parts.funs(more), Cu.Hook.fn(), Nt.Fun{Cu.Hook.fn(), n, c}, i, 0n, G.part.named(i, fs, more, nm), Vh.has.hook(rest, a, b, i, G.part.new(i, fs, more, nm)), in.homes(rest, a, n, c, G.part.rest(i, fs, more, nm)))

# rs, ss, gl: the runtime of the role, the functions that start it, and its own ones
def in.all(+r: Funs(), +rs: Funs(), +ss: Funs(), +gl: Funs(), +ps: List<&2, Nt.Part>, +hs: List<&2, Nt.Part>, +a: Funs(), +n: Nat, +c: Nt.Ins, h: Ba.Has(r, rs, ss, gl, ps, Vh.With(hs, a, [Nt.Fun{Cu.Hook.fn(), n, c}]))) ->
  Is(Ba.All(rs, ss, gl, Vh.With(hs, a, [Nt.Fun{Cu.Hook.fn(), n, c}])), Cu.Hook.fn(), Nt.Fun{Cu.Hook.fn(), n, c}):
  match h:
    case Tuple{+nm, _}:
      +ws = Vh.With(hs, a, [Nt.Fun{Cu.Hook.fn(), n, c}])
      skip(R.New(rs, ss, gl), Nt.Parts.funs(ws), Cu.Hook.fn(), Nt.Fun{Cu.Hook.fn(), n, c}, Nt.Home.rt{}, 0n, G.part.named(Nt.Home.rt{}, R.New(rs, ss, gl), ws, nm), {==}, in.homes(hs, a, n, c, G.part.rest(Nt.Home.rt{}, R.New(rs, ss, gl), ws, nm)))

def in.good(+r: Funs(), +rs: Funs(), +ss: Funs(), +gl: Funs(), +ps: List<&2, Nt.Part>, +hs: List<&2, Nt.Part>, +a: Funs(), +n: Nat, +c: Nt.Ins, +l: {R.Len(r) == 127n : Nat}, +same: V.T(R.are.same(r, rs)), +num: R.Numbers(gl, Ba.At(ss)),
  g: R.Good(R.Cat(r, ss), ps), gh: G.Grown(ps, Vh.With(hs, a, [Nt.Fun{Cu.Hook.fn(), n, c}]))) -> Is(Ba.All(rs, ss, gl, Vh.With(hs, a, [Nt.Fun{Cu.Hook.fn(), n, c}])), Cu.Hook.fn(), Nt.Fun{Cu.Hook.fn(), n, c}):
  match g:
    case Tuple{+m, _}:
      in.all(r, rs, ss, gl, ps, hs, a, n, c, Ba.names(r, rs, ss, gl, ps, Vh.With(hs, a, [Nt.Fun{Cu.Hook.fn(), n, c}]), l, same, num, m, gh))

def code(f: Nt.Fun) -> Nt.Ins:
  match f:
    case Nt.Fun{_, _, c}:
      c

# The roles
# ---------

def main.in(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: V.T(Lm.Layout.fits(Sl.Layout.role(memory))), +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +ns: Nm.Names, +ok: V.T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +a: V.T(Ck.Apart(Fs.Prog{st, ps}))) ->
  Is(Rf.Src.funs(~memory, Vm.Source(~memory, ~limits, Se.Home.funs(~limits, st), ps, Ba.At(Se.Home.funs(~limits, st)), ns)), Cu.Hook.fn(), Ma.Fun.answer(Ba.At(Se.Home.funs(~limits, st)), Sl.Slots.of(memory))):
  +ss = Se.Home.funs(~limits, st)
  +b = Ba.At(ss)
  +e = {Cu.End.value{} : Cu.End}
  +z = Sl.Layout.role(memory)
  +f = Ma.Fun.answer(b, Sl.Slots.of(memory))
  in.good(Rt.Runtime.funs.of(z), Tm.Funs(b, memory), ss, Vm.Gl(b, memory, ns), H.Was(~limits, ps, e), Mh.Sites(~limits, ps, 0n, b, Vm.Size(b, ns), ns), Se.Blocks.sel(Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, e))), 3n, code(f), {==}, Tm.same(b, memory), Vm.numbers(b, memory, ns),
    Vr.ordinary(~limits, z, fits, Fs.Prog{st, ps}, e, Ck.more(Fs.Prog{st, ps}, e, ok, a)), H.grown(~limits, Mh.Sites(~limits, ps, 0n, b, Vm.Size(b, ns), ns), ps, e, f, {==}, Mh.grown(~limits, ps, 0n, b, Vm.Size(b, ns), ns)))

def main.with(~memory: Rt.Layout, ~limits: Cfg.Limits, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +ns: Nm.Names, few: Bool, +src: Rup.Source,
  +h: Is(Rf.Src.funs(~memory, Vm.Source(~memory, ~limits, Se.Home.funs(~limits, st), ps, Ba.At(Se.Home.funs(~limits, st)), ns)), Cu.Hook.fn(), Ma.Fun.answer(Ba.At(Se.Home.funs(~limits, st)), Sl.Slots.of(memory))),
  e: {Ma.Main.with(~memory, ~limits, ~Tu.pays(), Se.Home.funs(~limits, st), ps, Ba.At(Se.Home.funs(~limits, st)), ns, few) == Some{src} : Maybe<&2, Rup.Source>}) -> Is(Rf.Src.funs(~memory, src), Cu.Hook.fn(), Ma.Fun.answer(Ba.At(Se.Home.funs(~limits, st)), Sl.Slots.of(memory))):
  match few e:
    case True{} e:
      +ss = Se.Home.funs(~limits, st)
      +b = Ba.At(ss)
      Rf.src.some(Ma.Main.of(~memory, ~limits, ~Tu.pays(), ss, ps, b, ns, Vm.Blocks(b, ns)), src, r => Is(Rf.Src.funs(~memory, r), Cu.Hook.fn(), Ma.Fun.answer(b, Sl.Slots.of(memory))), e,
        (%Vm.source.eq(~memory, ~limits, ss, ps, b, ns) : Is(Rf.Src.funs(~memory, _), Cu.Hook.fn(), Ma.Fun.answer(b, Sl.Slots.of(memory))); h))
    case False{} e:
      K.none.some(Rup.Source, Is(Rf.Src.funs(~memory, src), Cu.Hook.fn(), Ma.Fun.answer(Ba.At(Se.Home.funs(~limits, st)), Sl.Slots.of(memory))), src, e)

def main.few(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: V.T(Lm.Layout.fits(Sl.Layout.role(memory))), +src: Rup.Source, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +ok: V.T(Fs.Prog.is_ok(Fs.Prog{st, ps})),
  +e: {Ma.Prog.main(~memory, ~limits, ~Tu.pays(), Fs.Prog{st, ps}) == Some{src} : Maybe<&2, Rup.Source>}, +few: {(Cu.Parts.are_apart(ps) && Nm.Names.are_few(Nm.Prog.names(Fs.Prog{st, ps}))) == True{} : Bool}) -> Is(Rf.Src.funs(~memory, src), Cu.Hook.fn(), Ma.Fun.answer(Ba.At(Se.Home.funs(~limits, st)), Sl.Slots.of(memory))):
  +ns = Nm.Prog.names(Fs.Prog{st, ps})
  main.with(~memory, ~limits, st, ps, ns, Cu.Parts.are_apart(ps) && Nm.Names.are_few(ns), src, main.in(~memory, ~limits, fits, st, ps, ns, ok, K.and.l(Cu.Parts.are_apart(ps), Nm.Names.are_few(ns), few)), e)

# FACT: q is a program that is right, and src is its main
def main(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: V.T(Lm.Layout.fits(Sl.Layout.role(memory))), +src: Rup.Source, q: Fs.Prog, +ok: V.T(Fs.Prog.is_ok(q)), +e: {Ma.Prog.main(~memory, ~limits, ~Tu.pays(), q) == Some{src} : Maybe<&2, Rup.Source>}) ->
  Is(Rf.Src.funs(~memory, src), Cu.Hook.fn(), Ma.Fun.answer(Rf.First(~limits, q), Sl.Slots.of(memory))):
  match q:
    case Fs.Prog{+st, +ps}:
      +ss = Se.Home.funs(~limits, st)
      +ns = Nm.Prog.names(Fs.Prog{st, ps})
      main.few(~memory, ~limits, fits, src, st, ps, ok, e, Vr.main.few(~memory, ~limits, Cu.Parts.are_apart(ps) && Nm.Names.are_few(ns), ss, ps, Ba.At(ss), ns, src, e))

def worker.in(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: V.T(Lm.Layout.fits(Sl.Layout.role(memory))), +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +ns: Nm.Names, +ok: V.T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +a: V.T(Ck.Apart(Fs.Prog{st, ps}))) ->
  Is(Rf.Src.funs(~memory, Vw.Source(~memory, ~limits, Se.Home.funs(~limits, st), ps, Ba.At(Se.Home.funs(~limits, st)), ns)), Cu.Hook.fn(), Wo.Fun.reply(Ba.At(Se.Home.funs(~limits, st)), Tu.pays())):
  +ss = Se.Home.funs(~limits, st)
  +b = Ba.At(ss)
  +e = {Cu.End.call{} : Cu.End}
  +z = Sl.Layout.role(memory)
  +f = Wo.Fun.reply(b, Tu.pays())
  in.good(Rt.Runtime.funs.of(z), Tw.Funs(b, memory), ss, Vw.Gl(b, memory, ns, Vw.Qs(ps, ns)), H.Was(~limits, ps, e), Cu.Parts.funs(~limits, ps), Se.Blocks.sel(Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, e))), 2n, code(f), {==}, Tw.same(b, memory), Vw.numbers(b, memory, ns, Vw.Qs(ps, ns)),
    Vr.ordinary(~limits, z, fits, Fs.Prog{st, ps}, e, Ck.more(Fs.Prog{st, ps}, e, ok, a)), H.grown(~limits, Cu.Parts.funs(~limits, ps), ps, e, f, {==}, R.grown.refl(Cu.Parts.funs(~limits, ps))))

def worker.with(~memory: Rt.Layout, ~limits: Cfg.Limits, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +ns: Nm.Names, few: Bool, +src: Rup.Source,
  +h: Is(Rf.Src.funs(~memory, Vw.Source(~memory, ~limits, Se.Home.funs(~limits, st), ps, Ba.At(Se.Home.funs(~limits, st)), ns)), Cu.Hook.fn(), Wo.Fun.reply(Ba.At(Se.Home.funs(~limits, st)), Tu.pays())),
  e: {Wo.Worker.with(~memory, ~limits, ~Tu.pays(), Se.Home.funs(~limits, st), ps, Ba.At(Se.Home.funs(~limits, st)), ns, few) == Some{src} : Maybe<&2, Rup.Source>}) -> Is(Rf.Src.funs(~memory, src), Cu.Hook.fn(), Wo.Fun.reply(Ba.At(Se.Home.funs(~limits, st)), Tu.pays())):
  match few e:
    case True{} e:
      +ss = Se.Home.funs(~limits, st)
      +b = Ba.At(ss)
      Rf.src.some(Vw.Source(~memory, ~limits, ss, ps, b, ns), src, r => Is(Rf.Src.funs(~memory, r), Cu.Hook.fn(), Wo.Fun.reply(b, Tu.pays())), e, h)
    case False{} e:
      K.none.some(Rup.Source, Is(Rf.Src.funs(~memory, src), Cu.Hook.fn(), Wo.Fun.reply(Ba.At(Se.Home.funs(~limits, st)), Tu.pays())), src, e)

def worker.few(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: V.T(Lm.Layout.fits(Sl.Layout.role(memory))), +src: Rup.Source, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +ok: V.T(Fs.Prog.is_ok(Fs.Prog{st, ps})),
  +e: {Wo.Prog.worker(~memory, ~limits, ~Tu.pays(), Fs.Prog{st, ps}) == Some{src} : Maybe<&2, Rup.Source>}, +few: {(Cu.Parts.are_apart(ps) && Nm.Names.are_few(Nm.Prog.names(Fs.Prog{st, ps}))) == True{} : Bool}) -> Is(Rf.Src.funs(~memory, src), Cu.Hook.fn(), Wo.Fun.reply(Ba.At(Se.Home.funs(~limits, st)), Tu.pays())):
  +ns = Nm.Prog.names(Fs.Prog{st, ps})
  worker.with(~memory, ~limits, st, ps, ns, Cu.Parts.are_apart(ps) && Nm.Names.are_few(ns), src, worker.in(~memory, ~limits, fits, st, ps, ns, ok, K.and.l(Cu.Parts.are_apart(ps), Nm.Names.are_few(ns), few)), e)

# FACT: q is a program that is right, and src is its helper
def worker(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: V.T(Lm.Layout.fits(Sl.Layout.role(memory))), +src: Rup.Source, q: Fs.Prog, +ok: V.T(Fs.Prog.is_ok(q)), +e: {Wo.Prog.worker(~memory, ~limits, ~Tu.pays(), q) == Some{src} : Maybe<&2, Rup.Source>}) ->
  Is(Rf.Src.funs(~memory, src), Cu.Hook.fn(), Wo.Fun.reply(Rf.First(~limits, q), Tu.pays())):
  match q:
    case Fs.Prog{+st, +ps}:
      +ss = Se.Home.funs(~limits, st)
      +ns = Nm.Prog.names(Fs.Prog{st, ps})
      worker.few(~memory, ~limits, fits, src, st, ps, ok, e, Vr.worker.few(~memory, ~limits, Cu.Parts.are_apart(ps) && Nm.Names.are_few(ns), ss, ps, Ba.At(ss), ns, src, e))

# With the numbers of the targets, for a run that is good
# -------------------------------------------------------

def main.wasm(+src: Rup.Source, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, good: Sp.Run.good(~Tune.limits(), Ro.Run{q, p, i, rs}), +e: {Ma.Prog.main(~Tune.layout(), ~Tune.limits(), ~Tu.pays(), q) == Some{src} : Maybe<&2, Rup.Source>}) ->
  Is(Rf.Src.funs(~Tune.layout(), src), Cu.Hook.fn(), Ma.Fun.answer(Rf.First(~Tune.limits(), q), Sl.Slots.of(Tune.layout()))):
  main(~Tune.layout(), ~Tune.limits(), Bg.fits.at(~Tune.layout(), Tune.layout(), {==}, Lf.wasm()), src, q, Bt.ok(~Tune.limits(), q, p, i, rs, good), e)

def worker.wasm(+src: Rup.Source, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, good: Sp.Run.good(~Tune.limits(), Ro.Run{q, p, i, rs}), +e: {Wo.Prog.worker(~Tune.layout(), ~Tune.limits(), ~Tu.pays(), q) == Some{src} : Maybe<&2, Rup.Source>}) ->
  Is(Rf.Src.funs(~Tune.layout(), src), Cu.Hook.fn(), Wo.Fun.reply(Rf.First(~Tune.limits(), q), Tu.pays())):
  worker(~Tune.layout(), ~Tune.limits(), Bg.fits.at(~Tune.layout(), Tune.layout(), {==}, Lf.wasm()), src, q, Bt.ok(~Tune.limits(), q, p, i, rs, good), e)

def main.spirv(+src: Rup.Source, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, good: Sp.Run.good(~Stu.limits(), Ro.Run{q, p, i, rs}), +e: {Ma.Prog.main(~Stu.layout(), ~Stu.limits(), ~Tu.pays(), q) == Some{src} : Maybe<&2, Rup.Source>}) ->
  Is(Rf.Src.funs(~Stu.layout(), src), Cu.Hook.fn(), Ma.Fun.answer(Rf.First(~Stu.limits(), q), Sl.Slots.of(Stu.layout()))):
  main(~Stu.layout(), ~Stu.limits(), Bg.fits.at(~Stu.layout(), Stu.layout(), {==}, Lf.spirv()), src, q, Bt.ok(~Stu.limits(), q, p, i, rs, good), e)

def worker.spirv(+src: Rup.Source, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, good: Sp.Run.good(~Stu.limits(), Ro.Run{q, p, i, rs}), +e: {Wo.Prog.worker(~Stu.layout(), ~Stu.limits(), ~Tu.pays(), q) == Some{src} : Maybe<&2, Rup.Source>}) ->
  Is(Rf.Src.funs(~Stu.layout(), src), Cu.Hook.fn(), Wo.Fun.reply(Rf.First(~Stu.limits(), q), Tu.pays())):
  worker(~Stu.layout(), ~Stu.limits(), Bg.fits.at(~Stu.layout(), Stu.layout(), {==}, Lf.spirv()), src, q, Bt.ok(~Stu.limits(), q, p, i, rs, good), e)
