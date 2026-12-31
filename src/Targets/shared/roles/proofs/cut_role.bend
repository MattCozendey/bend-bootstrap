# The function of a cut of a main
# ===============================
#
# A cut of a program is made of the block of a frame, and a main has it under its name: as a block of its program in Flow, and as the function that Select makes of this
# block. FACT main: so for each cut that Held.fine of state.bend speaks of. The homes of the program give calls in place of sites (main.bend), but the home of
# the cuts has none.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/impl.bend as Se
import ../../../../Compiler/Select/proofs/layout.bend as Lm
import ../../../../Compiler/Select/proofs/valid.bend as V
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../Pair/tuning.bend as Tu
import ../../../Wasm/tuning.bend as Tune
import ../../../Spirv/tuning.bend as Stu
import ../cut.bend as Cu
import ../main.bend as Ma
import ../names.bend as Nm
import ../slots.bend as Sl
import ./cut_ok.bend as Ck
import ./role_fine.bend as Rf
import ./valid_base.bend as Ba
import ./valid_grow.bend as G
import ./valid_main.bend as Vm
import ./valid_main_homes.bend as Mh
import ./valid_main_rt.bend as Tm
import ./valid_role.bend as R
import ./valid_roles.bend as Vr
import ../../../../Compiler/Native/proofs/same.bend as Same
import ./valid_sub.bend as S
import ./valid_hook.bend as Vh
import ../../../../Compiler/Select/proofs/found.bend as Fd
import ../../../../Compiler/Select/proofs/walks.bend as Wk
import ../../../../Compiler/Select/proofs/join_blocks.bend as Jb
import ../../../../Compiler/Select/proofs/join_spec.bend as J
import ../../../../Compiler/Select/proofs/find.bend as F
import ../../../../Compiler/Select/proofs/sim_block.bend as Bk
import ./call_spec.bend as C
import ./cut_real.bend as Cr
import ./home_found.bend as Hf
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./layout_fits.bend as Lf
import ./valid_big.bend as Bg

def Cuts() -> Data:
  List<&2, Cu.Cut>

def Bls() -> Data:
  List<&2, Fl.Block>

def Funs() -> Data:
  List<&2, Nt.Fun>

def MF() -> Data:
  Maybe<&2, Nt.Fun>

def MB() -> Data:
  Maybe<&2, Fl.Block>

def Val.end() -> Cu.End:
  Cu.End.value{}

# What a cut is made of
# ---------------------

# c: the code of the frame f, whose block has n values. d: the code of the cut
def Of(+bs: Bls(), x: Cu.Cut) -> Data:
  match x:
    case Cu.Cut{+f, +n, _, Fl.Block{_, +w, +l, +d}}:
      Gc.And({w == Fl.Way.frame{} : Fl.Way}, Gc.And({l == n : Nat}, Hp.Ex(Fl.Code, c => Gc.And({Fl.Block.find(bs, f) == Some{Fl.Block{f, Fl.Way.frame{}, n, c}} : MB()}, {Cu.Code.cut(c, n, [0n], Cu.End.value{}) == Some{d} : Maybe<&2, Fl.Code>}))))

def Maybe.of(z: Maybe<&2, Cu.Cut>, +bs: Bls()) -> Data:
  match z:
    case Some{x}:
      Of(bs, x)
    case None{}:
      Unit

def when.of(z: Maybe<&2, Fl.Code>, +bs: Bls(), +f: Nt.Fn, +n: Nat, +c: Fl.Code, +g: Nt.Fn, +h: {Fl.Block.find(bs, f) == Some{Fl.Block{f, Fl.Way.frame{}, n, c}} : MB()}, +q: {Cu.Code.cut(c, n, [0n], Cu.End.value{}) == z : Maybe<&2, Fl.Code>}) ->
  Maybe.of(Cu.Cut.when(z, f, n, c, g, Cu.End.value{}), bs):
  match z:
    case Some{+r}:
      ({==}, ({==}, (c, (h, q))))
    case None{}:
      Unit{}

def few.of(few: Bool, +bs: Bls(), +f: Nt.Fn, +n: Nat, +c: Fl.Code, +g: Nt.Fn, +h: {Fl.Block.find(bs, f) == Some{Fl.Block{f, Fl.Way.frame{}, n, c}} : MB()}) -> Maybe.of(Cu.Cut.of(few, f, n, c, g, Cu.End.value{}), bs):
  match few:
    case True{}:
      when.of(Cu.Code.cut(c, n, [0n], Cu.End.value{}), bs, f, n, c, g, h, {==})
    case False{}:
      Unit{}

def block.of(b: Fl.Block, +bs: Bls(), +g: Nt.Fn, h: Hf.Found(bs, b)) -> Maybe.of(Cu.Block.cut(b, g, Cu.End.value{}), bs):
  match b h:
    case Fl.Block{+f, Fl.Way.frame{}, +n, +c} +h:
      few.of(Nat.is_le(n, 31n), bs, f, n, c, g, h)
    case Fl.Block{_, Fl.Way.run{}, _, _} _:
      Unit{}
    case Fl.Block{_, Fl.Way.fun{_}, _, _} _:
      Unit{}
    case Fl.Block{_, Fl.Way.exp{}, _, _} _:
      Unit{}

def add.of(z: Maybe<&2, Cu.Cut>, +bs: Bls(), +x: Cu.Cut, +u: Nat, more: Nat -> Cuts(), a: Maybe.of(z, bs), h: Cr.Is.in(Cu.Cuts.add(z, u, more), x), ih: @+v: Nat -> Cr.Is.in(more(v), x) -> Of(bs, x)) -> Of(bs, x):
  match z h:
    case None{} h:
      ih(u)(h)
    case Some{+y} Inl{e}:
      %e : Of(bs, _)
      a
    case Some{+y} Inr{h}:
      ih(1n+u)(h)

def blocks.of(cs: Bls(), +bs: Bls(), +u: Nat, +x: Cu.Cut, f: Hf.Founds(cs, bs), h: Cr.Is.in(Cu.Blocks.cuts(cs, u, Cu.End.value{}), x)) -> Of(bs, x):
  match cs f:
    case Nil{} _:
      Empty.absurd(Of(bs, x), h)
    case Con{+b, +rest} Tuple{a, +g}:
      add.of(Cu.Block.cut(b, Nt.Home.fn(Cu.Home.cuts(), u), Cu.End.value{}), bs, x, u, v => Cu.Blocks.cuts(rest, v, Cu.End.value{}), block.of(b, bs, Nt.Home.fn(Cu.Home.cuts(), u), a), h, +v => i => blocks.of(rest, bs, v, x, g, i))

def parts.of(ps: List<&2, Fs.Part>, +bs: Bls(), +u: Nat, +x: Cu.Cut, f: Cr.Parts.found(ps, bs), h: Cr.Is.in(Cu.Parts.cuts(ps, u, Cu.End.value{}), x)) -> Of(bs, x):
  match ps f:
    case Nil{} _:
      Empty.absurd(Of(bs, x), h)
    case Con{Fs.Part{+g, +cs}, +rest} Tuple{+a, +b}:
      +ds = {Cu.Blocks.cuts(cs, u, Cu.End.value{}) : Cuts()}
      +w = Nat.add(List.length(&2, Cu.Cut, ds), u)
      Cr.alt(Cr.Is.in(ds, x), Cr.Is.in(Cu.Parts.cuts(rest, w, Cu.End.value{}), x), Of(bs, x), Cr.in.app(ds, Cu.Parts.cuts(rest, w, Cu.End.value{}), x, h), i => blocks.of(cs, bs, u, x, a, i), i => parts.of(rest, bs, w, x, b, i))

# The place of its block
# ----------------------

def Cut.block(x: Cu.Cut) -> Fl.Block:
  match x:
    case Cu.Cut{_, _, _, b}:
      b

def index.up(+f: Nt.Fn, +n: Nat, +m: U32, +b: Fl.Block, +rest: Cuts(), +x: Cu.Cut, h: Hp.Ex(Nat, u => Wk.At(Cu.Cuts.blocks(rest), u, Cut.block(x)))) -> Hp.Ex(Nat, u => Wk.At(Cu.Cuts.blocks(Con{Cu.Cut{f, n, m, b}, rest}), u, Cut.block(x))):
  (+u, e) = h
  (1n+u, e)

def index(cs: Cuts(), +x: Cu.Cut, h: Cr.Is.in(cs, x)) -> Hp.Ex(Nat, u => Wk.At(Cu.Cuts.blocks(cs), u, Cut.block(x))):
  match cs h:
    case Nil{} h:
      Empty.absurd(Hp.Ex(Nat, u => Wk.At(Nil{}, u, Cut.block(x))), h)
    case Con{Cu.Cut{+f, +n, +m, +b}, +rest} Inl{+e}:
      (0n, Equal.cong(Cu.Cut, MB(), y => Some{Cut.block(y)}, Cu.Cut{f, n, m, b}, x, e))
    case Con{Cu.Cut{+f, +n, +m, +b}, +rest} Inr{h}:
      index.up(f, n, m, b, rest, x, index(rest, x, h))

# The functions
# -------------

def skip.if(b: Bool, +g: Nt.Fun, +r: MF(), +z: MF(), +e: {b == False{} : Bool}, h: {r == z : MF()}) -> {Nt.Fun.find.if(b, g, u => r) == z : MF()}:
  match b:
    case True{}:
      K.ft({Nt.Fun.find.if(True{}, g, u => r) == z : MF()}, e)
    case False{}:
      h

def off.at(b: Bool, +g: Nt.Fn, +f: Nt.Fn, +h: Nt.Home, +u: Nat, +e: {Nt.Fn.is_eq(g, f) == b : Bool}, +nm: V.T(Nt.Fn.is_eq(g, Nt.Home.fn(h, u))), +away: G.Away(f, h)) -> {b == False{} : Bool}:
  match b:
    case True{}:
      G.clash({True{} == False{} : Bool}, Nt.Home.is_eq(S.Fn.home(f), h), away, (%Same.fn.eq(g, f, e) : V.T(Nt.Home.is_eq(S.Fn.home(_), h)); G.near(g, h, u, nm)))
    case False{}:
      {==}

# the functions gs of another home than that of f
def skip(gs: Funs(), +t: Funs(), +f: Nt.Fn, +h: Nt.Home, +u: Nat, +a: G.Named(gs, h, u), +away: G.Away(f, h)) -> {Nt.Fun.find(R.Cat(gs, t), f) == Nt.Fun.find(t, f) : MF()}:
  match gs a:
    case Nil{} _:
      {==}
    case Con{Nt.Fun{+g, +m, +c}, +rest} +a:
      +x = Nt.Fn.is_eq(g, Nt.Home.fn(h, u))
      +y = Nt.Fun.are_of(rest, h, 1n+u)
      skip.if(Nt.Fn.is_eq(g, f), Nt.Fun{g, m, c}, Nt.Fun.find(R.Cat(rest, t), f), Nt.Fun.find(t, f), off.at(Nt.Fn.is_eq(g, f), g, f, h, u, {==}, K.and.l(x, y, a), away), skip(rest, t, f, h, 1n+u, K.and.r(x, y, a), away))

def has.cuts(ps: List<&2, Nt.Part>, +a: Funs(), +b: Funs(), +i: Nt.Home, +no: {Nt.Parts.has(Vh.With(ps, a, b), i) == False{} : Bool}) -> {Nt.Home.is_eq(Cu.Home.cuts(), i) == False{} : Bool}:
  match ps:
    case Nil{}:
      G.no.l(Nt.Home.is_eq(Cu.Home.cuts(), i), Bool.or(Nt.Home.is_eq(Cu.Home.hook(), i), False{}), no)
    case Con{Nt.Part{+h, _}, +rest}:
      has.cuts(rest, a, b, i, G.no.r(Nt.Home.is_eq(h, i), Nt.Parts.has(Vh.With(rest, a, b), i), no))

def find.app(+a: Funs(), +b: Funs(), +f: Nt.Fn, +g: Nt.Fun, e: {Nt.Fun.find(a, f) == Some{g} : MF()}) -> {Nt.Fun.find(R.Cat(a, b), f) == Some{g} : MF()}:
  %Equal.sym(MF(), Nt.Fun.find(R.Cat(a, b), f), Maybe.or(&2, Nt.Fun, Nt.Fun.find(a, f), Nt.Fun.find(b, f)), F.fun.app(a, b, f)) : {_ == Some{g} : MF()}
  Fd.or.some(Nt.Fun, Nt.Fun.find(a, f), Nt.Fun.find(b, f), g, e)

# a: the functions of the cuts, b: that of the hook
def in.homes(ps: List<&2, Nt.Part>, +a: Funs(), +b: Funs(), +k: Nat, +g: Nt.Fun, +nm: G.Are(Vh.With(ps, a, b)), +e: {Nt.Fun.find(a, Nt.Home.fn(Cu.Home.cuts(), k)) == Some{g} : MF()}) -> {Nt.Fun.find(Nt.Parts.funs(Vh.With(ps, a, b)), Nt.Home.fn(Cu.Home.cuts(), k)) == Some{g} : MF()}:
  match ps nm:
    case Nil{} _:
      find.app(a, Nt.Parts.funs([Nt.Part{Cu.Home.hook(), b}]), Nt.Home.fn(Cu.Home.cuts(), k), g, e)
    case Con{Nt.Part{+i, +fs}, +rest} +nm:
      +f = Nt.Home.fn(Cu.Home.cuts(), k)
      +more = Vh.With(rest, a, b)
      Equal.trans(MF(), Nt.Fun.find(R.Cat(fs, Nt.Parts.funs(more)), f), Nt.Fun.find(Nt.Parts.funs(more), f), Some{g}, skip(fs, Nt.Parts.funs(more), f, i, 0n, G.part.named(i, fs, more, nm), has.cuts(rest, a, b, i, G.part.new(i, fs, more, nm))), in.homes(rest, a, b, k, g, G.part.rest(i, fs, more, nm), e))

def Is(+gs: Funs(), +f: Nt.Fn, +g: Nt.Fun) -> Data:
  {Nt.Fun.find(gs, f) == Some{g} : MF()}

# how the homes with the cuts a and the hook b have the function g
def Homed(+hs: List<&2, Nt.Part>, +a: Funs(), +b: Funs(), +f: Nt.Fn, +g: Nt.Fun) -> Type:
  @+nm: G.Are(Vh.With(hs, a, b)) -> Is(Nt.Parts.funs(Vh.With(hs, a, b)), f, g)

def in.all(+r: Funs(), +rs: Funs(), +ss: Funs(), +gl: Funs(), +ps: List<&2, Nt.Part>, +hs: List<&2, Nt.Part>, +a: Funs(), +b: Funs(), +f: Nt.Fn, +g: Nt.Fun, +away: G.Away(f, Nt.Home.rt{}), e: Homed(hs, a, b, f, g), h: Ba.Has(r, rs, ss, gl, ps, Vh.With(hs, a, b))) -> Is(Ba.All(rs, ss, gl, Vh.With(hs, a, b)), f, g):
  match h:
    case Tuple{+nm, _}:
      +ws = Vh.With(hs, a, b)
      Equal.trans(MF(), Nt.Fun.find(R.Cat(R.New(rs, ss, gl), Nt.Parts.funs(ws)), f), Nt.Fun.find(Nt.Parts.funs(ws), f), Some{g}, skip(R.New(rs, ss, gl), Nt.Parts.funs(ws), f, Nt.Home.rt{}, 0n, G.part.named(Nt.Home.rt{}, R.New(rs, ss, gl), ws, nm), away), e(G.part.rest(Nt.Home.rt{}, R.New(rs, ss, gl), ws, nm)))

def in.good(+r: Funs(), +rs: Funs(), +ss: Funs(), +gl: Funs(), +ps: List<&2, Nt.Part>, +hs: List<&2, Nt.Part>, +a: Funs(), +b: Funs(), +f: Nt.Fn, +g: Nt.Fun, +away: G.Away(f, Nt.Home.rt{}), e: Homed(hs, a, b, f, g), +l: {R.Len(r) == 127n : Nat}, +same: V.T(R.are.same(r, rs)), +num: R.Numbers(gl, Ba.At(ss)),
  z: R.Good(R.Cat(r, ss), ps), gh: G.Grown(ps, Vh.With(hs, a, b))) -> Is(Ba.All(rs, ss, gl, Vh.With(hs, a, b)), f, g):
  match z:
    case Tuple{+m, _}:
      in.all(r, rs, ss, gl, ps, hs, a, b, f, g, away, e, Ba.names(r, rs, ss, gl, ps, Vh.With(hs, a, b), l, same, num, m, gh))

def Sel(+ps: List<&2, Fs.Part>) -> Funs():
  Se.Blocks.sel(Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, Cu.End.value{})))

def Sites(~memory: Rt.Layout, ~limits: Cfg.Limits, +st: Bls(), +ps: List<&2, Fs.Part>, +ns: Nm.Names) -> List<&2, Nt.Part>:
  +b = Ba.At(Se.Home.funs(~limits, st))
  Mh.Sites(~limits, ps, 0n, b, Vm.Size(b, ns), ns)

def Hook.fun(~memory: Rt.Layout, ~limits: Cfg.Limits, +st: Bls()) -> Nt.Fun:
  Ma.Fun.answer(Ba.At(Se.Home.funs(~limits, st)), Sl.Slots.of(memory))

def main.in(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: V.T(Lm.Layout.fits(Sl.Layout.role(memory))), +st: Bls(), +ps: List<&2, Fs.Part>, +ns: Nm.Names, +ok: V.T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +ap: V.T(Ck.Apart(Fs.Prog{st, ps})), +f: Nt.Fn, +g: Nt.Fun, +away: G.Away(f, Nt.Home.rt{}),
  e: Homed(Sites(~memory, ~limits, st, ps, ns), Sel(ps), [Hook.fun(~memory, ~limits, st)], f, g)) -> Is(Rf.Src.funs(~memory, Vm.Source(~memory, ~limits, Se.Home.funs(~limits, st), ps, Ba.At(Se.Home.funs(~limits, st)), ns)), f, g):
  +ss = Se.Home.funs(~limits, st)
  +b = Ba.At(ss)
  +v = {Cu.End.value{} : Cu.End}
  +z = Sl.Layout.role(memory)
  +hs = Mh.Sites(~limits, ps, 0n, b, Vm.Size(b, ns), ns)
  +h = Ma.Fun.answer(b, Sl.Slots.of(memory))
  in.good(Rt.Runtime.funs.of(z), Tm.Funs(b, memory), ss, Vm.Gl(b, memory, ns), Vh.Was(~limits, ps, v), hs, Sel(ps), [h], f, g, away, e, {==}, Tm.same(b, memory), Vm.numbers(b, memory, ns),
    Vr.ordinary(~limits, z, fits, Fs.Prog{st, ps}, v, Ck.more(Fs.Prog{st, ps}, v, ok, ap)), Vh.grown(~limits, hs, ps, v, h, {==}, Mh.grown(~limits, ps, 0n, b, Vm.Size(b, ns), ns)))

def main.with(~memory: Rt.Layout, ~limits: Cfg.Limits, +st: Bls(), +ps: List<&2, Fs.Part>, +ns: Nm.Names, few: Bool, +src: Rup.Source, +f: Nt.Fn, +g: Nt.Fun,
  +h: Is(Rf.Src.funs(~memory, Vm.Source(~memory, ~limits, Se.Home.funs(~limits, st), ps, Ba.At(Se.Home.funs(~limits, st)), ns)), f, g),
  e: {Ma.Main.with(~memory, ~limits, ~Tu.pays(), Se.Home.funs(~limits, st), ps, Ba.At(Se.Home.funs(~limits, st)), ns, few) == Some{src} : Maybe<&2, Rup.Source>}) -> Is(Rf.Src.funs(~memory, src), f, g):
  match few e:
    case True{} e:
      +ss = Se.Home.funs(~limits, st)
      +b = Ba.At(ss)
      Rf.src.some(Ma.Main.of(~memory, ~limits, ~Tu.pays(), ss, ps, b, ns, Vm.Blocks(b, ns)), src, r => Is(Rf.Src.funs(~memory, r), f, g), e,
        (%Vm.source.eq(~memory, ~limits, ss, ps, b, ns) : Is(Rf.Src.funs(~memory, _), f, g); h))
    case False{} e:
      K.none.some(Rup.Source, Is(Rf.Src.funs(~memory, src), f, g), src, e)

def main.homed(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: V.T(Lm.Layout.fits(Sl.Layout.role(memory))), +src: Rup.Source, +st: Bls(), +ps: List<&2, Fs.Part>, +ok: V.T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +e: {Ma.Prog.main(~memory, ~limits, ~Tu.pays(), Fs.Prog{st, ps}) == Some{src} : Maybe<&2, Rup.Source>}, +f: Nt.Fn, +g: Nt.Fun, +away: G.Away(f, Nt.Home.rt{}),
  i: Homed(Sites(~memory, ~limits, st, ps, Nm.Prog.names(Fs.Prog{st, ps})), Sel(ps), [Hook.fun(~memory, ~limits, st)], f, g)) -> Is(Rf.Src.funs(~memory, src), f, g):
  +ns = Nm.Prog.names(Fs.Prog{st, ps})
  main.with(~memory, ~limits, st, ps, ns, Cu.Parts.are_apart(ps) && Nm.Names.are_few(ns), src, f, g, main.in(~memory, ~limits, fits, st, ps, ns, ok, Vr.main.apart(~memory, ~limits, Fs.Prog{st, ps}, src, e), f, g, away, i), e)

def main.funs(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: V.T(Lm.Layout.fits(Sl.Layout.role(memory))), +src: Rup.Source, +st: Bls(), +ps: List<&2, Fs.Part>, +ok: V.T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +e: {Ma.Prog.main(~memory, ~limits, ~Tu.pays(), Fs.Prog{st, ps}) == Some{src} : Maybe<&2, Rup.Source>}, +k: Nat, +g: Nt.Fun, +i: Is(Sel(ps), Nt.Home.fn(Cu.Home.cuts(), k), g)) ->
  Is(Rf.Src.funs(~memory, src), Nt.Home.fn(Cu.Home.cuts(), k), g):
  +hs = Sites(~memory, ~limits, st, ps, Nm.Prog.names(Fs.Prog{st, ps}))
  +h = Hook.fun(~memory, ~limits, st)
  main.homed(~memory, ~limits, fits, src, st, ps, ok, e, Nt.Home.fn(Cu.Home.cuts(), k), g, {==}, +nm => in.homes(hs, Sel(ps), [h], k, g, nm, i))

# The hook
# --------

def hook.homes(ps: List<&2, Nt.Part>, +a: Funs(), +n: Nat, +c: Nt.Ins, +nm: G.Are(Vh.With(ps, a, [Nt.Fun{Cu.Hook.fn(), n, c}]))) -> Is(Nt.Parts.funs(Vh.With(ps, a, [Nt.Fun{Cu.Hook.fn(), n, c}])), Cu.Hook.fn(), Nt.Fun{Cu.Hook.fn(), n, c}):
  match ps nm:
    case Nil{} +nm:
      +b = {[Nt.Fun{Cu.Hook.fn(), n, c}] : Funs()}
      Equal.trans(MF(), Nt.Fun.find(R.Cat(a, b), Cu.Hook.fn()), Nt.Fun.find(b, Cu.Hook.fn()), Some{Nt.Fun{Cu.Hook.fn(), n, c}}, skip(a, b, Cu.Hook.fn(), Cu.Home.cuts(), 0n, G.part.named(Cu.Home.cuts(), a, [Nt.Part{Cu.Home.hook(), b}], nm), {==}), {==})
    case Con{Nt.Part{+i, +fs}, +rest} +nm:
      +b = {[Nt.Fun{Cu.Hook.fn(), n, c}] : Funs()}
      +more = Vh.With(rest, a, b)
      Equal.trans(MF(), Nt.Fun.find(R.Cat(fs, Nt.Parts.funs(more)), Cu.Hook.fn()), Nt.Fun.find(Nt.Parts.funs(more), Cu.Hook.fn()), Some{Nt.Fun{Cu.Hook.fn(), n, c}}, skip(fs, Nt.Parts.funs(more), Cu.Hook.fn(), i, 0n, G.part.named(i, fs, more, nm), Vh.has.hook(rest, a, b, i, G.part.new(i, fs, more, nm))), hook.homes(rest, a, n, c, G.part.rest(i, fs, more, nm)))

def Fun.ins(f: Nt.Fun) -> Nt.Ins:
  match f:
    case Nt.Fun{_, _, c}:
      c

# FACT: a main has Fun.answer under the name of the hook
def hook(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: V.T(Lm.Layout.fits(Sl.Layout.role(memory))), +src: Rup.Source, +st: Bls(), +ps: List<&2, Fs.Part>, +ok: V.T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +e: {Ma.Prog.main(~memory, ~limits, ~Tu.pays(), Fs.Prog{st, ps}) == Some{src} : Maybe<&2, Rup.Source>}) ->
  Is(Rf.Src.funs(~memory, src), Cu.Hook.fn(), Ma.Fun.answer(Ba.At(Se.Home.funs(~limits, st)), Sl.Slots.of(memory))):
  +hs = Sites(~memory, ~limits, st, ps, Nm.Prog.names(Fs.Prog{st, ps}))
  +h = Hook.fun(~memory, ~limits, st)
  main.homed(~memory, ~limits, fits, src, st, ps, ok, e, Cu.Hook.fn(), h, {==}, +nm => hook.homes(hs, Sel(ps), 3n, Fun.ins(h), nm))

# The cut
# -------

# THE CUT g OF THE FRAME u: c is the code of the frame, whose block has n values, and d that of the cut. B: the blocks of the role, gs: its functions
def Cut.is(+bs: Bls(), +B: Bls(), +gs: Funs(), +u: Nt.Fn, +g: Nt.Fn) -> Data:
  Hp.Ex(Nat, n => Hp.Ex(Fl.Code, c => Hp.Ex(Fl.Code, d => Gc.And({Fl.Block.find(bs, u) == Some{Fl.Block{u, Fl.Way.frame{}, n, c}} : MB()}, Gc.And({Cu.Code.cut(c, n, [0n], Cu.End.value{}) == Some{d} : Maybe<&2, Fl.Code>},
    Gc.And({Fl.Block.find(B, g) == Some{Fl.Block{g, Fl.Way.frame{}, n, d}} : MB()}, {Nt.Fun.find(gs, g) == Some{Se.Block.fun(Fl.Block{g, Fl.Way.frame{}, n, d})} : MF()}))))))

def founds.at(bs: Bls(), +B: Bls(), u: Nat, +b: Fl.Block, e: Wk.At(bs, u, b), h: Hf.Founds(bs, B)) -> Hf.Found(B, b):
  match bs u h:
    case Nil{} +u _:
      K.none.some(Fl.Block, Hf.Found(B, b), b, e)
    case Con{+x, _} 0n Tuple{a, _}:
      %K.some.inj(Fl.Block, x, b, e) : Hf.Found(B, _)
      a
    case Con{_, +rest} 1n+(+v) Tuple{_, r}:
      founds.at(rest, B, v, b, e, r)

def way.not(-Z: Type, e: {Fl.Way.frame{} == Fl.Way.run{} : Fl.Way}) -> Z:
  K.ft(Z, Equal.cong(Fl.Way, Bool, w => Fl.Way.is_eq(w, Fl.Way.frame{}), Fl.Way.frame{}, Fl.Way.run{}, e))

# the function that Select makes of a frame
def fun.of(+all: Bls(), +r: MF(), +g: Nt.Fn, +n: Nat, +d: Fl.Code, h: Fd.Got(all, r, Fl.Block{g, Fl.Way.frame{}, n, d})) -> {r == Some{Se.Block.fun(Fl.Block{g, Fl.Way.frame{}, n, d})} : MF()}:
  match h:
    case Tuple{+f, Tuple{+e, Inl{+q}}}:
      %q : {r == Some{_} : MF()}
      e
    case Tuple{+f, Tuple{+e, Inr{Tuple{+t, Tuple{_, Tuple{+eb, _}}}}}}:
      way.not({r == Some{Se.Block.fun(Fl.Block{g, Fl.Way.frame{}, n, d})} : MF()}, Bk.start.way(t, g, Fl.Way.frame{}, n, d, eb))

# the block b of the cut, which has the number k + 0 in the home of the cuts
def made(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: V.T(Lm.Layout.fits(Sl.Layout.role(memory))), +src: Rup.Source, +st: Bls(), +ps: List<&2, Fs.Part>, +ok: V.T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +e: {Ma.Prog.main(~memory, ~limits, ~Tu.pays(), Fs.Prog{st, ps}) == Some{src} : Maybe<&2, Rup.Source>},
  +are: V.T(Fs.Blocks.are_of(Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, Cu.End.value{})), Cu.Home.cuts(), 0n)), +g: Nt.Fn, +n: Nat, +d: Fl.Code, +k: Nat, p: Fd.Placed(Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, Cu.End.value{})), Nt.Home.fn(Cu.Home.cuts(), Nat.add(k, 0n)), Fl.Block{g, Fl.Way.frame{}, n, d})) ->
  {Nt.Fun.find(Rf.Src.funs(~memory, src), g) == Some{Se.Block.fun(Fl.Block{g, Fl.Way.frame{}, n, d})} : MF()}:
  (+eg, +fd) = p
  +cs = Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, Cu.End.value{}))
  +f = Nt.Home.fn(Cu.Home.cuts(), Nat.add(k, 0n))
  +b = {Fl.Block{g, Fl.Way.frame{}, n, d} : Fl.Block}
  %Equal.sym(Nt.Fn, g, f, eg) : {Nt.Fun.find(Rf.Src.funs(~memory, src), _) == Some{Se.Block.fun(Fl.Block{g, Fl.Way.frame{}, n, d})} : MF()}
  main.funs(~memory, ~limits, fits, src, st, ps, ok, e, Nat.add(k, 0n), Se.Block.fun(b), fun.of(List.append(&2, Fl.Block, cs, Nil{}), Nt.Fun.find(Se.Blocks.sel(cs), f), g, n, d, Fd.part.got(cs, Cu.Home.cuts(), Nil{}, Nil{}, {==}, are, f, b, fd)))

def named.at(+bs: Bls(), +B: Bls(), +gs: Funs(), +u: Nt.Fn, +g: Nt.Fn, +f2: Nt.Fn, +g2: Nt.Fn, +ef: {f2 == u : Nt.Fn}, +eg: {g2 == g : Nt.Fn}, h: Cut.is(bs, B, gs, f2, g2)) -> Cut.is(bs, B, gs, u, g):
  %ef : Cut.is(bs, B, gs, _, g)
  %eg : Cut.is(bs, B, gs, f2, _)
  h

def one(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: V.T(Lm.Layout.fits(Sl.Layout.role(memory))), +src: Rup.Source, +st: Bls(), +ps: List<&2, Fs.Part>, +ok: V.T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +e: {Ma.Prog.main(~memory, ~limits, ~Tu.pays(), Fs.Prog{st, ps}) == Some{src} : Maybe<&2, Rup.Source>},
  +are: V.T(Fs.Blocks.are_of(Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, Cu.End.value{})), Cu.Home.cuts(), 0n)), +B: Bls(), +fb: Hf.Founds(Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, Cu.End.value{})), B), +u: Nt.Fn, +g: Nt.Fn, +k: Nat, x: Cu.Cut, names: Cr.Names(x, u, g, k), of: Of(Fs.Prog.blocks(Fs.Prog{st, ps}), x),
  at: Hp.Ex(Nat, i => Wk.At(Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, Cu.End.value{})), i, Cut.block(x)))) -> Cut.is(Fs.Prog.blocks(Fs.Prog{st, ps}), B, Rf.Src.funs(~memory, src), u, g):
  match x names of at:
    case Cu.Cut{+f2, +n, +m, Fl.Block{+g2, +w, +l, +d}} Tuple{+ef, Tuple{+eg, _}} Tuple{+ew, Tuple{+el, Tuple{+c, Tuple{+h, +q}}}} Tuple{+i, +a}:
      +cs = Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, Cu.End.value{}))
      +a2 = {(%ew : Wk.At(cs, i, Fl.Block{g2, _, n, d}); %el : Wk.At(cs, i, Fl.Block{g2, w, _, d}); a) : Wk.At(cs, i, Fl.Block{g2, Fl.Way.frame{}, n, d})}
      named.at(Fs.Prog.blocks(Fs.Prog{st, ps}), B, Rf.Src.funs(~memory, src), u, g, f2, g2, ef, eg,
        (n, (c, (d, (h, (q, (founds.at(cs, B, i, Fl.Block{g2, Fl.Way.frame{}, n, d}, a2, fb), made(~memory, ~limits, fits, src, st, ps, ok, e, are, g2, n, d, i, Fd.placed(cs, Cu.Home.cuts(), 0n, i, Fl.Block{g2, Fl.Way.frame{}, n, d}, are, a2)))))))))

def are.of(~limits: Cfg.Limits, +st: Bls(), +ps: List<&2, Fs.Part>, +ok: V.T(Fs.Prog.is_ok(Rf.Flow(~limits, Fs.Prog{st, ps}, Cu.End.value{})))) -> V.T(Fs.Blocks.are_of(Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, Cu.End.value{})), Cu.Home.cuts(), 0n)):
  +cs = Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, Cu.End.value{}))
  +own = {Ck.Own(cs, [Vh.Hook.block(Cu.End.value{})]) : List<&2, Fs.Part>}
  +qs = J.Parts.join(~limits, ps)
  +all = {List.append(&2, Fs.Part, qs, own) : List<&2, Fs.Part>}
  +s2 = Se.Home.blocks(~limits, st)
  Hf.among.of(all, Cu.Home.cuts(), cs, Jb.ok.parts(s2, all, J.Raw(Fs.Prog{s2, all}), ok), Hf.among.r(qs, own, Cu.Home.cuts(), cs, Inl{({==}, {==})}))

def main.at(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: V.T(Lm.Layout.fits(Sl.Layout.role(memory))), +src: Rup.Source, +st: Bls(), +ps: List<&2, Fs.Part>, +ok: V.T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +e: {Ma.Prog.main(~memory, ~limits, ~Tu.pays(), Fs.Prog{st, ps}) == Some{src} : Maybe<&2, Rup.Source>},
  +u: Nt.Fn, +g: Nt.Fn, +k: Nat, h: Hp.Ex(Cu.Cut, x => K.P2(Cr.Is.in(Cu.Parts.cuts(ps, 0n, Cu.End.value{}), x), Cr.Names(x, u, g, k)))) ->
  Cut.is(Fs.Prog.blocks(Fs.Prog{st, ps}), Fs.Prog.blocks(Rf.Prog.stubbed(Rf.Flow(~limits, Fs.Prog{st, ps}, Cu.End.value{}))), Rf.Src.funs(~memory, src), u, g):
  (+x, (+i, names)) = h
  +v = {Cu.End.value{} : Cu.End}
  +p = {Fs.Prog{st, ps} : Fs.Prog}
  +fl = {Rf.flow(~limits, p, v, ok, Vr.main.apart(~memory, ~limits, p, src, e)) : V.T(Fs.Prog.is_ok(Rf.Flow(~limits, p, v)))}
  +B = Fs.Prog.blocks(Rf.Prog.stubbed(Rf.Flow(~limits, p, v)))
  +cs = Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, v))
  one(~memory, ~limits, fits, src, st, ps, ok, e, are.of(~limits, st, ps, fl), B, K.p2.fst(Hf.Founds(cs, B), Hf.Founds([Vh.Hook.block(v)], B), Rf.has.stubbed(~limits, p, v, fl)), u, g, k, x, names,
    parts.of(ps, J.Raw(p), 0n, x, Cr.parts.found(ps, Nil{}, st, ok), i), index(Cu.Parts.cuts(ps, 0n, v), x, i))

# FACT: each cut of a main. q: its source program
def main(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: V.T(Lm.Layout.fits(Sl.Layout.role(memory))), +src: Rup.Source, q: Fs.Prog, +ok: V.T(Fs.Prog.is_ok(q)), +e: {Ma.Prog.main(~memory, ~limits, ~Tu.pays(), q) == Some{src} : Maybe<&2, Rup.Source>},
  +u: Nt.Fn, +g: Nt.Fn, +k: Nat, +h: C.Cuts.has(Rf.Prog.cuts(q, Cu.End.value{}), u, g, k)) -> Cut.is(Fs.Prog.blocks(q), Fs.Prog.blocks(Rf.Prog.stubbed(Rf.Flow(~limits, q, Cu.End.value{}))), Rf.Src.funs(~memory, src), u, g):
  match q:
    case Fs.Prog{+st, +ps}:
      main.at(~memory, ~limits, fits, src, st, ps, ok, e, u, g, k, Cr.has.in(Cu.Parts.cuts(ps, 0n, Cu.End.value{}), u, g, k, h))

# with the numbers of the targets, so that the solver sees them
def wasm(+src: Rup.Source, +q: Fs.Prog, +ok: V.T(Fs.Prog.is_ok(q)), +e: {Ma.Prog.main(~Tune.layout(), ~Tune.limits(), ~Tu.pays(), q) == Some{src} : Maybe<&2, Rup.Source>}, +u: Nt.Fn, +g: Nt.Fn, +k: Nat, +h: C.Cuts.has(Rf.Prog.cuts(q, Cu.End.value{}), u, g, k)) ->
  Cut.is(Fs.Prog.blocks(q), Fs.Prog.blocks(Rf.Prog.stubbed(Rf.Flow(~Tune.limits(), q, Cu.End.value{}))), Rf.Src.funs(~Tune.layout(), src), u, g):
  main(~Tune.layout(), ~Tune.limits(), Bg.fits.at(~Tune.layout(), Tune.layout(), {==}, Lf.wasm()), src, q, ok, e, u, g, k, h)

def spirv(+src: Rup.Source, +q: Fs.Prog, +ok: V.T(Fs.Prog.is_ok(q)), +e: {Ma.Prog.main(~Stu.layout(), ~Stu.limits(), ~Tu.pays(), q) == Some{src} : Maybe<&2, Rup.Source>}, +u: Nt.Fn, +g: Nt.Fn, +k: Nat, +h: C.Cuts.has(Rf.Prog.cuts(q, Cu.End.value{}), u, g, k)) ->
  Cut.is(Fs.Prog.blocks(q), Fs.Prog.blocks(Rf.Prog.stubbed(Rf.Flow(~Stu.limits(), q, Cu.End.value{}))), Rf.Src.funs(~Stu.layout(), src), u, g):
  main(~Stu.layout(), ~Stu.limits(), Bg.fits.at(~Stu.layout(), Stu.layout(), {==}, Lf.spirv()), src, q, ok, e, u, g, k, h)

def hook.wasm(+src: Rup.Source, +st: Bls(), +ps: List<&2, Fs.Part>, +ok: V.T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +e: {Ma.Prog.main(~Tune.layout(), ~Tune.limits(), ~Tu.pays(), Fs.Prog{st, ps}) == Some{src} : Maybe<&2, Rup.Source>}) -> Is(Rf.Src.funs(~Tune.layout(), src), Cu.Hook.fn(), Ma.Fun.answer(Ba.At(Se.Home.funs(~Tune.limits(), st)), Sl.Slots.of(Tune.layout()))):
  hook(~Tune.layout(), ~Tune.limits(), Bg.fits.at(~Tune.layout(), Tune.layout(), {==}, Lf.wasm()), src, st, ps, ok, e)
