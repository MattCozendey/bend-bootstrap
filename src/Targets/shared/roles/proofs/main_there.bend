# Each block of the program is there in a main
# ============================================
#
# FACT there: x is a block of a main in Flow (role_fine.bend, without the stubs), under its name f, and not the hook. Select makes a function of it, with the
# code c. The main has this function under the name f; or, when it has a site, two codes: the first under f, and under a name of the home h the second one,
# with its sites (There of site_home.bend). The frames that wait there are those of the cuts cs, which are a part of the cuts of the program.

import Base
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/impl.bend as Se
import ../../../../Compiler/Select/proofs/found.bend as Fd
import ../cut.bend as Cu
import ../main.bend as Ma
import ../names.bend as Nm
import ./role_fine.bend as Rf
import ./site_home.bend as H
import ./site_homes.bend as Hs
import ./valid_base.bend as Ba
import ./valid_main.bend as Vm
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Select/proofs/find.bend as F
import ../../../../Compiler/Select/proofs/sim_block.bend as Bk
import ../../../../Compiler/Select/proofs/sim_entry.bend as E
import ../../../../Compiler/Select/proofs/walk_start.bend as Wk
import ../../../../Compiler/Select/proofs/walks.bend as Ws
import ../../../../Compiler/Select/proofs/join_blocks.bend as Jb
import ../../../../Compiler/Select/proofs/join_spec.bend as J
import ../../../../Compiler/Select/proofs/layout.bend as Lm
import ../../../../Compiler/Select/proofs/raw_spec.bend as Raw
import ../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../Compiler/Select/proofs/valid.bend as V
import ../../../Pair/tuning.bend as Tu
import ../../../Spirv/tuning.bend as Stu
import ../../../Wasm/tuning.bend as Tune
import ../slots.bend as Sl
import ./cut_ok.bend as Ck
import ./cut_role.bend as Cr
import ./role_found.bend as Rd
import ./role_has.bend as Rh
import ./stubs.bend as Sb
import ./valid_grow.bend as G
import ./valid_hook.bend as Vh
import ./valid_main_homes.bend as Mh
import ./valid_main_rt.bend as Tm
import ./valid_role.bend as R
import ./valid_roles.bend as Vr
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ./mark.bend as Mk
import ./valid_sub.bend as S
import ./layout_fits.bend as Lf
import ./valid_big.bend as Bg

def Bls() -> Data:
  List<&2, Fl.Block>

def Funs() -> Data:
  List<&2, Nt.Fun>

def MB() -> Data:
  Maybe<&2, Fl.Block>

def Fast(+m: Nat, +d: Fl.Code) -> Nt.Ins:
  Se.New.fast(Wk.Slow(d, m, 1n+m), Wk.Slow(d, m, 2n+m))

# the code of the function that Select makes of the block x, with room for a words and n locals: that of the block, or the one that tries a flat array first
def Coded(+all: Bls(), x: Fl.Block, +a: Nat, +n: Nat, +c: Nt.Ins) -> Data:
  match x:
    case Fl.Block{+f, +w, +m, +d}:
      Gc.And({a == Fl.Code.room(d) : Nat}, Gc.And({n == E.Way.words(w, m) : Nat}, Gc.Alt({c == Sn.Gen.code(E.Way.gen(w, m, d)) : Nt.Ins},
        Hp.Ex(Ws.New, t => Gc.And(Fd.Blks(t, all), Gc.And({w == Fl.Way.run{} : Fl.Way}, Gc.And({Fl.Block{f, Fl.Way.run{}, m, d} == Ws.Start(t) : Fl.Block}, {c == Fast(m, d) : Nt.Ins})))))))

# gs has the function of the block x under its name f. b: the first number of the role, bs: how many functions its blocks have
def Has(+all: List<&2, Fl.Block>, +gs: List<&2, Nt.Fun>, +cuts: List<&2, Cu.Cut>, +f: Nt.Fn, +x: Fl.Block, +b: Nat, +bs: Nat, +ns: Nm.Names) -> Data:
  Hp.Ex(Nat, a => Hp.Ex(Nat, n => Hp.Ex(Nt.Ins, c => Gc.And(Coded(all, x, a, n, c), Hp.Ex(Nt.Home, h => Hp.Ex(List<&2, Cu.Cut>, cs => Gc.And(Hs.Mid(cs, cuts), H.There(gs, f, a, n, c, h, b, bs, Ma.Cuts.waits(cs, ns)))))))))

# the main src of the program q
def Main.has(~memory: Rt.Layout, ~limits: Cfg.Limits, +q: Fs.Prog, +src: Rup.Source, +f: Nt.Fn, +x: Fl.Block) -> Data:
  match q:
    case Fs.Prog{+st, +ps}:
      +ns = Nm.Prog.names(Fs.Prog{st, ps})
      +b = Ba.At(Se.Home.funs(~limits, st))
      Has(Fs.Prog.blocks(Rf.Flow(~limits, Fs.Prog{st, ps}, Cu.End.value{})), Rf.Src.funs(~memory, src), Rf.Prog.cuts(Fs.Prog{st, ps}, Cu.End.value{}), f, x, b, Vm.Size(b, ns), ns)

def Fn.is_def(f: Nt.Fn) -> Bool:
  match f:
    case Nt.Fn.def{_, _, _}:
      True{}
    case Nt.Fn.rt{_}:
      False{}

# What Select makes
# -----------------

# g is a function with the name f, for a code of the block x that does not look at the limit first
def Form(+all: Bls(), +x: Fl.Block, +f: Nt.Fn, +g: Nt.Fun) -> Data:
  Hp.Ex(Nat, a => Hp.Ex(Nat, n => Hp.Ex(Nt.Ins, c => Gc.And({g == Se.Fun.of(a, f, n, c) : Nt.Fun}, Gc.And(H.No.lim(c), Coded(all, x, a, n, c))))))

def block.form(+all: Bls(), x: Fl.Block) -> Form(all, x, F.Name.of(x), Se.Block.fun(x)):
  match x:
    case Fl.Block{+f, +w, +m, +d}:
      (Fl.Code.room(d), (E.Way.words(w, m), (Sn.Gen.code(E.Way.gen(w, m, d)), (Bk.fun.of(f, w, m, d), (H.gen.head(d, E.Way.env(w, m), E.Way.frame(w, m), E.Way.words(w, m)), ({==}, ({==}, Inl{{==}})))))))

def fast.form(+all: Bls(), x: Fl.Block, +t: Ws.New, +bl: Fd.Blks(t, all), +e: {x == Ws.Start(t) : Fl.Block}) -> Form(all, x, F.Name.of(x), Se.Fun.fast(x)):
  match x:
    case Fl.Block{+f, +w, +m, +d}:
      +ew = Bk.start.way(t, f, w, m, d, e)
      %Equal.sym(Fl.Way, w, Fl.Way.run{}, ew) : Form(all, Fl.Block{f, _, m, d}, f, Se.Fun.fast(Fl.Block{f, _, m, d}))
      (Fl.Code.room(d), (E.Way.words(Fl.Way.run{}, m), (Fast(m, d), (Bk.fast.of(f, m, d), ({==}, ({==}, ({==}, Inr{(t, (bl, ({==}, ((%ew : {Fl.Block{f, _, m, d} == Ws.Start(t) : Fl.Block}; e), {==}))))})))))))

def form(+all: Bls(), +x: Fl.Block, +g: Nt.Fun, h: Fd.Fun.of(all, x, g)) -> Form(all, x, F.Name.of(x), g):
  match h:
    case Inl{e}:
      %Equal.sym(Nt.Fun, g, Se.Block.fun(x), e) : Form(all, x, F.Name.of(x), _)
      block.form(all, x)
    case Inr{Tuple{+t, Tuple{+bl, Tuple{+eb, e}}}}:
      %Equal.sym(Nt.Fun, g, Se.Fun.fast(x), e) : Form(all, x, F.Name.of(x), _)
      fast.form(all, x, t, bl, eb)

def name.if(z: Bool, +d: Fl.Block, +rest: Bls(), +f: Nt.Fn, +x: Fl.Block, +q: {Fl.Block.is_at(d, f) == z : Bool}, +e: {Fl.Block.find.if(z, d, _ => Fl.Block.find(rest, f)) == Some{x} : MB()}, more: {Fl.Block.find(rest, f) == Some{x} : MB()} -> {F.Name.of(x) == f : Nt.Fn}) -> {F.Name.of(x) == f : Nt.Fn}:
  match z:
    case True{}:
      %K.some.inj(Fl.Block, d, x, e) : {F.Name.of(_) == f : Nt.Fn}
      F.at.name(d, f, q)
    case False{}:
      more(e)

def name(bs: Bls(), +f: Nt.Fn, +x: Fl.Block, +e: {Fl.Block.find(bs, f) == Some{x} : MB()}) -> {F.Name.of(x) == f : Nt.Fn}:
  match bs:
    case Nil{}:
      K.none.some(Fl.Block, {F.Name.of(x) == f : Nt.Fn}, x, e)
    case Con{+d, +rest}:
      name.if(Fl.Block.is_at(d, f), d, rest, f, x, {==}, e, i => name(rest, f, x, i))

# Lists of homes
# --------------

def funs.app(ps: List<&2, Nt.Part>, +qs: List<&2, Nt.Part>) -> {Nt.Parts.funs(List.append(&2, Nt.Part, ps, qs)) == R.Cat(Nt.Parts.funs(ps), Nt.Parts.funs(qs)) : Funs()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Nt.Part{+h, +fs}, +rest}:
      %Equal.sym(Funs(), Nt.Parts.funs(List.append(&2, Nt.Part, rest, qs)), R.Cat(Nt.Parts.funs(rest), Nt.Parts.funs(qs)), funs.app(rest, qs)) : {R.Cat(fs, _) == R.Cat(R.Cat(fs, Nt.Parts.funs(rest)), Nt.Parts.funs(qs)) : Funs()}
      Equal.sym(Funs(), R.Cat(R.Cat(fs, Nt.Parts.funs(rest)), Nt.Parts.funs(qs)), R.Cat(fs, R.Cat(Nt.Parts.funs(rest), Nt.Parts.funs(qs))), K.app.assoc(Nt.Fun, fs, Nt.Parts.funs(rest), Nt.Parts.funs(qs)))

def base.are(ps: List<&2, Nt.Part>, +a: Funs(), +b: Funs(), +nm: G.Are(Vh.With(ps, a, b))) -> G.Are(Vh.With(Nil{}, a, b)):
  match ps:
    case Nil{}:
      nm
    case Con{Nt.Part{+h, +fs}, +rest}:
      base.are(rest, a, b, G.part.rest(h, fs, Vh.With(rest, a, b), nm))

# The names of a main
# -------------------

def Pre(~memory: Rt.Layout, +ss: Funs()) -> Funs():
  R.Cat(Rt.Runtime.funs.of(Sl.Layout.role(memory)), ss)

def Names(~memory: Rt.Layout, ~limits: Cfg.Limits, +st: Bls(), +ps: List<&2, Fs.Part>, +ns: Nm.Names) -> Data:
  Gc.And(G.Named(Pre(~memory, Se.Home.funs(~limits, st)), Nt.Home.rt{}, 0n), G.Are(Vh.With(Cr.Sites(~memory, ~limits, st, ps, ns), Cr.Sel(ps), [Cr.Hook.fun(~memory, ~limits, st)])))

def names.good(+r: Funs(), +rs: Funs(), +ss: Funs(), +gl: Funs(), +ps: List<&2, Nt.Part>, +ws: List<&2, Nt.Part>, +l: {R.Len(r) == 127n : Nat}, +same: V.T(R.are.same(r, rs)), +num: R.Numbers(gl, Ba.At(ss)), z: R.Good(R.Cat(r, ss), ps), gh: G.Grown(ps, ws)) -> Gc.And(G.Named(R.Cat(r, ss), Nt.Home.rt{}, 0n), G.Are(ws)):
  match z:
    case Tuple{+m, _}:
      (G.part.named(Nt.Home.rt{}, R.Cat(r, ss), ps, m), G.part.rest(Nt.Home.rt{}, R.New(rs, ss, gl), ws, L.fst(G.Are(R.Homes(R.New(rs, ss, gl), ws)), S.Sub(R.Whole(R.Cat(r, ss), ps), Ba.All(rs, ss, gl, ws)), Ba.names(r, rs, ss, gl, ps, ws, l, same, num, m, gh))))

def names(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: V.T(Lm.Layout.fits(Sl.Layout.role(memory))), +st: Bls(), +ps: List<&2, Fs.Part>, +ns: Nm.Names, +ok: V.T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +ap: V.T(Ck.Apart(Fs.Prog{st, ps}))) -> Names(~memory, ~limits, st, ps, ns):
  +ss = Se.Home.funs(~limits, st)
  +b = Ba.At(ss)
  +v = {Cu.End.value{} : Cu.End}
  +z = Sl.Layout.role(memory)
  +hs = Cr.Sites(~memory, ~limits, st, ps, ns)
  +h = Cr.Hook.fun(~memory, ~limits, st)
  names.good(Rt.Runtime.funs.of(z), Tm.Funs(b, memory), ss, Vm.Gl(b, memory, ns), Vh.Was(~limits, ps, v), Vh.With(hs, Cr.Sel(ps), [h]), {==}, Tm.same(b, memory), Vm.numbers(b, memory, ns),
    Vr.ordinary(~limits, z, fits, Fs.Prog{st, ps}, v, Ck.more(Fs.Prog{st, ps}, v, ok, ap)), Vh.grown(~limits, hs, ps, v, h, {==}, Mh.grown(~limits, ps, 0n, b, Vm.Size(b, ns), ns)))

# A block of a home, or a cut
# ---------------------------

# the function is in the main src, given that its homes have it
def Goes(~memory: Rt.Layout, +qs: List<&2, Nt.Part>, +src: Rup.Source) -> Type:
  @+f: Nt.Fn -> @+g: Nt.Fun -> G.Away(f, Nt.Home.rt{}) -> Cr.Is(Nt.Parts.funs(qs), f, g) -> Cr.Is(Rf.Src.funs(~memory, src), f, g)

def Where(+gs: Funs(), +cuts: List<&2, Cu.Cut>, +f: Nt.Fn, +a: Nat, +n: Nat, +c: Nt.Ins, +b: Nat, +bs: Nat, +ns: Nm.Names) -> Data:
  Hp.Ex(Nt.Home, h => Hp.Ex(List<&2, Cu.Cut>, cs => Gc.And(Hs.Mid(cs, cuts), H.There(gs, f, a, n, c, h, b, bs, Ma.Cuts.waits(cs, ns)))))

def where.plain(+gs: Funs(), +cuts: List<&2, Cu.Cut>, +f: Nt.Fn, +a: Nat, +n: Nat, +c: Nt.Ins, +b: Nat, +bs: Nat, +ns: Nm.Names, e: Cr.Is(gs, f, Se.Fun.of(a, f, n, c))) -> Where(gs, cuts, f, a, n, c, b, bs, ns):
  (Nt.Home.rt{}, (Nil{}, ((Nil{}, (cuts, {==})), Inl{e})))

def Not.rt(+h: Nt.Home) -> Data:
  {Nt.Home.is_eq(h, Nt.Home.rt{}) == False{} : Bool}

def homes.go(~memory: Rt.Layout, +qs: List<&2, Nt.Part>, +src: Rup.Source, +cuts: List<&2, Cu.Cut>, +f: Nt.Fn, +isd: {Fn.is_def(f) == True{} : Bool}, h: Nt.Home, +cs: List<&2, Cu.Cut>, +mid: Hs.Mid(cs, cuts), +at: Hs.At(f, h), +a: Nat, +n: Nat, +c: Nt.Ins, +b: Nat, +bs: Nat, +ns: Nm.Names,
  t: H.There(Nt.Parts.funs(qs), f, a, n, c, h, b, bs, Ma.Cuts.waits(cs, ns)), go: Goes(~memory, qs, src), go2: Goes(~memory, qs, src)) -> Where(Rf.Src.funs(~memory, src), cuts, f, a, n, c, b, bs, ns):
  match h at t:
    case Nt.Home.rt{} Tuple{+j, e} _:
      K.ff(Where(Rf.Src.funs(~memory, src), cuts, f, a, n, c, b, bs, ns), (%e : {Fn.is_def(_) == True{} : Bool}; isd))
    case Nt.Home.def{+s2, +k2} +at Inl{e}:
      (Nt.Home.def{s2, k2}, (cs, (mid, Inl{go(f)(Se.Fun.of(a, f, n, c))(Hs.away.at(f, Nt.Home.rt{}, Nt.Home.def{s2, k2}, at, {==}))(e)})))
    case Nt.Home.def{+s2, +k2} +at Inr{Tuple{+a0, Tuple{+v, Tuple{ea, Tuple{e, d}}}}}:
      +k = Nt.Home.fn(Nt.Home.def{s2, k2}, v)
      (Nt.Home.def{s2, k2}, (cs, (mid, Inr{(a0, (v, (ea, (go(f)(Nt.Fun{f, n, Mk.First(a0, f, n, k, c)})(Hs.away.at(f, Nt.Home.rt{}, Nt.Home.def{s2, k2}, at, {==}))(e), go2(k)(Nt.Fun{k, n, Ma.Site.ins(c, b, bs, Ma.Cuts.waits(cs, ns), n, Nil{})})({==})(d)))))})))

def goes(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: V.T(Lm.Layout.fits(Sl.Layout.role(memory))), +src: Rup.Source, +st: Bls(), +ps: List<&2, Fs.Part>, +ok: V.T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +e: {Ma.Prog.main(~memory, ~limits, ~Tu.pays(), Fs.Prog{st, ps}) == Some{src} : Maybe<&2, Rup.Source>}) -> Goes(~memory, Vh.With(Cr.Sites(~memory, ~limits, st, ps, Nm.Prog.names(Fs.Prog{st, ps})), Cr.Sel(ps), [Cr.Hook.fun(~memory, ~limits, st)]), src):
  +f => +g => away => i => Cr.main.homed(~memory, ~limits, fits, src, st, ps, ok, e, f, g, away, +nm => i)

def res.go(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: V.T(Lm.Layout.fits(Sl.Layout.role(memory))), +src: Rup.Source, +st: Bls(), +ps: List<&2, Fs.Part>, +ok: V.T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +e: {Ma.Prog.main(~memory, ~limits, ~Tu.pays(), Fs.Prog{st, ps}) == Some{src} : Maybe<&2, Rup.Source>}, +f: Nt.Fn, +isd: {Fn.is_def(f) == True{} : Bool}, +a: Nat, +n: Nat, +c: Nt.Ins,
  r: Hs.Res(Cu.Parts.cuts(ps, 0n, Cu.End.value{}), Vh.With(Cr.Sites(~memory, ~limits, st, ps, Nm.Prog.names(Fs.Prog{st, ps})), Cr.Sel(ps), [Cr.Hook.fun(~memory, ~limits, st)]), f, a, n, c, Ba.At(Se.Home.funs(~limits, st)), Vm.Size(Ba.At(Se.Home.funs(~limits, st)), Nm.Prog.names(Fs.Prog{st, ps})), Nm.Prog.names(Fs.Prog{st, ps}))) -> Where(Rf.Src.funs(~memory, src), Cu.Parts.cuts(ps, 0n, Cu.End.value{}), f, a, n, c, Ba.At(Se.Home.funs(~limits, st)), Vm.Size(Ba.At(Se.Home.funs(~limits, st)), Nm.Prog.names(Fs.Prog{st, ps})), Nm.Prog.names(Fs.Prog{st, ps})):
  match r:
    case Tuple{+h, Tuple{+cs, Tuple{+mid, Tuple{_, Tuple{+at, t}}}}}:
      +ns = Nm.Prog.names(Fs.Prog{st, ps})
      +b = Ba.At(Se.Home.funs(~limits, st))
      homes.go(~memory, Vh.With(Cr.Sites(~memory, ~limits, st, ps, Nm.Prog.names(Fs.Prog{st, ps})), Cr.Sel(ps), [Cr.Hook.fun(~memory, ~limits, st)]), src, Cu.Parts.cuts(ps, 0n, Cu.End.value{}), f, isd, h, cs, mid, at, a, n, c, b, Vm.Size(b, ns), ns, t, goes(~memory, ~limits, fits, src, st, ps, ok, e), goes(~memory, ~limits, fits, src, st, ps, ok, e))

def cut.at(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: V.T(Lm.Layout.fits(Sl.Layout.role(memory))), +src: Rup.Source, +st: Bls(), +ps: List<&2, Fs.Part>, +ok: V.T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +e: {Ma.Prog.main(~memory, ~limits, ~Tu.pays(), Fs.Prog{st, ps}) == Some{src} : Maybe<&2, Rup.Source>}, +f: Nt.Fn, +a: Nat, +n: Nat, +c: Nt.Ins, at: Hs.At(f, Cu.Home.cuts()), +i: Cr.Is(Cr.Sel(ps), f, Se.Fun.of(a, f, n, c))) -> Cr.Is(Rf.Src.funs(~memory, src), f, Se.Fun.of(a, f, n, c)):
  (+k, +q) = at
  %Equal.sym(Nt.Fn, f, Nt.Home.fn(Cu.Home.cuts(), k), q) : Cr.Is(Rf.Src.funs(~memory, src), _, Se.Fun.of(a, f, n, c))
  Cr.main.funs(~memory, ~limits, fits, src, st, ps, ok, e, k, Se.Fun.of(a, f, n, c), (%q : Cr.Is(Cr.Sel(ps), _, Se.Fun.of(a, f, n, c)); i))

def hook.none(+f: Nt.Fn, +no: {Nt.Fn.is_eq(Cu.Hook.fn(), f) == False{} : Bool}) -> {Nt.Fun.find(Se.Blocks.sel([Vh.Hook.block(Cu.End.value{})]), f) == None{} : Maybe<&2, Nt.Fun>}:
  %Equal.sym(Bool, Nt.Fn.is_eq(Cu.Hook.fn(), f), False{}, no) : {Nt.Fun.find.if(_, Se.Block.fun(Vh.Hook.block(Cu.End.value{})), _ => None{}) == None{} : Maybe<&2, Nt.Fun>}
  {==}

def own.if(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: V.T(Lm.Layout.fits(Sl.Layout.role(memory))), +src: Rup.Source, +st: Bls(), +ps: List<&2, Fs.Part>, +ok: V.T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +e: {Ma.Prog.main(~memory, ~limits, ~Tu.pays(), Fs.Prog{st, ps}) == Some{src} : Maybe<&2, Rup.Source>}, z: Maybe<&2, Nt.Fun>, +f: Nt.Fn, +no: {Nt.Fn.is_eq(Cu.Hook.fn(), f) == False{} : Bool}, +a: Nat, +n: Nat, +c: Nt.Ins, +nm: G.Are(Vh.With(Cr.Sites(~memory, ~limits, st, ps, Nm.Prog.names(Fs.Prog{st, ps})), Cr.Sel(ps), [Cr.Hook.fun(~memory, ~limits, st)])), +q: {Nt.Fun.find(Cr.Sel(ps), f) == z : Maybe<&2, Nt.Fun>},
  +i: {Maybe.or(&2, Nt.Fun, z, Nt.Fun.find(R.Cat(Se.Blocks.sel([Vh.Hook.block(Cu.End.value{})]), Nil{}), f)) == Some{Se.Fun.of(a, f, n, c)} : Maybe<&2, Nt.Fun>}) -> Where(Rf.Src.funs(~memory, src), Cu.Parts.cuts(ps, 0n, Cu.End.value{}), f, a, n, c, Ba.At(Se.Home.funs(~limits, st)), Vm.Size(Ba.At(Se.Home.funs(~limits, st)), Nm.Prog.names(Fs.Prog{st, ps})), Nm.Prog.names(Fs.Prog{st, ps})):
  match z:
    case Some{+g}:
      +hk = Cr.Hook.fun(~memory, ~limits, st)
      +ns = Nm.Prog.names(Fs.Prog{st, ps})
      +b = Ba.At(Se.Home.funs(~limits, st))
      +y = {Equal.trans(Maybe<&2, Nt.Fun>, Nt.Fun.find(Cr.Sel(ps), f), Some{g}, Some{Se.Fun.of(a, f, n, c)}, q, i) : Cr.Is(Cr.Sel(ps), f, Se.Fun.of(a, f, n, c))}
      where.plain(Rf.Src.funs(~memory, src), Cu.Parts.cuts(ps, 0n, Cu.End.value{}), f, a, n, c, b, Vm.Size(b, ns), ns, cut.at(~memory, ~limits, fits, src, st, ps, ok, e, f, a, n, c, Hs.name(Cr.Sel(ps), f, Se.Fun.of(a, f, n, c), Cu.Home.cuts(), 0n, G.part.named(Cu.Home.cuts(), Cr.Sel(ps), [Nt.Part{Cu.Home.hook(), [hk]}], base.are(Cr.Sites(~memory, ~limits, st, ps, ns), Cr.Sel(ps), [hk], nm)), y), y))
    case None{}:
      K.none.some(Nt.Fun, Where(Rf.Src.funs(~memory, src), Cu.Parts.cuts(ps, 0n, Cu.End.value{}), f, a, n, c, Ba.At(Se.Home.funs(~limits, st)), Vm.Size(Ba.At(Se.Home.funs(~limits, st)), Nm.Prog.names(Fs.Prog{st, ps})), Nm.Prog.names(Fs.Prog{st, ps})), Se.Fun.of(a, f, n, c), (%hook.none(f, no) : {_ == Some{Se.Fun.of(a, f, n, c)} : Maybe<&2, Nt.Fun>}; (%K.app.nil(Nt.Fun, Se.Blocks.sel([Vh.Hook.block(Cu.End.value{})])) : {Nt.Fun.find(_, f) == Some{Se.Fun.of(a, f, n, c)} : Maybe<&2, Nt.Fun>}; i)))

def home.if(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: V.T(Lm.Layout.fits(Sl.Layout.role(memory))), +src: Rup.Source, +st: Bls(), +ps: List<&2, Fs.Part>, +ok: V.T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +e: {Ma.Prog.main(~memory, ~limits, ~Tu.pays(), Fs.Prog{st, ps}) == Some{src} : Maybe<&2, Rup.Source>}, z: Maybe<&2, Nt.Fun>, +f: Nt.Fn, +isd: {Fn.is_def(f) == True{} : Bool}, +no: {Nt.Fn.is_eq(Cu.Hook.fn(), f) == False{} : Bool}, +a: Nat, +n: Nat, +c: Nt.Ins, +lim: H.No.lim(c), +nm: G.Are(Vh.With(Cr.Sites(~memory, ~limits, st, ps, Nm.Prog.names(Fs.Prog{st, ps})), Cr.Sel(ps), [Cr.Hook.fun(~memory, ~limits, st)])), +q: {Nt.Fun.find(Nt.Parts.funs(Cu.Parts.funs(~limits, ps)), f) == z : Maybe<&2, Nt.Fun>},
  +i: {Maybe.or(&2, Nt.Fun, z, Nt.Fun.find(Nt.Parts.funs(Raw.Parts.sel(Ck.Own(Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, Cu.End.value{})), [Vh.Hook.block(Cu.End.value{})]))), f)) == Some{Se.Fun.of(a, f, n, c)} : Maybe<&2, Nt.Fun>}) -> Where(Rf.Src.funs(~memory, src), Cu.Parts.cuts(ps, 0n, Cu.End.value{}), f, a, n, c, Ba.At(Se.Home.funs(~limits, st)), Vm.Size(Ba.At(Se.Home.funs(~limits, st)), Nm.Prog.names(Fs.Prog{st, ps})), Nm.Prog.names(Fs.Prog{st, ps})):
  match z:
    case Some{+g}:
      +ns = Nm.Prog.names(Fs.Prog{st, ps})
      +b = Ba.At(Se.Home.funs(~limits, st))
      res.go(~memory, ~limits, fits, src, st, ps, ok, e, f, isd, a, n, c, Hs.homes(~limits, ps, 0n, Cr.Sel(ps), [Cr.Hook.fun(~memory, ~limits, st)], f, a, n, c, b, Vm.Size(b, ns), ns, lim, nm, Equal.trans(Maybe<&2, Nt.Fun>, Nt.Fun.find(Nt.Parts.funs(Cu.Parts.funs(~limits, ps)), f), Some{g}, Some{Se.Fun.of(a, f, n, c)}, q, i)))
    case None{}:
      +hk = Se.Blocks.sel([Vh.Hook.block(Cu.End.value{})])
      own.if(~memory, ~limits, fits, src, st, ps, ok, e, Nt.Fun.find(Cr.Sel(ps), f), f, no, a, n, c, nm, {==}, (%F.fun.app(Cr.Sel(ps), R.Cat(hk, Nil{}), f) : {_ == Some{Se.Fun.of(a, f, n, c)} : Maybe<&2, Nt.Fun>}; i))

# the function in the homes
def isd.homes(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: V.T(Lm.Layout.fits(Sl.Layout.role(memory))), +src: Rup.Source, +st: Bls(), +ps: List<&2, Fs.Part>, +ok: V.T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +e: {Ma.Prog.main(~memory, ~limits, ~Tu.pays(), Fs.Prog{st, ps}) == Some{src} : Maybe<&2, Rup.Source>}, +f: Nt.Fn, +isd: {Fn.is_def(f) == True{} : Bool}, +no: {Nt.Fn.is_eq(Cu.Hook.fn(), f) == False{} : Bool}, +a: Nat, +n: Nat, +c: Nt.Ins, +lim: H.No.lim(c), +nm: G.Are(Vh.With(Cr.Sites(~memory, ~limits, st, ps, Nm.Prog.names(Fs.Prog{st, ps})), Cr.Sel(ps), [Cr.Hook.fun(~memory, ~limits, st)])), +i: Cr.Is(Nt.Parts.funs(Raw.Parts.sel(Rf.Homes(~limits, ps, Cu.End.value{}))), f, Se.Fun.of(a, f, n, c))) -> Where(Rf.Src.funs(~memory, src), Cu.Parts.cuts(ps, 0n, Cu.End.value{}), f, a, n, c, Ba.At(Se.Home.funs(~limits, st)), Vm.Size(Ba.At(Se.Home.funs(~limits, st)), Nm.Prog.names(Fs.Prog{st, ps})), Nm.Prog.names(Fs.Prog{st, ps})):
  +own = {Ck.Own(Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, Cu.End.value{})), [Vh.Hook.block(Cu.End.value{})]) : List<&2, Fs.Part>}
  +A = Cu.Parts.funs(~limits, ps)
  +B = Raw.Parts.sel(own)
  home.if(~memory, ~limits, fits, src, st, ps, ok, e, Nt.Fun.find(Nt.Parts.funs(A), f), f, isd, no, a, n, c, lim, nm, {==},
    (%F.fun.app(Nt.Parts.funs(A), Nt.Parts.funs(B), f) : {_ == Some{Se.Fun.of(a, f, n, c)} : Maybe<&2, Nt.Fun>};
      %funs.app(A, B) : {Nt.Fun.find(_, f) == Some{Se.Fun.of(a, f, n, c)} : Maybe<&2, Nt.Fun>};
      Equal.trans(Maybe<&2, Nt.Fun>, Nt.Fun.find(Nt.Parts.funs(List.append(&2, Nt.Part, A, B)), f), Nt.Fun.find(Nt.Parts.funs(Raw.Parts.sel(Rf.Homes(~limits, ps, Cu.End.value{}))), f), Some{Se.Fun.of(a, f, n, c)}, Rd.homes.same(~limits, ps, B, own, f, {==}), i)))

def front(+xs: Funs(), +ys: Funs(), +f: Nt.Fn, +g: Nt.Fun, +no: {Nt.Fun.find(xs, f) == None{} : Maybe<&2, Nt.Fun>}, i: Cr.Is(R.Cat(xs, ys), f, g)) -> Cr.Is(ys, f, g):
  %no : {Maybe.or(&2, Nt.Fun, _, Nt.Fun.find(ys, f)) == Some{g} : Maybe<&2, Nt.Fun>}
  %F.fun.app(xs, ys, f) : {_ == Some{g} : Maybe<&2, Nt.Fun>}
  i

def away.def(f: Nt.Fn, d: {Fn.is_def(f) == True{} : Bool}) -> G.Away(f, Nt.Home.rt{}):
  match f:
    case Nt.Fn.def{_, _, _}:
      {==}
    case Nt.Fn.rt{+i}:
      K.ff(G.Away(Nt.Fn.rt{i}, Nt.Home.rt{}), d)

# FACT: whatever has the form of a function of x
def Shape(+all: Bls(), +r: Maybe<&2, Nt.Fun>, +f: Nt.Fn, +x: Fl.Block) -> Data:
  Hp.Ex(Nat, a => Hp.Ex(Nat, n => Hp.Ex(Nt.Ins, c => Gc.And(Coded(all, x, a, n, c), Gc.And(H.No.lim(c), {r == Some{Se.Fun.of(a, f, n, c)} : Maybe<&2, Nt.Fun>})))))

def shape.of(+all: Bls(), +r: Maybe<&2, Nt.Fun>, +f: Nt.Fn, +x: Fl.Block, +g: Nt.Fun, +i: {r == Some{g} : Maybe<&2, Nt.Fun>}, z: Form(all, x, f, g)) -> Shape(all, r, f, x):
  match z:
    case Tuple{+a, Tuple{+n, Tuple{+c, Tuple{+q, Tuple{lim, kd}}}}}:
      (a, (n, (c, (kd, (lim, (%q : {r == Some{_} : Maybe<&2, Nt.Fun>}; i))))))

def shape(+all: Bls(), +r: Maybe<&2, Nt.Fun>, +f: Nt.Fn, +x: Fl.Block, +g: {Fl.Block.find(all, f) == Some{x} : MB()}, got: Fd.Got(all, r, x)) -> Shape(all, r, f, x):
  match got:
    case Tuple{+u, Tuple{+i, of}}:
      shape.of(all, r, f, x, u, i, (%name(all, f, x, g) : Form(all, x, _, u); form(all, x, u, of)))

def Out(~memory: Rt.Layout, ~limits: Cfg.Limits, +src: Rup.Source, +st: Bls(), +ps: List<&2, Fs.Part>, +f: Nt.Fn, +x: Fl.Block) -> Data:
  Main.has(~memory, ~limits, Fs.Prog{st, ps}, src, f, x)

def isd.of(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: V.T(Lm.Layout.fits(Sl.Layout.role(memory))), +src: Rup.Source, +st: Bls(), +ps: List<&2, Fs.Part>, +ok: V.T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +e: {Ma.Prog.main(~memory, ~limits, ~Tu.pays(), Fs.Prog{st, ps}) == Some{src} : Maybe<&2, Rup.Source>}, +f: Nt.Fn, +isd: {Fn.is_def(f) == True{} : Bool}, +no: {Nt.Fn.is_eq(Cu.Hook.fn(), f) == False{} : Bool}, +x: Fl.Block, nm: Names(~memory, ~limits, st, ps, Nm.Prog.names(Fs.Prog{st, ps})),
  h: Shape(Fs.Prog.blocks(Rf.Flow(~limits, Fs.Prog{st, ps}, Cu.End.value{})), Nt.Fun.find(R.Cat(Pre(~memory, Se.Home.funs(~limits, st)), Nt.Parts.funs(Raw.Parts.sel(Rf.Homes(~limits, ps, Cu.End.value{})))), f), f, x)) -> Out(~memory, ~limits, src, st, ps, f, x):
  match nm h:
    case Tuple{+n1, +n2} Tuple{+a, Tuple{+n, Tuple{+c, Tuple{of, Tuple{+lim, +i}}}}}:
      +pre = Pre(~memory, Se.Home.funs(~limits, st))
      (a, (n, (c, (of, isd.homes(~memory, ~limits, fits, src, st, ps, ok, e, f, isd, no, a, n, c, lim, n2, front(pre, Nt.Parts.funs(Raw.Parts.sel(Rf.Homes(~limits, ps, Cu.End.value{}))), f, Se.Fun.of(a, f, n, c), Hs.none(pre, f, Nt.Home.rt{}, 0n, n1, away.def(f, isd)), i))))))

# A function with a number
# ------------------------

def main.in(+b: Nat, +y: Rt.Layout) -> F.All.in(F.Prog.rt(), Tm.Funs(b, y)):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))

def main.none.of(+j: Nat, +b: Nat, +y: Rt.Layout) -> {Nt.Fun.find(Tm.Funs(b, y), Nt.Fn.rt{Nat.add(Nu.n127(), j)}) == None{} : Maybe<&2, Nt.Fun>}:
  {==}

def main.none(f: Nt.Fn, +b: Nat, +y: Rt.Layout, h: F.T(F.Fn.is_own(f))) -> {Nt.Fun.find(Tm.Funs(b, y), f) == None{} : Maybe<&2, Nt.Fun>}:
  match f:
    case Nt.Fn.def{_, _, _}:
      {==}
    case Nt.Fn.rt{+u}:
      %K.le.sub(Nu.n127(), u, h) : {Nt.Fun.find(Tm.Funs(b, y), Nt.Fn.rt{_}) == None{} : Maybe<&2, Nt.Fun>}
      main.none.of(Nat.sub(u, Nu.n127()), b, y)

def rt.of(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: V.T(Lm.Layout.fits(Sl.Layout.role(memory))), +src: Rup.Source, +st: Bls(), +ps: List<&2, Fs.Part>, +ok: V.T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +e: {Ma.Prog.main(~memory, ~limits, ~Tu.pays(), Fs.Prog{st, ps}) == Some{src} : Maybe<&2, Rup.Source>}, +f: Nt.Fn, +x: Fl.Block, h: Shape(Fs.Prog.blocks(Rf.Flow(~limits, Fs.Prog{st, ps}, Cu.End.value{})), Nt.Fun.find(Rf.Src.funs(~memory, Vm.Source(~memory, ~limits, Se.Home.funs(~limits, st), ps, Ba.At(Se.Home.funs(~limits, st)), Nm.Prog.names(Fs.Prog{st, ps}))), f), f, x)) -> Out(~memory, ~limits, src, st, ps, f, x):
  match h:
    case Tuple{+a, Tuple{+n, Tuple{+c, Tuple{of, Tuple{_, +i}}}}}:
      +ns = Nm.Prog.names(Fs.Prog{st, ps})
      +b = Ba.At(Se.Home.funs(~limits, st))
      (a, (n, (c, (of, where.plain(Rf.Src.funs(~memory, src), Cu.Parts.cuts(ps, 0n, Cu.End.value{}), f, a, n, c, b, Vm.Size(b, ns), ns, Cr.main.with(~memory, ~limits, st, ps, ns, Cu.Parts.are_apart(ps) && Nm.Names.are_few(ns), src, f, Se.Fun.of(a, f, n, c), i, e))))))

def at(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: V.T(Lm.Layout.fits(Sl.Layout.role(memory))), +src: Rup.Source, +st: Bls(), +ps: List<&2, Fs.Part>, +ok: V.T(Fs.Prog.is_ok(Fs.Prog{st, ps})), +e: {Ma.Prog.main(~memory, ~limits, ~Tu.pays(), Fs.Prog{st, ps}) == Some{src} : Maybe<&2, Rup.Source>}, f: Nt.Fn, +no: {Nt.Fn.is_eq(Cu.Hook.fn(), f) == False{} : Bool}, +x: Fl.Block, +a: F.T(Fs.Blocks.are_of(Se.Home.blocks(~limits, st), Nt.Home.rt{}, Fs.Prog.start())), +n: F.T(Fs.Parts.are_named(Rf.Homes(~limits, ps, Cu.End.value{}))),
  +g: {Fl.Block.find(Fs.Prog.blocks(Rf.Flow(~limits, Fs.Prog{st, ps}, Cu.End.value{})), f) == Some{x} : MB()}) -> Out(~memory, ~limits, src, st, ps, f, x):
  match f:
    case Nt.Fn.def{+s, +k, +i}:
      +f0 = {Nt.Fn.def{s, k, i} : Nt.Fn}
      +s2 = Se.Home.blocks(~limits, st)
      +p2 = Rf.Homes(~limits, ps, Cu.End.value{})
      +ns = Nm.Prog.names(Fs.Prog{st, ps})
      isd.of(~memory, ~limits, fits, src, st, ps, ok, e, f0, {==}, no, x, names(~memory, ~limits, fits, st, ps, ns, ok, Vr.main.apart(~memory, ~limits, Fs.Prog{st, ps}, src, e)),
        shape(Fs.Prog.blocks(Rf.Flow(~limits, Fs.Prog{st, ps}, Cu.End.value{})), Nt.Fun.find(R.Cat(Pre(~memory, Se.Home.funs(~limits, st)), Nt.Parts.funs(Raw.Parts.sel(p2))), f0), f0, x, g, Fd.found.whole(Sl.Layout.role(memory), s2, p2, (a, n), f0, x, g)))
    case Nt.Fn.rt{+i}:
      +f0 = {Nt.Fn.rt{i} : Nt.Fn}
      +s2 = Se.Home.blocks(~limits, st)
      +p2 = Rf.Homes(~limits, ps, Cu.End.value{})
      +ns = Nm.Prog.names(Fs.Prog{st, ps})
      +ss = Se.Home.funs(~limits, st)
      +b = Ba.At(ss)
      +all = Fs.Prog.blocks(Rf.Flow(~limits, Fs.Prog{st, ps}, Cu.End.value{}))
      rt.of(~memory, ~limits, fits, src, st, ps, ok, e, f0, x, shape(all, Nt.Fun.find(Rf.Src.funs(~memory, Vm.Source(~memory, ~limits, ss, ps, b, ns)), f0), f0, x, g,
        Rd.got.rt(all, Tm.Funs(b, memory), ss, Vm.Gl(b, memory, ns), Nt.Parts.funs(Raw.Parts.sel(p2)), Nt.Parts.funs(Vm.Hs(~limits, ps, b, memory, ns)), f0, x, Rd.homes.none(p2, f0, Rh.parts.none(p2, i, n)),
          Fd.found.gen(Tm.Funs(b, memory), main.in(b, memory), +u => +h => main.none(u, b, memory, h), s2, p2, a, n, f0, x, g))))

# FACT there
def there(~memory: Rt.Layout, ~limits: Cfg.Limits, +fits: V.T(Lm.Layout.fits(Sl.Layout.role(memory))), +src: Rup.Source, q: Fs.Prog, +ok: V.T(Fs.Prog.is_ok(q)), +e: {Ma.Prog.main(~memory, ~limits, ~Tu.pays(), q) == Some{src} : Maybe<&2, Rup.Source>},
  +f: Nt.Fn, +no: {Nt.Fn.is_eq(Cu.Hook.fn(), f) == False{} : Bool}, +x: Fl.Block, +g: {Fl.Block.find(Fs.Prog.blocks(Rf.Flow(~limits, q, Cu.End.value{})), f) == Some{x} : MB()}) -> Main.has(~memory, ~limits, q, src, f, x):
  match q:
    case Fs.Prog{+st, +ps}:
      +s2 = Se.Home.blocks(~limits, st)
      +p2 = Rf.Homes(~limits, ps, Cu.End.value{})
      +fl = {Rf.flow(~limits, Fs.Prog{st, ps}, Cu.End.value{}, ok, Vr.main.apart(~memory, ~limits, Fs.Prog{st, ps}, src, e)) : V.T(Fs.Prog.is_ok(Rf.Flow(~limits, Fs.Prog{st, ps}, Cu.End.value{})))}
      at(~memory, ~limits, fits, src, st, ps, ok, e, f, no, x, Jb.ok.start(s2, p2, J.Raw(Fs.Prog{s2, p2}), fl), Jb.ok.parts(s2, p2, J.Raw(Fs.Prog{s2, p2}), fl), g)

# with the numbers of the targets, so that the solver sees them
def wasm(+src: Rup.Source, +q: Fs.Prog, +ok: V.T(Fs.Prog.is_ok(q)), +e: {Ma.Prog.main(~Tune.layout(), ~Tune.limits(), ~Tu.pays(), q) == Some{src} : Maybe<&2, Rup.Source>}, +f: Nt.Fn, +no: {Nt.Fn.is_eq(Cu.Hook.fn(), f) == False{} : Bool}, +x: Fl.Block,
  +g: {Fl.Block.find(Fs.Prog.blocks(Rf.Flow(~Tune.limits(), q, Cu.End.value{})), f) == Some{x} : MB()}) -> Main.has(~Tune.layout(), ~Tune.limits(), q, src, f, x):
  there(~Tune.layout(), ~Tune.limits(), Bg.fits.at(~Tune.layout(), Tune.layout(), {==}, Lf.wasm()), src, q, ok, e, f, no, x, g)

def spirv(+src: Rup.Source, +q: Fs.Prog, +ok: V.T(Fs.Prog.is_ok(q)), +e: {Ma.Prog.main(~Stu.layout(), ~Stu.limits(), ~Tu.pays(), q) == Some{src} : Maybe<&2, Rup.Source>}, +f: Nt.Fn, +no: {Nt.Fn.is_eq(Cu.Hook.fn(), f) == False{} : Bool}, +x: Fl.Block,
  +g: {Fl.Block.find(Fs.Prog.blocks(Rf.Flow(~Stu.limits(), q, Cu.End.value{})), f) == Some{x} : MB()}) -> Main.has(~Stu.layout(), ~Stu.limits(), q, src, f, x):
  there(~Stu.layout(), ~Stu.limits(), Bg.fits.at(~Stu.layout(), Stu.layout(), {==}, Lf.spirv()), src, q, ok, e, f, no, x, g)
