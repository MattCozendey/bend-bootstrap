# The two roles of a program are ones that the laws are about
# ===========================================================
#
# FACT main, worker: when a program p has a main, or a helper, the Role of state.bend that belongs to it has blocks and a layout as the laws
# of Select ask for (Ss.Fix.fine), and its functions have those of the runtime that a block uses (Hv.Fine).
# FACT stubs: a run that is not wrong in the blocks without the stubs is the same with them.
# FACT hook, join, cuts: where the blocks of the role are. q, max: what is known of the memory; they are free.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/find.bend as Fi
import ../../../../Compiler/Select/proofs/join_blocks.bend as Jb
import ../../../../Compiler/Select/proofs/join_spec.bend as J
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Runtime/proofs/gc_layout.bend as Gl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../Pair/tuning.bend as Tu
import ../../../Wasm/tuning.bend as Tune
import ../cut.bend as Cu
import ../main.bend as Ma
import ../names.bend as Nm
import ../slots.bend as Sl2
import ../worker.bend as Wo
import ./any/fine.bend as Hv
import ./closed.bend as Cl
import ./cut_ok.bend as Ck
import ./home_found.bend as Hf
import ./more_run.bend as M
import ./state.bend as St
import ./stubs.bend as Sb
import ./unjoined.bend as Un
import ./valid_base.bend as Ba
import ./valid_hook.bend as H
import ./valid_main.bend as Vm
import ./valid_main_rt.bend as Tm
import ./valid_role.bend as R
import ./valid_roles.bend as Vr
import ./valid_work.bend as Vw
import ./valid_work_rt.bend as Tw

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def Bls() -> Data:
  List<&2, Fl.Block>

def Pts() -> Data:
  List<&2, Fs.Part>

def Cuts() -> Data:
  List<&2, Cu.Cut>

def Bl() -> Data:
  Maybe<&2, Fl.Block>

# The roles
# ---------

# the homes of the role in Flow: those that Select compiled, the cuts and the hook
def Homes(~limits: Cfg.Limits, +ps: Pts(), +e: Cu.End) -> Pts():
  List.append(&2, Fs.Part, J.Parts.join(~limits, ps), Ck.Own(Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, e)), [H.Hook.block(e)]))

# the program of a role in Flow, without stubs
def Flow(~limits: Cfg.Limits, p: Fs.Prog, +e: Cu.End) -> Fs.Prog:
  match p:
    case Fs.Prog{+st, +ps}:
      Fs.Prog{Sl.Home.blocks(~limits, st), Homes(~limits, ps, e)}

def Prog.stubbed(p: Fs.Prog) -> Fs.Prog:
  match p:
    case Fs.Prog{+st, +ps}:
      Sb.Stubbed(st, ps)

def Fix.of(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, p: Fs.Prog) -> Ss.Fix:
  match p:
    case Fs.Prog{st, ps}:
      Ss.Fix{y, q, max, st, ps}

def Fix.blocks(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, p: Fs.Prog) -> {Ss.Fix.bs(Fix.of(y, q, max, p)) == Fs.Prog.blocks(p) : Bls()}:
  match p:
    case Fs.Prog{+st, +ps}:
      {==}

# the number of the first function of a role, as Prog.main and Prog.worker have it
def First(~limits: Cfg.Limits, p: Fs.Prog) -> Nat:
  match p:
    case Fs.Prog{+st, _}:
      Ba.At(Sl.Home.funs(~limits, st))

def Prog.cuts(p: Fs.Prog, +e: Cu.End) -> Cuts():
  match p:
    case Fs.Prog{_, ps}:
      Cu.Parts.cuts(ps, 0n, e)

def Program.funs(p: Nt.Program) -> Cl.Funs():
  match p:
    case Nt.Program{ps, _, _, _, _}:
      Nt.Parts.funs(ps)

# all functions of the role
def Src.funs(~memory: Rt.Layout, src: Rup.Source) -> Cl.Funs():
  Program.funs(Rup.Source.program(~memory, src))

# the main of p. src: what Prog.main gives
def Main.role(~memory: Rt.Layout, ~limits: Cfg.Limits, +p: Fs.Prog, src: Rup.Source, +q: Gc.Lim, +max: Nat) -> St.Role:
  St.Role{Fix.of(Sl2.Layout.role(memory), q, max, Prog.stubbed(Flow(~limits, p, Cu.End.value{}))), Src.funs(~memory, src), First(~limits, p), Sl2.Slots.of(memory), Prog.cuts(p, Cu.End.value{}), p}

# its helper. No frame of a join is ever in it, so it needs no stubs
def Work.role(~memory: Rt.Layout, ~limits: Cfg.Limits, +p: Fs.Prog, src: Rup.Source, +q: Gc.Lim, +max: Nat) -> St.Role:
  St.Role{Fix.of(Sl2.Layout.role(memory), q, max, Flow(~limits, p, Cu.End.call{})), Src.funs(~memory, src), First(~limits, p), Sl2.Slots.of(memory), Prog.cuts(p, Cu.End.call{}), p}

# what the proofs ask of a role
def Role.fine(r: St.Role) -> Data:
  match r:
    case St.Role{+x, +gs, _, _, _, _}:
      K.P2(Ss.Fix.fine(x), Hv.Fine(gs))

# The blocks
# ----------

def flow.with(~limits: Cfg.Limits, +st: Bls(), +ps: Pts(), +e: Cu.End, ok: T(Fs.Prog.is_ok(H.Prog.more(Fs.Prog{st, ps}, e)))) -> T(Fs.Prog.is_ok(Flow(~limits, Fs.Prog{st, ps}, e))):
  Un.ok(~limits, st, ps, Ck.Own(Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, e)), [H.Hook.block(e)]), ok)

# FACT: the program of a role in Flow is well formed
def flow(~limits: Cfg.Limits, p: Fs.Prog, +e: Cu.End, +ok: T(Fs.Prog.is_ok(p)), +a: T(Ck.Apart(p))) -> T(Fs.Prog.is_ok(Flow(~limits, p, e))):
  match p:
    case Fs.Prog{+st, +ps}:
      flow.with(~limits, st, ps, e, Ck.more(Fs.Prog{st, ps}, e, ok, a))

def stubbed(p: Fs.Prog, ok: T(Fs.Prog.is_ok(p))) -> T(Fs.Prog.is_ok(Prog.stubbed(p))):
  match p ok:
    case Fs.Prog{+st, +ps} +ok:
      Sb.ok(st, ps, ok)

def fix.fine(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, p: Fs.Prog, ok: T(Fs.Prog.is_ok(p))) -> Ss.Fix.fine(Fix.of(y, q, max, p)):
  match p ok:
    case Fs.Prog{+st, +ps} +ok:
      +B = {J.Raw(Fs.Prog{st, ps}) : Bls()}
      (fine, ((Jb.ok.start(st, ps, B, ok), Jb.ok.parts(st, ps, B, ok)), Jb.ok.all(st, ps, B, ok)))

# The number of the join
# ----------------------

def walk.len(bs: Bls(), +h: Nt.Home, +all: Bls()) -> {R.Len(Sl.Funs.walk(bs, h, all)) == Sb.len(bs) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, R.Len(Sl.Funs.walk(rest, h, all)), Sb.len(rest), walk.len(rest, h, all))

def each.len(bs: Bls()) -> {R.Len(Sl.Blocks.each(bs)) == Sb.len(bs) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, R.Len(Sl.Blocks.each(rest)), Sb.len(rest), each.len(rest))

def if.len(b: Bool, +bs: Bls()) -> {R.Len(Sl.Funs.if(b, bs)) == Sb.len(bs) : Nat}:
  match b:
    case True{}:
      walk.len(bs, Sl.Blocks.home(bs), bs)
    case False{}:
      each.len(bs)

# FACT: the stubs start at the first function of the role
def first.st(~limits: Cfg.Limits, +st: Bls()) -> {Ba.At(Sl.Home.funs(~limits, st)) == Sb.Next(Sl.Home.blocks(~limits, st)) : Nat}:
  +bs = Sl.Home.blocks(~limits, st)
  %Equal.sym(Nat, R.Len(Sl.Blocks.sel(bs)), Sb.len(bs), if.len(Sl.Blocks.are_open(bs), bs)) : {Nat.add(127n, _) == Nat.add(Sb.len(bs), 127n) : Nat}
  K.add.comm(127n, Sb.len(bs))

# Where they are
# --------------

# those of the role
def Prog.has(p: Fs.Prog, +e: Cu.End, +B: Bls()) -> Data:
  K.P2(Hf.Founds(Cu.Cuts.blocks(Prog.cuts(p, e)), B), Hf.Founds([H.Hook.block(e)], B))

def has.of(+st: Bls(), +qs: Pts(), +cs: Bls(), +e: Cu.End, +ok: T(Fs.Prog.is_ok(Fs.Prog{st, List.append(&2, Fs.Part, qs, Ck.Own(cs, [H.Hook.block(e)]))}))) -> K.P2(Hf.Founds(cs, J.Raw(Fs.Prog{st, List.append(&2, Fs.Part, qs, Ck.Own(cs, [H.Hook.block(e)]))})), Hf.Founds([H.Hook.block(e)], J.Raw(Fs.Prog{st, List.append(&2, Fs.Part, qs, Ck.Own(cs, [H.Hook.block(e)]))}))):
  +own = {Ck.Own(cs, [H.Hook.block(e)]) : Pts()}
  +p = {Fs.Prog{st, List.append(&2, Fs.Part, qs, own)} : Fs.Prog}
  (Hf.home.found(p, ok, Cu.Home.cuts(), cs, Hf.among.r(qs, own, Cu.Home.cuts(), cs, Inl{({==}, {==})})),
    Hf.home.found(p, ok, Cu.Home.hook(), [H.Hook.block(e)], Hf.among.r(qs, own, Cu.Home.hook(), [H.Hook.block(e)], Inr{Inl{({==}, {==})}})))

# The join
# --------

def past.eq(v: Nat, +k: Nat) -> {Nat.is_eq(v, 1n+Nat.add(k, v)) == False{} : Bool}:
  match v:
    case 0n:
      {==}
    case 1n+(+p):
      %Equal.sym(Nat, Nat.add(k, 1n+p), 1n+Nat.add(k, p), K.add.succ(k, p)) : {Nat.is_eq(p, _) == False{} : Bool}
      past.eq(p, k)

def skip.at(b: Fl.Block, +v: Nat, +w: Nat, +n: T(Fl.Block.is_at(b, Nt.Fn.rt{v})), no: {Nat.is_eq(v, w) == False{} : Bool}) -> {Fl.Block.is_at(b, Nt.Fn.rt{w}) == False{} : Bool}:
  match b:
    case Fl.Block{+f, +y, +m, +c}:
      %Equal.sym(Nt.Fn, f, Nt.Fn.rt{v}, Fi.at.name(Fl.Block{f, y, m, c}, Nt.Fn.rt{v}, n)) : {Nt.Fn.is_eq(_, Nt.Fn.rt{w}) == False{} : Bool}
      no

def skip.if(t: Bool, +x: Fl.Block, +r: Bl(), +z: Bl(), e: {t == False{} : Bool}, h: {r == z : Bl()}) -> {Fl.Block.find.if(t, x, u => r) == z : Bl()}:
  match t:
    case True{}:
      K.ft({Fl.Block.find.if(True{}, x, u => r) == z : Bl()}, e)
    case False{}:
      h

def Join.block(+u: Nat) -> Fl.Block:
  St.Stub(Ma.Code.join(u), Fl.Way.frame{}, 2n)

def stubs.join(+u: Nat, +ds: Bls()) -> {Fl.Block.find(Sb.Cat(St.Stubs(u), ds), Nt.Fn.rt{Ma.Code.join(u)}) == Some{Join.block(u)} : Bl()}:
  +f = {Nt.Fn.rt{Ma.Code.join(u)} : Nt.Fn}
  +w = {Fl.Way.run{} : Fl.Way}
  +z = {Some{Join.block(u)} : Bl()}
  +l4 = {Con{Join.block(u), ds} : Bls()}
  +l3 = {Con{St.Stub(Nat.add(3n, u), w, 0n), l4} : Bls()}
  +l2 = {Con{St.Stub(Nat.add(2n, u), w, 0n), l3} : Bls()}
  +l1 = {Con{St.Stub(Nat.add(1n, u), w, 0n), l2} : Bls()}
  skip.if(Nat.is_eq(u, 4n+u), St.Stub(u, w, 0n), Fl.Block.find(l1, f), z, past.eq(u, 3n),
    skip.if(Nat.is_eq(u, 3n+u), St.Stub(Nat.add(1n, u), w, 0n), Fl.Block.find(l2, f), z, past.eq(u, 2n),
      skip.if(Nat.is_eq(u, 2n+u), St.Stub(Nat.add(2n, u), w, 0n), Fl.Block.find(l3, f), z, past.eq(u, 1n),
        skip.if(Nat.is_eq(u, 1n+u), St.Stub(Nat.add(3n, u), w, 0n), Fl.Block.find(l4, f), z, past.eq(u, 0n),
          (%Equal.sym(Bool, Nat.is_eq(u, u), True{}, K.eq.refl(u)) : {Fl.Block.find.if(_, Join.block(u), k => Fl.Block.find(ds, f)) == z : Bl()}; {==})))))

def start.join(st: Bls(), +v: Nat, +ds: Bls(), +n: T(Fs.Blocks.are_of(st, Nt.Home.rt{}, v))) ->
  {Fl.Block.find(Sb.Cat(st, Sb.Cat(St.Stubs(Nat.add(Sb.len(st), v)), ds)), Nt.Fn.rt{Ma.Code.join(Nat.add(Sb.len(st), v))}) == Some{Join.block(Nat.add(Sb.len(st), v))} : Bl()}:
  match st:
    case Nil{}:
      stubs.join(v, ds)
    case Con{+x, +rest}:
      +a = Fl.Block.is_at(x, Nt.Fn.rt{v})
      +r = Fs.Blocks.are_of(rest, Nt.Home.rt{}, 1n+v)
      +l = Sb.len(rest)
      +u = {1n+Nat.add(l, v) : Nat}
      +f = {Nt.Fn.rt{Ma.Code.join(u)} : Nt.Fn}
      skip.if(Fl.Block.is_at(x, f), x, Fl.Block.find(Sb.Cat(rest, Sb.Cat(St.Stubs(u), ds)), f), Some{Join.block(u)}, skip.at(x, v, 5n+Nat.add(l, v), K.and.l(a, r, n), past.eq(v, 4n+l)),
        (%K.add.succ(l, v) : {Fl.Block.find(Sb.Cat(rest, Sb.Cat(St.Stubs(_), ds)), Nt.Fn.rt{Ma.Code.join(_)}) == Some{Join.block(_)} : Bl()}; start.join(rest, 1n+v, ds, K.and.r(a, r, n))))

def front.none(+j: Nat, +xs: Bls()) -> {Fl.Block.find(Sb.Front(xs), Nt.Fn.rt{Nat.add(j, 127n)}) == Fl.Block.find(xs, Nt.Fn.rt{Nat.add(j, 127n)}) : Bl()}:
  %K.add.comm(127n, j) : {Fl.Block.find(Sb.Front(xs), Nt.Fn.rt{_}) == Fl.Block.find(xs, Nt.Fn.rt{_}) : Bl()}
  {==}

# FACT: the frame of a join has its block
def stubbed.join(+st: Bls(), +ps: Pts(), +ok: T(Fs.Prog.is_ok(Fs.Prog{st, ps}))) -> {Fl.Block.find(J.Raw(Sb.Stubbed(st, ps)), Nt.Fn.rt{Ma.Code.join(Sb.Next(st))}) == Some{Join.block(Sb.Next(st))} : Bl()}:
  +u = Sb.Next(st)
  +ds = Fs.Parts.blocks(ps)
  %Equal.sym(Bls(), J.Raw(Sb.Stubbed(st, ps)), Sb.Now(Sb.Front(st), u, ps), Sb.raw.now(st, u, ps)) : {Fl.Block.find(_, Nt.Fn.rt{Ma.Code.join(u)}) == Some{Join.block(u)} : Bl()}
  Equal.trans(Bl(), Fl.Block.find(Sb.Now(Sb.Front(st), u, ps), Nt.Fn.rt{Ma.Code.join(u)}), Fl.Block.find(Sb.Cat(st, Sb.Cat(St.Stubs(u), ds)), Nt.Fn.rt{Ma.Code.join(u)}), Some{Join.block(u)},
    front.none(4n+Sb.len(st), Sb.Cat(st, Sb.Cat(St.Stubs(u), ds))), start.join(st, 127n, ds, Jb.ok.start(st, ps, J.Raw(Fs.Prog{st, ps}), ok)))

# The functions
# -------------

def Fcat(as: Cl.Funs(), bs: Cl.Funs()) -> Cl.Funs():
  List.append(&2, Nt.Fun, as, bs)

def Fun.code(f: Nt.Fun) -> Nt.Ins:
  match f:
    case Nt.Fun{_, _, c}:
      c

# the code after a test for a constructor, and the parts of a test
def Ins.next(c: Nt.Ins) -> Nt.Ins:
  match c:
    case Nt.Ins.fix{_, _, _, _, _, _, d}:
      d
    case d:
      d

def Ins.yes(c: Nt.Ins) -> Nt.Ins:
  match c:
    case Nt.Ins.if{_, _, _, h, _}:
      h
    case d:
      d

def Ins.no(c: Nt.Ins) -> Nt.Ins:
  match c:
    case Nt.Ins.if{_, _, _, _, m}:
      m
    case d:
      d

def main.output(+b: Nat, +y: Rt.Layout, +as: Cl.Funs(), +bs: Cl.Funs()) -> Hv.Output(Fcat(Fcat(Tm.Funs(b, y), as), bs)):
  +c = {Ins.next(Fun.code(Ma.Fun.output(b, Sl2.Layout.role(y)))) : Nt.Ins}
  (Ins.yes(c), (Ins.no(c), ({==}, Inr{(Ins.yes(Ins.yes(Ins.no(c))), {==})})))

def work.output(+b: Nat, +y: Rt.Layout, +as: Cl.Funs(), +bs: Cl.Funs()) -> Hv.Output(Fcat(Fcat(Tw.Funs(b, y), as), bs)):
  +c = {Ins.next(Fun.code(Rt.Fun.output())) : Nt.Ins}
  (Ins.yes(c), (Ins.no(c), ({==}, Inl{{==}})))

def main.same(+b: Nat, +y: Rt.Layout, +as: Cl.Funs(), +bs: Cl.Funs()) -> Hv.Same(Fcat(Fcat(Tm.Funs(b, y), as), bs)):
  (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))))))))))))))))))))))))))))))))))))))

def work.same(+b: Nat, +y: Rt.Layout, +as: Cl.Funs(), +bs: Cl.Funs()) -> Hv.Same(Fcat(Fcat(Tw.Funs(b, y), as), bs)):
  (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))))))))))))))))))))))))))))))))))))))

# What Prog.main and Prog.worker give
# -----------------------------------

def src.some(+a: Rup.Source, +src: Rup.Source, -P: Rup.Source -> Data, e: {Some{a} == Some{src} : Maybe<&2, Rup.Source>}, h: P(a)) -> P(src):
  %Equal.cong(Maybe<&2, Rup.Source>, Rup.Source, r => Maybe.default(&2, Rup.Source, r, a), Some{a}, Some{src}, e) : P(_)
  h

# The functions of a source, where its three parts are variables: with the list of the runtime in sight the kernel compares two lists of 127
# functions, each of which it builds again for each element
def src.open(~memory: Rt.Layout, +rs: Cl.Funs(), +ss: Cl.Funs(), +hs: R.Parts()) -> {Fcat(Fcat(rs, ss), Nt.Parts.funs(hs)) == Src.funs(~memory, Rup.Source{rs, ss, hs}) : Cl.Funs()}:
  {==}

# a source that is src has the functions of its parts
def src.funs(~memory: Rt.Layout, +rs: Cl.Funs(), +ss: Cl.Funs(), +hs: R.Parts(), +src: Rup.Source, +e: {Rup.Source{rs, ss, hs} == src : Rup.Source}, -P: Cl.Funs() -> Data, h: P(Fcat(Fcat(rs, ss), Nt.Parts.funs(hs)))) -> P(Src.funs(~memory, src)):
  %e : P(Src.funs(~memory, _))
  %src.open(~memory, rs, ss, hs) : P(_)
  h

def main.with(~memory: Rt.Layout, ~limits: Cfg.Limits, +ss: Cl.Funs(), +ps: Pts(), +b: Nat, +ns: Nm.Names, few: Bool, +src: Rup.Source, e: {Ma.Main.with(~memory, ~limits, ~Tu.pays(), ss, ps, b, ns, few) == Some{src} : Maybe<&2, Rup.Source>}) -> Hv.Fine(Src.funs(~memory, src)):
  match few e:
    case True{} e:
      src.some(Ma.Main.of(~memory, ~limits, ~Tu.pays(), ss, ps, b, ns, Vm.Blocks(b, ns)), src, r => Hv.Fine(Src.funs(~memory, r)), e,
        (%Vm.source.eq(~memory, ~limits, ss, ps, b, ns) : Hv.Fine(Src.funs(~memory, _));
          src.funs(~memory, Tm.Funs(b, memory), R.Cat(ss, Vm.Gl(b, memory, ns)), Vm.Hs(~limits, ps, b, memory, ns), Vm.Source(~memory, ~limits, ss, ps, b, ns), Vm.source.parts(~memory, ~limits, ss, ps, b, ns), r => Hv.Fine(r),
            (main.same(b, memory, R.Cat(ss, Vm.Gl(b, memory, ns)), Nt.Parts.funs(Vm.Hs(~limits, ps, b, memory, ns))), main.output(b, memory, R.Cat(ss, Vm.Gl(b, memory, ns)), Nt.Parts.funs(Vm.Hs(~limits, ps, b, memory, ns)))))))
    case False{} e:
      K.none.some(Rup.Source, Hv.Fine(Src.funs(~memory, src)), src, e)

# FACT: a main has the functions of the runtime that a block uses
def main.funs(~memory: Rt.Layout, ~limits: Cfg.Limits, p: Fs.Prog, +src: Rup.Source, e: {Ma.Prog.main(~memory, ~limits, ~Tu.pays(), p) == Some{src} : Maybe<&2, Rup.Source>}) -> Hv.Fine(Src.funs(~memory, src)):
  match p e:
    case Fs.Prog{+st, +ps} e:
      +ss = Sl.Home.funs(~limits, st)
      +ns = Nm.Prog.names(Fs.Prog{st, ps})
      main.with(~memory, ~limits, ss, ps, Ba.At(ss), ns, Cu.Parts.are_apart(ps) && Nm.Names.are_few(ns), src, e)

def work.with(~memory: Rt.Layout, ~limits: Cfg.Limits, +ss: Cl.Funs(), +ps: Pts(), +b: Nat, +ns: Nm.Names, few: Bool, +src: Rup.Source, e: {Wo.Worker.with(~memory, ~limits, ~Tu.pays(), ss, ps, b, ns, few) == Some{src} : Maybe<&2, Rup.Source>}) -> Hv.Fine(Src.funs(~memory, src)):
  match few e:
    case True{} e:
      +gl = Vw.Gl(b, memory, ns, Vw.Qs(ps, ns))
      +hs = Vw.Hs(~limits, ps, b)
      src.some(Vw.Source(~memory, ~limits, ss, ps, b, ns), src, r => Hv.Fine(Src.funs(~memory, r)), e,
        src.funs(~memory, Tw.Funs(b, memory), R.Cat(ss, gl), hs, Vw.Source(~memory, ~limits, ss, ps, b, ns), Vw.source.parts(~memory, ~limits, ss, ps, b, ns), r => Hv.Fine(r),
          (work.same(b, memory, R.Cat(ss, gl), Nt.Parts.funs(hs)), work.output(b, memory, R.Cat(ss, gl), Nt.Parts.funs(hs)))))
    case False{} e:
      K.none.some(Rup.Source, Hv.Fine(Src.funs(~memory, src)), src, e)

# FACT: so has a helper
def work.funs(~memory: Rt.Layout, ~limits: Cfg.Limits, p: Fs.Prog, +src: Rup.Source, e: {Wo.Prog.worker(~memory, ~limits, ~Tu.pays(), p) == Some{src} : Maybe<&2, Rup.Source>}) -> Hv.Fine(Src.funs(~memory, src)):
  match p e:
    case Fs.Prog{+st, +ps} e:
      +ss = Sl.Home.funs(~limits, st)
      +ns = Nm.Prog.names(Fs.Prog{st, ps})
      work.with(~memory, ~limits, ss, ps, Ba.At(ss), ns, Cu.Parts.are_apart(ps) && Nm.Names.are_few(ns), src, e)

# The facts
# ---------

# the fact for a memory y by its name, for the numbers of it
def layout.at(~memory: Rt.Layout, +y: Rt.Layout, +e: {y == memory : Rt.Layout}, h: Gc.Layout.fine(Sl2.Layout.role(y))) -> Gc.Layout.fine(Sl2.Layout.role(memory)):
  %e : Gc.Layout.fine(Sl2.Layout.role(_))
  h

# FACT. p comes before fine, since the kernel evaluates all numbers in the type of a first parameter
def main(~memory: Rt.Layout, ~limits: Cfg.Limits, +p: Fs.Prog, +fine: Gc.Layout.fine(Sl2.Layout.role(memory)), +ok: T(Fs.Prog.is_ok(p)), +src: Rup.Source, +e: {Ma.Prog.main(~memory, ~limits, ~Tu.pays(), p) == Some{src} : Maybe<&2, Rup.Source>}, +q: Gc.Lim, +max: Nat) ->
  Role.fine(Main.role(~memory, ~limits, p, src, q, max)):
  +f = Flow(~limits, p, Cu.End.value{})
  (fix.fine(Sl2.Layout.role(memory), fine, q, max, Prog.stubbed(f), stubbed(f, flow(~limits, p, Cu.End.value{}, ok, Vr.main.apart(~memory, ~limits, p, src, e)))), main.funs(~memory, ~limits, p, src, e))

# FACT
def worker(~memory: Rt.Layout, ~limits: Cfg.Limits, +p: Fs.Prog, +fine: Gc.Layout.fine(Sl2.Layout.role(memory)), +ok: T(Fs.Prog.is_ok(p)), +src: Rup.Source, +e: {Wo.Prog.worker(~memory, ~limits, ~Tu.pays(), p) == Some{src} : Maybe<&2, Rup.Source>}, +q: Gc.Lim, +max: Nat) ->
  Role.fine(Work.role(~memory, ~limits, p, src, q, max)):
  (fix.fine(Sl2.Layout.role(memory), fine, q, max, Flow(~limits, p, Cu.End.call{}), flow(~limits, p, Cu.End.call{}, ok, Vr.worker.apart(~memory, ~limits, p, src, e))), work.funs(~memory, ~limits, p, src, e))

# FACT: the stubs change no run that is not wrong. p: the program without them
def stubs(p: Fs.Prog, +ok: T(Fs.Prog.is_ok(p)), +n: Nat, +t: Fl.Step) -> M.Agrees(Fl.State.run(n, Fs.Prog.blocks(p), t), Fl.State.run(n, Fs.Prog.blocks(Prog.stubbed(p)), t)):
  match p:
    case Fs.Prog{+st, +ps}:
      Sb.runs(n, st, ps, ok, t)

# FACT: the cuts and the hook are found, in a helper
def has(~limits: Cfg.Limits, p: Fs.Prog, +e: Cu.End, +ok: T(Fs.Prog.is_ok(Flow(~limits, p, e)))) -> Prog.has(p, e, Fs.Prog.blocks(Flow(~limits, p, e))):
  match p:
    case Fs.Prog{+st, +ps}:
      has.of(Sl.Home.blocks(~limits, st), J.Parts.join(~limits, ps), Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, e)), e, ok)

# FACT: and in a main, with the stubs
def has.stubbed(~limits: Cfg.Limits, p: Fs.Prog, +e: Cu.End, +ok: T(Fs.Prog.is_ok(Flow(~limits, p, e)))) -> Prog.has(p, e, Fs.Prog.blocks(Prog.stubbed(Flow(~limits, p, e)))):
  match p:
    case Fs.Prog{+st, +ps}:
      +s2 = Sl.Home.blocks(~limits, st)
      +qs = Homes(~limits, ps, e)
      has.of(Sb.Cat(s2, St.Stubs(Sb.Next(s2))), J.Parts.join(~limits, ps), Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, e)), e, Sb.ok(s2, qs, ok))

# FACT: the join of a main is found under the number that its functions have
def has.join(~limits: Cfg.Limits, p: Fs.Prog, +e: Cu.End, +ok: T(Fs.Prog.is_ok(Flow(~limits, p, e)))) -> {Fl.Block.find(Fs.Prog.blocks(Prog.stubbed(Flow(~limits, p, e))), Nt.Fn.rt{Ma.Code.join(First(~limits, p))}) == Some{Join.block(First(~limits, p))} : Bl()}:
  match p:
    case Fs.Prog{+st, +ps}:
      +s2 = Sl.Home.blocks(~limits, st)
      +qs = Homes(~limits, ps, e)
      %Equal.sym(Nat, Ba.At(Sl.Home.funs(~limits, st)), Sb.Next(s2), first.st(~limits, st)) : {Fl.Block.find(J.Raw(Sb.Stubbed(s2, qs)), Nt.Fn.rt{Ma.Code.join(_)}) == Some{Join.block(_)} : Bl()}
      stubbed.join(s2, qs, ok)

# In the memory of the WASM target
# --------------------------------

def layout.wasm() -> Gc.Layout.fine(Sl2.Layout.role(Tune.layout())):
  Gl.fine(Sl2.Layout.role(Tune.layout()), {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

def main.wasm(+p: Fs.Prog, +ok: T(Fs.Prog.is_ok(p)), +src: Rup.Source, +e: {Ma.Prog.main(~Tune.layout(), ~Tune.limits(), ~Tu.pays(), p) == Some{src} : Maybe<&2, Rup.Source>}, +q: Gc.Lim, +max: Nat) ->
  Role.fine(Main.role(~Tune.layout(), ~Tune.limits(), p, src, q, max)):
  main(~Tune.layout(), ~Tune.limits(), p, layout.at(~Tune.layout(), Tune.layout(), {==}, layout.wasm()), ok, src, e, q, max)

def worker.wasm(+p: Fs.Prog, +ok: T(Fs.Prog.is_ok(p)), +src: Rup.Source, +e: {Wo.Prog.worker(~Tune.layout(), ~Tune.limits(), ~Tu.pays(), p) == Some{src} : Maybe<&2, Rup.Source>}, +q: Gc.Lim, +max: Nat) ->
  Role.fine(Work.role(~Tune.layout(), ~Tune.limits(), p, src, q, max)):
  worker(~Tune.layout(), ~Tune.limits(), p, layout.at(~Tune.layout(), Tune.layout(), {==}, layout.wasm()), ok, src, e, q, max)

def has.wasm(+p: Fs.Prog, +e: Cu.End, +ok: T(Fs.Prog.is_ok(Flow(~Tune.limits(), p, e)))) -> K.P2(Prog.has(p, e, Fs.Prog.blocks(Flow(~Tune.limits(), p, e))), K.P2(Prog.has(p, e, Fs.Prog.blocks(Prog.stubbed(Flow(~Tune.limits(), p, e)))),
  {Fl.Block.find(Fs.Prog.blocks(Prog.stubbed(Flow(~Tune.limits(), p, e))), Nt.Fn.rt{Ma.Code.join(First(~Tune.limits(), p))}) == Some{Join.block(First(~Tune.limits(), p))} : Bl()})):
  (has(~Tune.limits(), p, e, ok), (has.stubbed(~Tune.limits(), p, e, ok), has.join(~Tune.limits(), p, e, ok)))
