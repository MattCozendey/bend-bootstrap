# No cut has the function of the hook
# ===================================
#
# FACT parts: the cuts of a program have names in a home of their own (Cu.Home.cuts), which is not the one of the hook. So this is true for all homes ps.
# FACT main, worker: the same for the cuts of the two roles, as role_fine.bend has them.

import Base
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../Wasm/tuning.bend as Tune
import ../../../Spirv/tuning.bend as Stu
import ../cut.bend as Cu
import ./role_fine.bend as Rf
import ./state.bend as Sa

def Cuts() -> Data:
  List<&2, Cu.Cut>

def Cuts.own(cs: List<&2, Cu.Cut>) -> Data:
  match cs:
    case Nil{}: Unit
    case Con{Cu.Cut{_, _, _, Fl.Block{+u, _, _, _}}, rest}: Gc.And({Sa.Fn.is_hook(u) == False{} : Bool}, Cuts.own(rest))

def May.own(c: Maybe<&2, Cu.Cut>) -> Data:
  match c:
    case None{}: Unit
    case Some{Cu.Cut{_, _, _, Fl.Block{+u, _, _, _}}}: {Sa.Fn.is_hook(u) == False{} : Bool}

def app(as: Cuts(), +bs: Cuts(), h: Cuts.own(as), g: Cuts.own(bs)) -> Cuts.own(List.append(&2, Cu.Cut, as, bs)):
  match as h:
    case Nil{} _: g
    case Con{Cu.Cut{_, _, _, Fl.Block{_, _, _, _}}, +rest} Tuple{a, r}: (a, app(rest, bs, r, g))

def add(c: Maybe<&2, Cu.Cut>, +u: Nat, -more: Nat -> Cuts(), h: May.own(c), go: @+v: Nat -> Cuts.own(more(v))) -> Cuts.own(Cu.Cuts.add(c, u, more)):
  match c h:
    case None{} _: go(u)
    case Some{Cu.Cut{_, _, _, Fl.Block{_, _, _, _}}} a: (a, go(1n+u))

def when(z: Maybe<&2, Fl.Code>, -f: Nt.Fn, -n: Nat, -c: Fl.Code, +u: Nat, -e: Cu.End) -> May.own(Cu.Cut.when(z, f, n, c, Nt.Home.fn(Cu.Home.cuts(), u), e)):
  match z:
    case Some{_}: {==}
    case None{}: Unit{}

def of(few: Bool, +f: Nt.Fn, +n: Nat, +c: Fl.Code, +u: Nat, +e: Cu.End) -> May.own(Cu.Cut.of(few, f, n, c, Nt.Home.fn(Cu.Home.cuts(), u), e)):
  match few:
    case True{}: when(Cu.Code.cut(c, n, [0n], e), f, n, c, u, e)
    case False{}: Unit{}

def block(b: Fl.Block, +u: Nat, +e: Cu.End) -> May.own(Cu.Block.cut(b, Nt.Home.fn(Cu.Home.cuts(), u), e)):
  match b:
    case Fl.Block{+f, Fl.Way.frame{}, +n, +c}: of(Nat.is_le(n, 31n), f, n, c, u, e)
    case Fl.Block{_, Fl.Way.run{}, _, _}: Unit{}
    case Fl.Block{_, Fl.Way.fun{_}, _, _}: Unit{}
    case Fl.Block{_, Fl.Way.exp{}, _, _}: Unit{}

def blocks(bs: List<&2, Fl.Block>, +u: Nat, +e: Cu.End) -> Cuts.own(Cu.Blocks.cuts(bs, u, e)):
  match bs:
    case Nil{}: Unit{}
    case Con{+b, +rest}: add(Cu.Block.cut(b, Nt.Home.fn(Cu.Home.cuts(), u), e), u, v => Cu.Blocks.cuts(rest, v, e), block(b, u, e), +v => blocks(rest, v, e))

# FACT
def parts(ps: List<&2, Fs.Part>, +u: Nat, +e: Cu.End) -> Cuts.own(Cu.Parts.cuts(ps, u, e)):
  match ps:
    case Nil{}: Unit{}
    case Con{Fs.Part{_, +bs}, +rest}:
      +cs = Cu.Blocks.cuts(bs, u, e)
      +w = Nat.add(List.length(&2, Cu.Cut, cs), u)
      app(cs, Cu.Parts.cuts(rest, w, e), blocks(bs, u, e), parts(rest, w, e))

def Role.cuts(r: Sa.Role) -> Cuts():
  match r:
    case Sa.Role{_, _, _, _, cs, _}: cs

def main(~memory: Rt.Layout, ~limits: Cfg.Limits, p: Fs.Prog, +src: Rup.Source, +q: Gc.Lim, +max: Nat) -> Cuts.own(Role.cuts(Rf.Main.role(~memory, ~limits, p, src, q, max))):
  match p:
    case Fs.Prog{_, +ps}: parts(ps, 0n, Cu.End.value{})

def worker(~memory: Rt.Layout, ~limits: Cfg.Limits, p: Fs.Prog, +src: Rup.Source, +q: Gc.Lim, +max: Nat) -> Cuts.own(Role.cuts(Rf.Work.role(~memory, ~limits, p, src, q, max))):
  match p:
    case Fs.Prog{_, +ps}: parts(ps, 0n, Cu.End.call{})

# With the numbers of the targets
# -------------------------------

def main.wasm(+p: Fs.Prog, +src: Rup.Source, +q: Gc.Lim, +max: Nat) -> Cuts.own(Role.cuts(Rf.Main.role(~Tune.layout(), ~Tune.limits(), p, src, q, max))):
  main(~Tune.layout(), ~Tune.limits(), p, src, q, max)

def main.spirv(+p: Fs.Prog, +src: Rup.Source, +q: Gc.Lim, +max: Nat) -> Cuts.own(Role.cuts(Rf.Main.role(~Stu.layout(), ~Stu.limits(), p, src, q, max))):
  main(~Stu.layout(), ~Stu.limits(), p, src, q, max)

def worker.wasm(+p: Fs.Prog, +src: Rup.Source, +q: Gc.Lim, +max: Nat) -> Cuts.own(Role.cuts(Rf.Work.role(~Tune.layout(), ~Tune.limits(), p, src, q, max))):
  worker(~Tune.layout(), ~Tune.limits(), p, src, q, max)

def worker.spirv(+p: Fs.Prog, +src: Rup.Source, +q: Gc.Lim, +max: Nat) -> Cuts.own(Role.cuts(Rf.Work.role(~Stu.layout(), ~Stu.limits(), p, src, q, max))):
  worker(~Stu.layout(), ~Stu.limits(), p, src, q, max)
