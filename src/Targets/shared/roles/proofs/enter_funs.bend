# roles: a helper has the functions that Rt.alloc needs
# =====================================================
#
# FACT linked: the helper that Prog.worker gives has the runtime of a helper (collect_work.bend, Funs). FACT collects: a list with the functions of a
# role (Wo.Role.funs) has the one that collects for a row.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/impl.bend as Se
import ../../../../Compiler/Select/proofs/sim_linked.bend as Sk
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../Pair/tuning.bend as Tu
import ../block.bend as Bl
import ../codec.bend as Cd
import ../collect.bend as Co
import ../commands.bend as Cm
import ../cut.bend as Cu
import ../message.bend as Mg
import ../names.bend as Nm
import ../slots.bend as Sl
import ../worker.bend as Wo
import ./collect_work.bend as Cw
import ./role_fine.bend as Rf
import ./valid_role.bend as R
import ./valid_work.bend as Vw
import ./valid_work_rt.bend as Tw

def Funs() -> Data:
  List<&2, Nt.Fun>

# the numbers of the runtime rise
def rise(+u: Nat, +y: Rt.Layout) -> {Sk.Funs.rise(Cw.Funs(u, y), 0n) == True{} : Bool}:
  {==}

# the functions rs that a list starts with are in it, since their names have rising numbers
def in.start(+rs: Funs(), +as: Funs(), +bs: Funs(), +t: {Sk.Funs.rise(rs, 0n) == True{} : Bool}) -> Gc.Funs.in(rs, Rf.Fcat(Rf.Fcat(rs, as), bs)):
  Sk.in.program(rs, as, bs, t)

# the runtime of a helper, as the two files of its laws have it
def runtime(+u: Nat, +y: Rt.Layout) -> {Cw.Funs(u, y) == Tw.Funs(u, y) : Funs()}:
  {==}

def linked.with(~memory: Rt.Layout, ~limits: Cfg.Limits, +st: Funs(), +ps: List<&2, Fs.Part>, +u: Nat, +ns: Nm.Names, few: Bool, +src: Rup.Source,
  e: {Wo.Worker.with(~memory, ~limits, ~Tu.pays(), st, ps, u, ns, few) == Some{src} : Maybe<&2, Rup.Source>}) -> Gc.Funs.in(Cw.Funs(u, memory), Rf.Src.funs(~memory, src)):
  match few e:
    case True{} e:
      +gl = Vw.Gl(u, memory, ns, Vw.Qs(ps, ns))
      Rf.src.some(Vw.Source(~memory, ~limits, st, ps, u, ns), src, r => Gc.Funs.in(Cw.Funs(u, memory), Rf.Src.funs(~memory, r)), e,
        Rf.src.funs(~memory, Tw.Funs(u, memory), R.Cat(st, gl), Vw.Hs(~limits, ps, u), Vw.Source(~memory, ~limits, st, ps, u, ns), Vw.source.parts(~memory, ~limits, st, ps, u, ns), r => Gc.Funs.in(Cw.Funs(u, memory), r),
          (%runtime(u, memory) : Gc.Funs.in(Cw.Funs(u, memory), Rf.Fcat(Rf.Fcat(_, R.Cat(st, gl)), Nt.Parts.funs(Vw.Hs(~limits, ps, u))));
            in.start(Cw.Funs(u, memory), R.Cat(st, gl), Nt.Parts.funs(Vw.Hs(~limits, ps, u)), rise(u, memory)))))
    case False{} e:
      K.none.some(Rup.Source, Gc.Funs.in(Cw.Funs(u, memory), Rf.Src.funs(~memory, src)), src, e)

# FACT
def linked(~memory: Rt.Layout, ~limits: Cfg.Limits, q: Fs.Prog, +src: Rup.Source, e: {Wo.Prog.worker(~memory, ~limits, ~Tu.pays(), q) == Some{src} : Maybe<&2, Rup.Source>}) -> Gc.Funs.in(Cw.Funs(Rf.First(~limits, q), memory), Rf.Src.funs(~memory, src)):
  match q e:
    case Fs.Prog{+st, +ps} e:
      +ns = Nm.Prog.names(Fs.Prog{st, ps})
      linked.with(~memory, ~limits, Se.Home.funs(~limits, st), ps, Rf.First(~limits, Fs.Prog{st, ps}), ns, Cu.Parts.are_apart(ps) && Nm.Names.are_few(ns), src, e)

# One of the functions of a role
# ------------------------------

def right(xs: Funs(), +ys: Funs(), +fs: Funs(), h: Gc.Funs.in(List.append(&2, Nt.Fun, xs, ys), fs)) -> Gc.Funs.in(ys, fs):
  match xs h:
    case Nil{} h:
      h
    case Con{Nt.Fun{_, _, _}, rest} Tuple{_, h}:
      right(rest, ys, fs, h)

def one(+g: Nt.Fn, +n: Nat, +c: Nt.Ins, +rest: Funs(), +fs: Funs(), h: Gc.Funs.in(Con{Nt.Fun{g, n, c}, rest}, fs)) -> {Nt.Fun.find(fs, g) == Some{Nt.Fun{g, n, c}} : Maybe<&2, Nt.Fun>}:
  (e, _) = h
  e

def Body(f: Nt.Fun) -> Nt.Ins:
  match f:
    case Nt.Fun{_, _, c}:
      c

# FACT
def collects(+u: Nat, +y: Rt.Layout, +ns: Nm.Names, +ps: List<&2, Wo.Part>, +fs: Funs(), h: Gc.Funs.in(Wo.Role.funs(u, y, ns, ps), fs)) ->
  {Nt.Fun.find(fs, Nt.Fn.rt{Co.Code.alloc(Wo.Code.alloc(u))}) == Some{Co.Fun.alloc(Wo.Code.alloc(u), Sl.Slots.of(y), Sl.Layout.role(y))} : Maybe<&2, Nt.Fun>}:
  +s = Sl.Slots.of(y)
  +bs = Bl.Block.funs(Wo.Code.block(u), ns, Wo.Read.call(u))
  +f6 = List.append(&2, Nt.Fun, Co.Collect.funs(Wo.Code.alloc(u), y), bs)
  +f5 = List.append(&2, Nt.Fun, Mg.Message.funs(Wo.Code.tell(u), Wo.Code.codec(u)), f6)
  +f4 = List.append(&2, Nt.Fun, Sl.Slots.funs(Wo.Code.slots(u), s), f5)
  +cm = Cm.Commands.funs({Cm.Ways{Wo.Code.values(u), Wo.Code.codec(u), Wo.Code.block(u), Wo.Code.slots(u), s} : Cm.Ways})
  +f3 = List.append(&2, Nt.Fun, cm, f4)
  +f2 = List.append(&2, Nt.Fun, Cd.Codec.funs(Wo.Code.codec(u)), f3)
  +f1 = List.append(&2, Nt.Fun, Wo.Funs.resume(Wo.Words.most(), u, 0n), f2)
  +own = {[Rt.Def(Wo.Code.part(u), 2n, Wo.Parts.tests(24n, 1, ps)), Wo.Fun.next(u, s), Wo.Fun.finish(u, Sl.Layout.role(y)), Wo.Fun.commands(u), Wo.Fun.submit(u, s), Wo.Fun.cancel(u, s), Wo.Fun.pack(u)] : Funs()}
  one(Nt.Fn.rt{Co.Code.alloc(Wo.Code.alloc(u))}, 1n, Body(Co.Fun.alloc(Wo.Code.alloc(u), s, Sl.Layout.role(y))), bs, fs, right(Mg.Message.funs(Wo.Code.tell(u), Wo.Code.codec(u)), f6, fs, right(Sl.Slots.funs(Wo.Code.slots(u), s), f5, fs, right(cm, f4, fs, right(Cd.Codec.funs(Wo.Code.codec(u)), f3, fs,
    right(Wo.Funs.resume(Wo.Words.most(), u, 0n), f2, fs, right(own, f1, fs, h)))))))
