# COUNTEREXAMPLE, no test: put this file in src/Targets/shared/roles/proofs and run handover/tools/ask2.sh on it
import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../slots.bend as Ss
import ../collect.bend as Co
import ../cut.bend as Cu
import ../main.bend as Ma

def Lay() -> Rt.Layout:
  Rt.Layout{64, 48, 8, 16, 1, 1, 8, 0n}

def Sl0() -> Ss.Slots:
  Ss.Slots{40n, 4n}

# the frame that Fun.reply makes for a call that is done: its header, the ones before it, the ticket, the value, and w
def Cell0(w: Nt.Wd) -> List<&2, Nt.Wd>:
  [Nt.Wd.hdr{5n, Cu.Hook.fn()}, Nt.Wd.nil{}, Nt.Wd.nat{0n}, Nt.Wd.nat{7n}, w]

def Next0(a: Nat) -> Nt.Wd:
  Nt.Wd.ptr{Nt.Cell.frame{}, True{}, a, True{}}

# one call is done and lies at 64; no slot is used
def St0(w: Nt.Wd) -> Nt.State:
  Nt.State{Nt.Wds.set(Nt.Mem.put(Cell0(w), Nil{}, 64n), 31n, Nt.Wd.num{0n}), Gc.Regs.words(Gc.Regs{69n, Rt.Layout.lim(Lay()), Nt.Wd.adr{112n}, Nt.Wd.adr{200n}, 112n, 300n, 8192n, Next0(64n)}), 1n, 1n, Nil{}}

# what goes on after the collection: give the last word of the first frame of Reg.next
def Kept0(b: Nat, n: Nat, a: Nt.Exp) -> Nt.Ins:
  Nt.Ins.ret{Nt.Exp.load{Rt.Reg(Nt.Reg.next()), 4n}}

def Funs0() -> List<&2, Nt.Fun>:
  Con{Co.Fun.collect(0n, Sl0(), n => 0n, c => c, u => n => a => Kept0(u, n, a), 0n), Rt.Runtime.funs.of(Lay())}

def Word0(r: Nt.Res) -> Maybe<&2, Nt.Wd>:
  match r:
    case Nt.Res.ret{w, _}: Some{w}
    case _: None{}

def Is.wrong(r: Nt.Res) -> Bool:
  match r:
    case Nt.Res.wrong{}: True{}
    case _: False{}

# a collection of the helper for a function of no words
def Run0(w: Nt.Wd) -> Nt.Res:
  Gc.Fn.run(90n, Nt.Fn.rt{Sl.Rt.collect(0n)}, [Nt.Wd.num{5n}, Nt.Wd.hdr{0n, Nt.Fn.rt{1n}}], St0(w), Funs0())

def control() -> {Word0(Run0(Nt.Wd.nat{3n})) == Some{Nt.Wd.nat{3n}} : Maybe<&2, Nt.Wd>}:
  {==}

def fault() -> {Is.wrong(Run0(Nt.Wd.num{3n})) == True{} : Bool}:
  {==}
