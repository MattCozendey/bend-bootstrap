# roles: a row that is a call, as a helper reads it
# =================================================
#
# The word of an offer is the last one of its row, with the values of the frame below it. A helper makes them the cell
# of a function: the cut of the frame (../cut.bend), which holds these values.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../Pair/body.bend as B
import ../names.bend as Nm
import ../cut.bend as Cu
import ../worker.bend as Wk
import ./block_spec.bend as S

# g is the function of a cut of the frame f
def Cuts.has(cs: List<&2, Cu.Cut>, +f: Nt.Fn, +g: Nt.Fn) -> Data:
  match cs:
    case Nil{}: Empty
    case Con{Cu.Cut{h, _, _, Fl.Block{k, _, _, _}}, rest}: Gc.Alt(Gc.And({h == f : Nt.Fn}, {k == g : Nt.Fn}), Cuts.has(rest, f, g))

# the law reads the number of each frame with a cut as this frame
def Cuts.named(cs: List<&2, Cu.Cut>, +ns: Nm.Names, +us: List<&2, B.Func>) -> Data:
  match cs:
    case Nil{}: Unit
    case Con{Cu.Cut{+h, _, _, _}, rest}: Gc.And({B.Funcs.find(us, Nm.Names.frame(ns, h)) == Some{h} : Maybe<&2, Nt.Fn>}, Cuts.named(rest, ns, us))

# a cut of f has k values besides the one that the frame waits for, and each cut has at most 31 (Cu.Block.cut)
def Cuts.fit(cs: List<&2, Cu.Cut>, +f: Nt.Fn, +k: Nat) -> Bool:
  match cs:
    case Nil{}: True{}
    case Con{Cu.Cut{h, +n, _, _}, rest}: (Bool.not(Nt.Fn.is_eq(h, f)) || Nat.is_eq(n, 1n+k)) && (Nat.is_le(n, 31n) && Cuts.fit(rest, f, k))

# the function that knows the frames of the helper
def Part.fun(+b: Nat, cs: List<&2, Cu.Cut>, +ns: Nm.Names) -> Nt.Fun:
  Rt.Def(Wk.Code.part(b), 1n, Wk.Parts.tests(24n, 1, Wk.Cuts.parts(cs, ns)))

# the stack comes after the room for the cells, since the cell of the call is made in the stack
def Room(+y: Rt.Layout, +r: Gc.Regs, +n: Nat, +s: Nat) -> Data:
  Gc.And(Gc.Le(Nat.add(n, Gc.Regs.hp(r)), s), Gc.Le(Nat.add(n, s), Hp.Regs.most(y, r)))

# the run gives none; or the frame f has a cut g, and the run gives the function g with the values vs
def Called(+cs: List<&2, Cu.Cut>, +f: Nt.Fn, +vs: Fl.Val, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +s: Gc.Regs, +g: Hp.Eng, +top: Nat, +r: Nt.Res) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(List<&2, Nt.Wd>, n => Hp.Ex(Nat, h => Hp.Ex(List<&2, Gc.Spot>, new2 => Hp.Ex(List<&2, Gc.Spot>, old2 =>
    Gc.And({r == Nt.Res.ret{w, Hp.State.of(n, Hp.Regs.at(s, h), g)} : Nt.Res}, Gc.And(Gc.Le(h, top), Gc.And(Hp.Live(y, q, max, Hp.Regs.at(s, h), g, new2, old2),
      Gc.And(Ah.Keeps(m, new, old, n, new2, old2), Gc.Alt({w == Nt.Wd.none{} : Nt.Wd},
        Hp.Ex(Nt.Fn, k => Gc.And(Cuts.has(cs, f, k), Ah.Holds(Re.Tree.of(Fl.Val.fun{k, vs}), n, new2, old2, w)))))))))))))
