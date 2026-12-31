# What Block.law asks of the frames that a lane watches
# =====================================================
#
# Where.fine of ./lanes_block.bend asks that each watched tree is that of a frame, that no array is in them, and that there are at most 958. FACT fine: this holds for the trees of any lists of frames, as N.State names them (Watched.at of
# ./lanes_now.bend), with the numbers of N.Room.now. So it is no premise of its own.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/arr_kept.bend as Ak
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/rel_pure.bend as Rp
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_block.bend as Bl

def Lists() -> Data:
  List<&2, S.Frames()>

# the trees of the watched frames, in their order
def Trees(xs: Lists()) -> Gc.Tree:
  match xs:
    case Nil{}:
      Gc.Tree.nil{}
    case Con{fs, rest}:
      Gc.Tree.con{Re.Frames.tree(fs), Trees(rest)}

def one(fs: S.Frames(), +rest: Gc.Tree, h: Bl.Watches(rest)) -> Bl.Watches(Gc.Tree.con{Re.Frames.tree(fs), rest}):
  match fs:
    case Nil{}:
      ({==}, h)
    case Con{Fl.Frame{_, _}, _}:
      ({==}, h)

# FACT
def watches(xs: Lists()) -> Bl.Watches(Trees(xs)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+fs, +rest}:
      one(fs, Trees(rest), watches(rest))

# FACT
def pure(xs: Lists()) -> Ak.Pure(Trees(xs)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+fs, +rest}:
      (Rp.frames(fs), pure(rest))

def count(xs: Lists()) -> {Gc.Tree.count(Trees(xs)) == List.length(&2, S.Frames(), xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, Gc.Tree.count(Trees(rest)), List.length(&2, S.Frames(), rest), count(rest))

# FACT: x: how many fewer words of roots a collection keeps
def fine(+q: R.Places, +us: Bl.Words(), +ks: Bl.Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +xs: Lists(), +lx: Gc.Le(x, 24n), +ln: Gc.Le(List.length(&2, S.Frames(), xs), 24n), +sm: Bl.Far.small(far)) -> Bl.Where.fine(Bl.Where{q, us, ks, w, x, far}, Trees(xs)):
  (lx, (sm, ((%Equal.sym(Nat, Gc.Tree.count(Trees(xs)), List.length(&2, S.Frames(), xs), count(xs)) : Gc.Le(_, 958n); K.le.trans(List.length(&2, S.Frames(), xs), 24n, 958n, ln, {==})), (watches(xs), pure(xs)))))

# FACT: with the numbers that the state of the lanes gives
def now(+m: List<&2, Nt.Wd>, +s: S.Space, +n: Nat, +q: R.Places, +us: Bl.Words(), +ks: Bl.Spots(), +w: Nat, +far: Maybe<&2, Nat>, +xs: Lists(), +e: {List.length(&2, S.Frames(), xs) == n : Nat}, +sm: Bl.Far.small(far), h: N.Room.now(m, s, n)) ->
  Hp.Ex(Nat, x => Gc.And({Nt.Mem.get(m, S.Space.watch(s, 958n)) == Nt.Wd.num{x} : Nt.Wd}, Bl.Where.fine(Bl.Where{q, us, ks, w, x, far}, Trees(xs)))):
  (_, (+x, (g, (+lx, +ln)))) = h
  (x, (g, fine(q, us, ks, w, x, far, xs, lx, (%Equal.sym(Nat, List.length(&2, S.Frames(), xs), n, e) : Gc.Le(_, 24n); ln), sm)))
