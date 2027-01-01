# The words of the next call fit a frame
# ======================================
#
# For Few.law beside Limits.law of ./lanes_behind_goes.bend. A call whose function has another number of words is a wrong step (LEMMA wide of ./lanes_wide.bend), and the lane comes to no wrong step (Under.wrong).
#
#   LEMMA few       the trees of the next call are no more than the locals of a frame

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Native/calls.bend as Nc
import ../../Model/shared/memory.bend as Mm
import ./lanes_behind_open.bend as Bo
import ./lanes_behind_under.bend as Un
import ./lanes_block.bend as Bl
import ./lanes_here_state.bend as He
import ./lanes_jump_tasks.bend as J
import ./lanes_meets.bend as Mt
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_turns.bend as Tu
import ./lanes_wide.bend as Wd

def Fits(+g: N.Prog, +c: Ss.Call) -> Data:
  Gc.Le(Gc.Tree.count(Ss.Call.trees(c)), Wd.Prog.top(g))

def wide(g: N.Prog, +x: Ss.Fix, +u: Mm.Buffers, +c: Ss.Call, +good: {Ss.Call.is_good(c) == True{} : Bool}, h: Tu.Prog.has(g, x, u)) -> Wd.Wide(N.Prog.blocks(g), Wd.Prog.top(g), c):
  match g h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} h:
      Wd.wide(x, bs, n, y, top, two, ms, u, h, c, good)

# the lane is at the call of d
def here(+g: N.Prog, +x: Ss.Fix, +l: Nat, d: Mt.Pose, +z: S.Cpu, +u: Mm.Buffers, +cs: S.Cells, h: Mt.Here(g, x, l, d, z, u, cs)) -> Gc.And({N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, Wd.Wide(N.Prog.blocks(g), Wd.Prog.top(g), Mt.Pose.call(d))):
  match d h:
    case Mt.Pose{+c, +w, +m, +s, +zs} Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, +good}}, Tuple{+p, Tuple{+e, Tuple{+ws, Tuple{+o, Tuple{_, Tuple{_, Tuple{+eb, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+has, _}}}}}}}}}}}}}}}}:
      (eb, wide(g, x, u, c, good, has))

def at(+g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, d: Mt.Pose, +z: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +k: Nat, h: Mt.At(g, x, l, cs, d, z, u, hs, k)) -> Gc.And({N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, Wd.Wide(N.Prog.blocks(g), Wd.Prog.top(g), Mt.Pose.call(d))):
  match d h:
    case Mt.Pose{+c, +w, +m, +s, +zs} Tuple{_, Tuple{_, +h}}:
      here(g, x, l, Mt.Pose{c, w, m, s, zs}, z, u, S.Cells.with(cs, m), h)

def near(+n: Nat, +x: Ss.Fix, +bs: S.Blocks(), +a: Mt.Pose, +d: Mt.Pose, +e: {bs == Ss.Fix.bs(x) : S.Blocks()}, +b: Mt.Blocks(n, bs, a, d), +w: {Ss.Call.step(bs, Mt.Pose.call(d)) == Fl.Step.wrong{} : Fl.Step}) -> Mt.Near(x, a):
  +w2 = {(%e : {Ss.Call.step(_, Mt.Pose.call(d)) == Fl.Step.wrong{} : Fl.Step}; w) : {Ss.Call.step(Ss.Fix.bs(x), Mt.Pose.call(d)) == Fl.Step.wrong{} : Fl.Step}}
  (n, (d, ((%e : Mt.Blocks(n, _, a, d); b), (Inr{Inr{w2}}, Inl{w2}))))

def fits(+g: N.Prog, +q: Ss.Fix, +pg: Nat, +sp: Fl.Step, +xs: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +l: Nat, +c: Ss.Call, +es: Bo.Es(), +ns: List<&2, S.Noted>, +k: Nt.Wd, +m: Bo.Words(), +s: S.Space, +lo: Un.Under(own, c, es), me: Bo.Means(q, sp, xs, ys, ss, ck, own, l, c, es),
  +n: Nat, +d: Mt.Pose, +b: Mt.Blocks(n, N.Prog.blocks(g), Bo.Pose(own, c, es, ns, k, m, s), d), +eb: {N.Prog.blocks(g) == Ss.Fix.bs(He.With(q, pg)) : S.Blocks()}, w: Wd.Wide(N.Prog.blocks(g), Wd.Prog.top(g), Mt.Pose.call(d))) -> Fits(g, Mt.Pose.call(d)):
  match w:
    case Inr{+le}:
      le
    case Inl{+w}:
      Un.wrong(Fits(g, Mt.Pose.call(d)), q, pg, sp, xs, ys, ss, ck, own, l, c, es, ns, k, m, s, lo, near(n, He.With(q, pg), N.Prog.blocks(g), Bo.Pose(own, c, es, ns, k, m, s), d, eb, b, w), me)

# LEMMA
def few(+g: N.Prog, +q: Ss.Fix, +pg: Nat, +sp: Fl.Step, +xs: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +l: Nat, +c: Ss.Call, +es: Bo.Es(), +ns: List<&2, S.Noted>, +k: Nt.Wd, +m: Bo.Words(), +s: S.Space, +lo: Un.Under(own, c, es), me: Bo.Means(q, sp, xs, ys, ss, ck, own, l, c, es),
  +n: Nat, +cs: S.Cells, +d: Mt.Pose, +z: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), nx: Mt.Next(n, g, He.With(q, pg), l, Bo.Pose(own, c, es, ns, k, m, s), cs, d, z, u, hs)) -> Fits(g, Mt.Pose.call(d)):
  (+b, (+k1, (_, +a))) = nx
  +h = {at(g, He.With(q, pg), l, cs, d, z, u, hs, k1, a) : Gc.And({N.Prog.blocks(g) == Ss.Fix.bs(He.With(q, pg)) : S.Blocks()}, Wd.Wide(N.Prog.blocks(g), Wd.Prog.top(g), Mt.Pose.call(d)))}
  fits(g, q, pg, sp, xs, ys, ss, ck, own, l, c, es, ns, k, m, s, lo, me, n, d, b, K.p2.fst({N.Prog.blocks(g) == Ss.Fix.bs(He.With(q, pg)) : S.Blocks()}, Wd.Wide(N.Prog.blocks(g), Wd.Prog.top(g), Mt.Pose.call(d)), h), K.p2.snd({N.Prog.blocks(g) == Ss.Fix.bs(He.With(q, pg)) : S.Blocks()}, Wd.Wide(N.Prog.blocks(g), Wd.Prog.top(g), Mt.Pose.call(d)), h))
