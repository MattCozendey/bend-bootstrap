# The checkpoint at a stop
# ========================
#
# The state says of the checkpoint that its words are in the cells, and that the buffer has them (N.Check.now). The memory m of the first lane has the shown cells, the notes and the bottom frame as the cells have them. With the words of
# the checkpoint in it (Over of ./lanes_halts_memory.bend) it is a memory for the whole buffer, and the clause of the state holds with it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Lh
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Link/proofs/rel.bend as Lr
import ./lanes_state.bend as S
import ./lanes_apart.bend as Ap
import ./lanes_words.bend as Lw
import ./lanes_now.bend as N
import ./lanes_sees.bend as Se
import ./lanes_ground.bend as E
import ./lanes_lists.bend as Li
import ./lanes_make_numbers.bend as Mn
import ./lanes_halt_numbers.bend as Hn
import ./lanes_halt_again.bend as Hg
import ./lanes_halts_memory.bend as Om
import ./lanes_records_stay.bend as Rs

def Mem() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

def Lanes() -> Data:
  List<&2, S.Lane>

# The checkpoint
# --------------

def up.to(+lo: Nat, +b: Nat, +h: Gc.Le(lo, b)) -> Gc.Le(b, Nat.add(Nat.sub(b, lo), lo)):
  %K.add.comm(lo, Nat.sub(b, lo)) : Gc.Le(b, _)
  %Equal.sym(Nat, Nat.add(lo, Nat.sub(b, lo)), b, K.le.sub(lo, b, h)) : Gc.Le(b, _)
  K.le.refl(b)

def held.at(+q: Ss.Fix, +n: Lr.Nums, +y: Rt.Layout, +two: Nat, +m: Mem(), +c: Mem(), +v: Mm.Buffers, +d: Ss.Call, +b: Nat, +t: Nat, h: Ss.Here, +a: Nat, +fw: U32, +ws: Mem(), +lt: S.Link.is(v, two, U32.add(G.At.back(), 4), S.Bytes(t)), +le: Gc.Le(t, b), +nb: Mn.Near(b), +bo: {Hp.Mem.words(2n, m, Rt.Bottom.frame()) == Hp.Mem.words(2n, c, Rt.Bottom.frame()) : Mem()},
  k: E.Kept(q, n, y, two, c, v, d, b, h, a, fw, ws), s: E.Sure(y, c, b, h, a, ws)) -> Gc.And(E.Kept(q, n, y, two, Om.Over(m, c, Rt.Layout.old(y), Nat.sub(t, Rt.Layout.old(y))), v, d, b, h, a, fw, ws), E.Sure(y, Om.Over(m, c, Rt.Layout.old(y), Nat.sub(t, Rt.Layout.old(y))), b, h, a, ws)):
  match h k s:
    case Ss.Here{+hm, Gc.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next}, +hg, +new, +old} Tuple{+t0, Tuple{+t1, Tuple{+t2, Tuple{+pl, Tuple{+wm, Tuple{+ti, Tuple{+al, Tuple{+go, Tuple{+r1, Tuple{+r2, Tuple{+r3, Tuple{+r4, Tuple{+t3, Tuple{+t4, Tuple{+t5, Tuple{+t6, Tuple{+was, +en}}}}}}}}}}}}}}}}}
      Tuple{Tuple{+s1, Tuple{+s2, +s3}}, Tuple{+bot, +none}}:
      +lo = Rt.Layout.old(y)
      +ln = List.length(&2, Nt.Wd, ws)
      +e = {Li.bytes.one(top, t, Hn.near.up(top, b, r4, nb), Hn.near.up(t, b, le, nb), Hg.link.same(v, two, U32.add(G.At.back(), 4), S.Bytes(top), S.Bytes(t), t5, lt)) : {top == t : Nat}}
      +o = Om.Over(m, c, lo, Nat.sub(top, lo))
      +in = {Om.inner(m, c, lo, Nat.sub(top, lo)) : {Hp.Mem.words(Nat.sub(top, lo), o, lo) == Hp.Mem.words(Nat.sub(top, lo), c, lo) : Mem()}}
      +ot = {K.le.trans(lo, a, top, s1, K.le.trans(a, Nat.add(ln, a), top, K.le.right(ln, a), s2)) : Gc.Le(lo, top)}
      +ww = {E.part(ln, Nat.sub(top, lo), c, o, lo, a, in, s1, K.le.trans(Nat.add(ln, a), top, Nat.add(Nat.sub(top, lo), lo), s2, up.to(lo, top, ot))) : {Hp.Mem.words(ln, o, a) == Hp.Mem.words(ln, c, a) : Mem()}}
      %e : Gc.And(E.Kept(q, n, y, two, Om.Over(m, c, lo, Nat.sub(_, lo)), v, d, b, Ss.Here{hm, Gc.Regs{hp, lim, from, to, top, full, end, next}, hg, new, old}, a, fw, ws), E.Sure(y, Om.Over(m, c, lo, Nat.sub(_, lo)), b, Ss.Here{hm, Gc.Regs{hp, lim, from, to, top, full, end, next}, hg, new, old}, a, ws))
      ((t0, (t1, (t2, (pl, (Equal.trans(Mem(), ws, Hp.Mem.words(ln, c, a), Hp.Mem.words(ln, o, a), wm, Equal.sym(Mem(), Hp.Mem.words(ln, o, a), Hp.Mem.words(ln, c, a), ww)), (ti, (al, (go, (r1, (r2, (r3, (r4, (t3, (t4, (t5, (t6, (Equal.trans(Mem(), Hp.Mem.words(Nat.sub(top, lo), o, lo), Hp.Mem.words(Nat.sub(top, lo), c, lo), Hp.Mem.words(Nat.sub(top, lo), hm, lo), in, was), en))))))))))))))))),
        ((s1, (s2, s3)), (Equal.trans(Mem(), Hp.Mem.words(2n, o, Rt.Bottom.frame()), Hp.Mem.words(2n, c, Rt.Bottom.frame()), Hp.Mem.words(2n, hm, Rt.Bottom.frame()), Om.spot(2n, Rt.Bottom.frame(), m, c, lo, Nat.sub(top, lo), bo), bot), none)))

def held(g: N.Prog, +q: Ss.Fix, +m: Mem(), +c: Mem(), +v: Mm.Buffers, +d: Ss.Call, +b: Nat, +t: Nat, +lt: S.Link.is(v, N.Prog.two(g), U32.add(G.At.back(), 4), S.Bytes(t)), +le: Gc.Le(t, b), +nb: Mn.Near(b), +bo: {Hp.Mem.words(2n, m, Rt.Bottom.frame()) == Hp.Mem.words(2n, c, Rt.Bottom.frame()) : Mem()}, h: E.Held(g, q, c, v, d, b)) ->
  E.Held(g, q, Om.Over(m, c, Rt.Layout.old(N.Prog.layout(g)), Nat.sub(t, Rt.Layout.old(N.Prog.layout(g)))), v, d, b):
  match g lt h:
    case N.Prog{_, +n, +y, _, +two, _} +l0 Tuple{+h0, Tuple{+a, Tuple{+fw, Tuple{+ws, Tuple{k, s}}}}}:
      (h0, (a, (fw, (ws, held.at(q, n, y, two, m, c, v, d, b, t, h0, a, fw, ws, l0, le, nb, bo, k, s)))))

# The shown cells before it
# -------------------------

def low.pick(p: Bool, +a: Nat, +n: Nat, +ls: Spots(), +m: Mem(), +k: Mem(), e: {Hp.Mem.words(n, k, a) == Hp.Mem.words(n, m, a) : Mem()}, t: Hp.Spots.same(ls, m, k)) -> Hp.Spots.same(Bool.pick(Spots(), p, Con{Gc.Spot{a, n}, ls}, ls), m, k):
  match p:
    case True{}:
      (e, t)
    case False{}:
      t

def low(ps: Spots(), +b: Nat, +m: Mem(), +k: Mem(), h: Hp.Spots.same(ps, m, k)) -> Hp.Spots.same(N.Shown.low(ps, b), m, k):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{e, t}:
      low.pick(Nat.is_le(Nat.add(n, a), b), a, n, N.Shown.low(rest, b), m, k, e, low(rest, b, m, k, t))

def others(+y: Rt.Layout, +b: Nat, +c: Mem(), +k: Mem(), +shown: Spots(), +notes: Spots(), ss: Lanes(), h: N.Others.past(y, b, S.Cells{c, shown, notes, ss})) -> N.Others.past(y, b, S.Cells{k, shown, notes, ss}):
  match ss h:
    case Nil{} h0:
      h0
    case Con{_, _} h0:
      h0

def kept(+y: Rt.Layout, +d: Ss.Call, +b: Nat, +mo: U32, +c: Mem(), +k: Mem(), +shown: Spots(), +notes: Spots(), +ss: Lanes(), +sm: Hp.Spots.same(shown, c, k), +bo: {Hp.Mem.words(2n, k, Rt.Bottom.frame()) == Hp.Mem.words(2n, c, Rt.Bottom.frame()) : Mem()}, h: N.Check.kept(y, Some{d}, b, mo, S.Cells{c, shown, notes, ss})) -> N.Check.kept(y, Some{d}, b, mo, S.Cells{k, shown, notes, ss}):
  (a, (sd, (cl, (rl, ot)))) = h
  +ls = {low(shown, b, c, k, sm) : Hp.Spots.same(N.Shown.low(shown, b), c, k)}
  (a, (sd, (Lh.closed.stay(N.Shown.low(shown, b), N.Shown.low(shown, b), c, k, (ls, bo), ls, cl), (rl, others(y, b, c, k, shown, notes, ss, ot)))))

# The clause of the state
# -----------------------

def told(g: N.Prog, +d: Ss.Call, +m: Mem(), +c: Mem(), +shown: Spots(), +notes: Spots(), +ss: Lanes(), +v: Mm.Buffers, +mo: U32, +b: Nat, +t: Nat, +lt: S.Link.is(v, N.Prog.two(g), U32.add(G.At.back(), 4), S.Bytes(t)), +le: Gc.Le(t, b), w: Lw.Words(Hp.Mem.words(Nat.sub(t, Rt.Layout.old(N.Prog.layout(g))), c, Rt.Layout.old(N.Prog.layout(g))), N.Prog.nums(g), N.Prog.marks(g), v, 1, Rt.Layout.old(N.Prog.layout(g)))) ->
  N.Check.told(Some{d}, g, S.Cells{Om.Over(m, c, Rt.Layout.old(N.Prog.layout(g)), Nat.sub(t, Rt.Layout.old(N.Prog.layout(g)))), shown, notes, ss}, v, mo, b):
  match g lt w:
    case N.Prog{_, +n, +y, _, +two, +ms} l0 w0:
      (t, (l0, (le, (%Equal.sym(Mem(), Hp.Mem.words(Nat.sub(t, Rt.Layout.old(y)), Om.Over(m, c, Rt.Layout.old(y), Nat.sub(t, Rt.Layout.old(y))), Rt.Layout.old(y)), Hp.Mem.words(Nat.sub(t, Rt.Layout.old(y)), c, Rt.Layout.old(y)), Om.inner(m, c, Rt.Layout.old(y), Nat.sub(t, Rt.Layout.old(y)))) : Lw.Words(_, n, ms, v, 1, Rt.Layout.old(y)); w0))))
