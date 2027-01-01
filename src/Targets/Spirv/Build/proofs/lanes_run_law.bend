# The run of Rt.run keeps Quiet
# =============================
#
# LAW whole: Run.run.law of ./lanes_x2_runs.bend, with no premise. What a lane has at the start of Rt.run (Inputs) is what LEMMA run of ./lanes_run_kept.bend asks: its two shut words are below the first cell, and not among the first four words.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../Compiler/Runtime/proofs/lane_whole.bend as W
import ../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../Compiler/Runtime/proofs/lane_gather.bend as G
import ../../../../Compiler/Select/proofs/run_open.bend as Op
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/turn_begin.bend as Tb
import ../../../../Compiler/Select/proofs/own/deep.bend as Dd
import ../../../../Compiler/Select/proofs/own/last.bend as Ls
import ../../../../Compiler/Select/proofs/own/last_alloc.bend as Lo
import ../../../../Compiler/Select/proofs/own/last_runs.bend as Lr
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ins_walk.bend as Wk
import ../../Link/proofs/lane_ways.bend as Wa
import ../../Link/proofs/ruled_ins_hop.bend as Hr
import ../../Link/proofs/ruled_ins_walk.bend as Wr
import ../../Machine/proofs/host/model.bend as Md
import ../../Model/shared/memory.bend as Mm
import ./lane_done_way.bend as Dl
import ./lane_first.bend as Lf
import ./lane_last.bend as La
import ./lane_run_way.bend as Rw
import ./lanes_block.bend as Bl
import ./lanes_done_parts.bend as Dp
import ./lanes_now.bend as N
import ./lanes_run_free.bend as Fr
import ./lanes_run_input.bend as Ri
import ./lanes_run_kept.bend as Kp
import ./lanes_run_legs.bend as Rl
import ./lanes_run_turn.bend as Rn
import ./lanes_x2.bend as X
import ./lanes_x2_laws.bend as L
import ./lanes_x2_runs.bend as Rs

def Words() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

# The two words
# -------------

def Two(+a: Nat, +b: Nat) -> Ck.Spans():
  [Ck.Span{a, 1n}, Ck.Span{b, 1n}]

# what ./lanes_run_kept.bend asks of them, when the cells start at s
def Apart(+sh: Ck.Spans(), +s: Nat) -> Data:
  Gc.And({Ck.In(sh, 2n) == False{} : Bool}, Gc.And({Ck.In(sh, 3n) == False{} : Bool}, Ri.Under(sh, s)))

def back(+w: Nat, +k: Nat) -> {w == Nat.sub(Nat.add(w, k), k) : Nat}:
  %K.add.comm(k, w) : {w == Nat.sub(_, k) : Nat}
  Equal.sym(Nat, Nat.sub(Nat.add(k, w), k), w, K.sub.add(k, w))

def three(k: Nat) -> {Ck.In(Two(4n+k, 3n+Nat.add(k, 960n)), 3n) == False{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+_:
      {==}

def low(+k: Nat) -> Gc.Le(5n+k, 4n+Nat.add(k, 960n)):
  %K.add.comm(960n, k) : Gc.Le(5n+k, 4n+_)
  K.le.right(959n, k)

def apart.at(+k: Nat) -> Apart(Two(Nat.sub(Nat.add(4n+k, 960n), 960n), Nat.sub(Nat.add(4n+k, 960n), 1n)), Nat.add(4n+k, 960n)):
  %back(4n+k, 960n) : Apart(Two(_, 3n+Nat.add(k, 960n)), 4n+Nat.add(k, 960n))
  ({==}, (three(k), (low(k), (K.le.refl(4n+Nat.add(k, 960n)), Unit{}))))

def apart(w: Nat, +s: Nat, +e: {Nat.add(w, 960n) == s : Nat}, +four: Gc.Le(4n, w)) -> Apart(Two(Nat.sub(s, 960n), Nat.sub(s, 1n)), s):
  match w e four:
    case 0n _ h:
      K.ff(Apart(Two(Nat.sub(s, 960n), Nat.sub(s, 1n)), s), h)
    case 1n+0n _ h:
      K.ff(Apart(Two(Nat.sub(s, 960n), Nat.sub(s, 1n)), s), h)
    case 2n+0n _ h:
      K.ff(Apart(Two(Nat.sub(s, 960n), Nat.sub(s, 1n)), s), h)
    case 3n+0n _ h:
      K.ff(Apart(Two(Nat.sub(s, 960n), Nat.sub(s, 1n)), s), h)
    case 4n+(+k) +e _:
      %e : Apart(Two(Nat.sub(_, 960n), Nat.sub(_, 1n)), _)
      apart.at(k)

# The lane
# --------

def starts(+l: Ls.Lane(), +y: Rt.Layout, +r: Gc.Regs, +new: Spots(), +old: Spots(), +w: Nat, +pg: Nat, h: Hp.Ex(Words(), m0 => {Ls.rec(l) == La.Rec(Bl.Space.places(Dp.Space.of(y, r, new, old)), Nil{}, w, m0, Dp.Eng(pg)) : Ls.Rec})) -> Kp.Starts(l, Rt.Layout.start(y)):
  (+m0, +e) = h
  Equal.cong(Ls.Rec, Nat, c => Lm.Start(Ls.Rec.q(c)), Ls.rec(l), La.Rec(Bl.Space.places(Dp.Space.of(y, r, new, old)), Nil{}, w, m0, Dp.Eng(pg)), e)

def four(-y: Rt.Layout, -l: Ls.Lane(), -us: Words(), -w: Nat, -most: Nat, h: Lc.Place(y, Ls.q(l), Gc.Lim.none{}, Ls.ks(l), us, w, most)) -> Gc.Le(4n, w):
  (_, (_, ((f, _), _))) = h
  f

def max.at(g: N.Prog, +x: Ss.Fix, +ds: List<&2, Nat>) -> {Dp.Max() == Md.Max(I.Env.most(Dp.Env(g, x, ds))) : Nat}:
  match g:
    case N.Prog{_, _, _, _, _, _}:
      {==}

def fuel(+n: Nat) -> {3n+n == Nat.add(2n+n, 1n) : Nat}:
  %K.add.comm(1n, 2n+n) : {3n+n == _ : Nat}
  {==}

def from.eq(+aim: Wk.Aim, +q: Ck.Rule, +n: Nat, +n2: Nat, +c: Nt.Ins, +ls: Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, e: {n == n2 : Nat}, h: Rl.From(aim, q, n, c, ls, s, fs)) -> Rl.From(aim, q, n2, c, ls, s, fs):
  %e : Rl.From(aim, q, _, c, ls, s, fs)
  h

# a run of a lane, to an aim
def kept(+y: Rt.Layout, +max: Nat, +l: Ls.Lane(), +us: Words(), +m: Words(), +r: Gc.Regs, +pg: Nat, +oks: List<&2, Bool>, +x: List<&2, Word(8n)>, +a: Nat, +fs: List<&2, Nt.Fun>, +q: Ck.Rule, +aim: Wk.Aim, on: Rl.From(aim, Rl.All(), 3n+Lf.Len(x), Tb.Run.code(), Tb.Run.locals(a, Lf.Len(x)), Ow.state(Lr.With(l, r, pg, us), m, r, Hp.Eng{pg, max, oks}), fs) -> Rl.From(aim, q, 3n+Lf.Len(x), Tb.Run.code(), Tb.Run.locals(a, Lf.Len(x)), Ow.state(Lr.With(l, r, pg, us), m, r, Hp.Eng{pg, max, oks}), fs),
  h: Wa.Natural(aim, Rw.N(x), Tb.Run.code(), Tb.Run.locals(a, Lf.Len(x)), Nt.State{m, Dl.Regs(r, us), pg, max, oks}, fs)) -> Wr.To(q, aim, Kp.Hops(q, Rw.N(x), Tb.Run.code(), Tb.Run.locals(a, Lf.Len(x)), Nt.State{m, Dl.Regs(r, us), pg, max, oks}, fs), fs):
  +c = Tb.Run.code()
  +ls = Tb.Run.locals(a, Lf.Len(x))
  +s = {Nt.State{m, Dl.Regs(r, us), pg, max, oks} : Nt.State}
  +n = {3n+Lf.Len(x) : Nat}
  +e = fuel(Lf.Len(x))
  Kp.hops(aim, q, Rw.N(x), c, ls, s, fs, from.eq(aim, q, n, Rw.N(x), c, ls, s, fs, e, on(from.eq(aim, Rl.All(), Rw.N(x), n, c, ls, s, fs, Equal.sym(Nat, n, Rw.N(x), e), Kp.natural(aim, Rw.N(x), c, ls, s, fs, h)))))

def whole.at(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +x: Dp.Bytes(), +xs: X.Bs(), +v: Mm.Buffers, +ds: List<&2, Nat>, +l: Ls.Lane(), +w: Nat, +us: Words(), +m: Words(), +r: Gc.Regs, +pg: Nat, +new: Spots(), +old: Spots(), +a: Nat, +t: L.Turn.at(z, X.Start(f, x), xs), +good: Ss.T(Op.Next.is_good(f)),
  +input: Dd.Input.is(Ls.at(l, r, pg), N.Prog.layout(X.Fixed.g(z)), Gc.Lim.none{}, Dp.Max(), Op.Next.tree(f), x, a, Hp.Turned.goes{[Nt.Wd.adr{a}], m, r, Dp.Eng(pg), new, old}), +ew: {Nat.add(w, 960n) == Rt.Layout.start(N.Prog.layout(X.Fixed.g(z))) : Nat}, +b: Kp.Starts(l, Rt.Layout.start(N.Prog.layout(X.Fixed.g(z)))),
  +fine: Gc.Layout.fine(N.Prog.layout(X.Fixed.g(z))), +linked: Gc.Funs.in(W.Funs(N.Prog.layout(X.Fixed.g(z))), I.Env.fs(Dp.Env(X.Fixed.g(z), X.Fixed.x(z), ds))), ap: Apart(Two(Nat.sub(Rt.Layout.start(N.Prog.layout(X.Fixed.g(z))), 960n), Nat.sub(Rt.Layout.start(N.Prog.layout(X.Fixed.g(z))), 1n)), Rt.Layout.start(N.Prog.layout(X.Fixed.g(z)))),
  +oks: List<&2, Bool>, +aim: Wk.Aim, +fit: Rn.Fit(aim, f), h: Wa.Natural(aim, Rw.N(x), Tb.Run.code(), Tb.Run.locals(a, Lf.Len(x)), I.St.nt(I.St{m, Dl.Regs(r, us), pg}, Dp.Env(X.Fixed.g(z), X.Fixed.x(z), ds), oks), I.Env.fs(Dp.Env(X.Fixed.g(z), X.Fixed.x(z), ds)))) ->
  Wr.To(Rs.Quiet(N.Prog.layout(X.Fixed.g(z))), aim, Hr.HopRun(Rs.Quiet(N.Prog.layout(X.Fixed.g(z))), Rw.N(x), Tb.Run.code(), Tb.Run.locals(a, Lf.Len(x)), I.St{m, Dl.Regs(r, us), pg}, Dp.Env(X.Fixed.g(z), X.Fixed.x(z), ds), oks), I.Env.fs(Dp.Env(X.Fixed.g(z), X.Fixed.x(z), ds))):
  (+o2, (+o3, +u)) = ap
  +y = N.Prog.layout(X.Fixed.g(z))
  +s = Rt.Layout.start(y)
  +ev = Dp.Env(X.Fixed.g(z), X.Fixed.x(z), ds)
  +fs = I.Env.fs(ev)
  +em = max.at(X.Fixed.g(z), X.Fixed.x(z), ds)
  +c = Tb.Run.code()
  +ls = Tb.Run.locals(a, Lf.Len(x))
  %em : Wr.To(Rs.Quiet(y), aim, Kp.Hops(Rs.Quiet(y), Rw.N(x), c, ls, Nt.State{m, Dl.Regs(r, us), pg, _, oks}, fs), fs)
  kept(y, Dp.Max(), l, us, m, r, pg, oks, x, a, fs, Rs.Quiet(y), aim,
    Kp.run(l, y, fine, Dp.Max(), us, fs, linked, m, r, Hp.Eng{pg, Dp.Max(), oks}, new, old, f, good, x, a, [Nt.Wd.adr{a}], input, Two(Nat.sub(s, 960n), Nat.sub(s, 1n)), Some{Nil{}}, True{}, o2, o3, s, b, u, Fr.free(z, f, x, xs, t), aim, fit),
    (%Equal.sym(Nat, Dp.Max(), Md.Max(I.Env.most(ev)), em) : Wa.Natural(aim, Rw.N(x), c, ls, Nt.State{m, Dl.Regs(r, us), pg, _, oks}, fs); h))

def whole.of(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +x: Dp.Bytes(), +xs: X.Bs(), +v: Mm.Buffers, +ds: List<&2, Nat>, +l: Ls.Lane(), +w: Nat, +us: Words(), +m: Words(), +r: Gc.Regs, +pg: Nat, +new: Spots(), +old: Spots(), +a: Nat, h: Rs.Inputs(z, f, x, xs, v, ds, l, w, us, m, r, pg, new, old, a)) -> Rs.Runs(z, f, x, ds, us, m, r, pg, a):
  (+t, (_, (+good, ((_, ((+ew, +er), ((+fine, (_, (+linked, (+place, _)))), _))), +input)))) = h
  +y = N.Prog.layout(X.Fixed.g(z))
  +oks => +aim => +fit => n => whole.at(z, f, x, xs, v, ds, l, w, us, m, r, pg, new, old, a, t, good, input, ew, starts(l, y, r, new, old, w, pg, er), fine, linked, apart(w, Rt.Layout.start(y), ew, four(y, l, us, w, G.Most(Dp.Eng(pg)), place)), oks, aim, fit, n)

# LAW
def whole() -> Rs.Run.run.law():
  +z => +f => +x => +xs => +v => +ds => +l => +w => +us => +m => +r => +pg => +new => +old => +a => h => whole.of(z, f, x, xs, v, ds, l, w, us, m, r, pg, new, old, a, h)
