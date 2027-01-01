# What the state says of a lane that is to show
# =============================================
#
# shape: the space of the lane, with its watched words and its register from as numbers. stand: its memory, its registers, its watched frames (At.fine and Held of ./lanes_more_news.bend).

import Base
import ./lanes_apart.bend as Ap
import ./lanes_due_places.bend as Dpl
import ./lanes_enter_state.bend as Ens
import ../../../../Compiler/Select/proofs/find.bend as Fi
import ./lanes_flag_quiet.bend as Fq
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./lanes_holds.bend as H
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ../../Link/proofs/rel.bend as Lr
import ./lanes_words.bend as Lw
import ../../Model/shared/memory.bend as Mm
import ./lanes_more_moved.bend as Mo2
import ./lanes_more_space.bend as Msp
import ./lanes_now.bend as N
import ./lanes_more_news.bend as Ne
import ../../../../Compiler/Native/impl.bend as Nt
import ./lanes_program.bend as Pr
import ../../../../Compiler/Runtime/impl.bend as Rt
import ./lanes_state.bend as S
import ../../Machine/proofs/slice.bend as Sc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ssp
import ../../tuning.bend as Tn
import ./lanes_watch.bend as Wa

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def Space(+start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots()) -> S.Space:
  Msp.Sp(start, lim, bb, old, hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next, new, olds)

def Shape(+s: S.Space) -> Data:
  Hp.Ex(Nat, start => Hp.Ex(Nat, lim => Hp.Ex(Nat, bb => Hp.Ex(Nat, old => Hp.Ex(Nat, hp => Hp.Ex(Nat, lr => Hp.Ex(Nat, fr => Hp.Ex(Nt.Wd, to => Hp.Ex(Nat, tp => Hp.Ex(Nat, full => Hp.Ex(Nat, en => Hp.Ex(Nt.Wd, next => Hp.Ex(H.Spots(), new => Hp.Ex(H.Spots(), olds => {s == Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds) : S.Space}))))))))))))))

def from.of(+y: Rt.Layout, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +lr: Nat, +from: Nt.Wd, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), h: S.Space.fit(y, S.Space{start, lim, base, old, Gc.Regs{hp, lr, from, to, tp, full, en, next}, S.Lay{new, olds}})) -> Gc.And(Gc.Le(Rt.Layout.start(y), base), {from == Nt.Wd.adr{Gc.Wd.place(from)} : Nt.Wd}):
  match h:
    case Tuple{+a, Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{+e, _}, _}}}}}}:
      (a, e)
    case Tuple{+a, Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{+e, _}, _}}}}}}}:
      (a, e)

def shape.join(+start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +base: Nat, +from: Nt.Wd, +eb: {Ne.Base(bb) == base : Nat}, +ef: {from == Nt.Wd.adr{fr} : Nt.Wd}) -> {S.Space{start, lim, base, old, Gc.Regs{hp, lr, from, to, tp, full, en, next}, S.Lay{new, olds}} == Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds) : S.Space}:
  %eb : {S.Space{start, lim, _, old, Gc.Regs{hp, lr, from, to, tp, full, en, next}, S.Lay{new, olds}} == Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds) : S.Space}
  %Equal.sym(Nt.Wd, from, Nt.Wd.adr{fr}, ef) : {S.Space{start, lim, Ne.Base(bb), old, Gc.Regs{hp, lr, _, to, tp, full, en, next}, S.Lay{new, olds}} == Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds) : S.Space}
  {==}

def shape.of(+y: Rt.Layout, +ly: Gc.Le(964n, Rt.Layout.start(y)), +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +lr: Nat, +from: Nt.Wd, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), h: Gc.And(Gc.Le(Rt.Layout.start(y), base), {from == Nt.Wd.adr{Gc.Wd.place(from)} : Nt.Wd})) -> Shape(S.Space{start, lim, base, old, Gc.Regs{hp, lr, from, to, tp, full, en, next}, S.Lay{new, olds}}):
  (+a, +e) = h
  +bb = Nat.sub(base, 960n)
  (start, (lim, (bb, (old, (hp, (lr, (Gc.Wd.place(from), (to, (tp, (full, (en, (next, (new, (olds, shape.join(start, lim, bb, old, hp, lr, Gc.Wd.place(from), to, tp, full, en, next, new, olds, base, from, K.le.sub(960n, base, K.le.trans(960n, 964n, base, {==}, K.le.trans(964n, Rt.Layout.start(y), base, ly, a))), e)))))))))))))))

# LEMMA
def shape(+y: Rt.Layout, +ey: {y == Tn.layout() : Rt.Layout}, s: S.Space, h: S.Space.fit(y, s)) -> Shape(s):
  match s h:
    case S.Space{+start, +lim, +base, +old, Gc.Regs{+hp, +lr, +from, +to, +tp, +full, +en, +next}, S.Lay{+new, +olds}} h:
      shape.of(y, (%Equal.sym(Rt.Layout, y, Tn.layout(), ey) : Gc.Le(964n, Rt.Layout.start(_)); {==}), start, lim, base, old, hp, lr, from, to, tp, full, en, next, new, olds, from.of(y, start, lim, base, old, hp, lr, from, to, tp, full, en, next, new, olds, h))

# The call
# --------

# what the state of a call says of the memory and of the registers
def Parts(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +l: Nat, +m: H.Mem(), +u: Bs(), +s: S.Space) -> Data:
  Gc.And(Lw.Words(m, n, ms, u, 1, 0n), Gc.And(S.Space.at(n, u, s), Gc.And(S.Space.is_tight(s), Gc.And(S.Arrays.at(l, n, u, m, s), N.Ground.frame(l, n, top, u)))))

def parts(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +l: Nat, +c: Ssp.Call, +w: Nt.Wd, x: S.Cpu, +u: Bs(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, h: N.Call.at(n, ms, top, l, c, w, x, u, S.Cells{m, shown, notes, ss}, s)) -> Parts(n, ms, top, l, m, u, s):
  match x h:
    case S.Cpu{_, _, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+wm, Tuple{+sa, Tuple{Tuple{+ti, _}, Tuple{+ar, Tuple{_, Tuple{_, Tuple{_, Tuple{+gf, _}}}}}}}}}}}}}}}}:
      (wm, (sa, (ti, (ar, gf))))

def Env(+y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +bs: Bs()) -> Data:
  Gc.And(Gc.And(Fi.Named(st, ps), {ms == Pr.Marks(y, st, ps) : Lw.Marks()}), Gc.And({y == Tn.layout() : Rt.Layout}, Gc.And(S.Cells.fine(y, S.Cells{m0, shown, notes, ss}), Gc.And(N.Spaces.order(ss, y), N.Cells.real(y, bs, S.Cells{m0, shown, notes, ss})))))

# the lane as Entries of ./lanes_more_news.bend wants it. v: what it sees before the pass, w: behind it without Show
def Z(+y: Rt.Layout, +n: Lr.Nums, +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +v: Bs(), +w: Bs(), +q: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots()) -> Ne.At:
  Ne.At{n, y, st, ps, w, v, m, q, start, lim, bb, old, hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next, new, olds, shown}

def Stand(+y: Rt.Layout, +n: Lr.Nums, +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +v: Bs(), +w: Bs(), +q: Nat, +l: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots()) -> Data:
  Gc.And(Ne.At.fine(Z(y, n, st, ps, m0, shown, notes, ss, m, v, w, q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds)), Msp.Out(y, q, l, ss, shown, start, lim, bb, old, hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next, new, olds))

# LEMMA
def stand(+y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +bs: Bs(), +m: H.Mem(), +v: Bs(), +w: Bs(), +u: Bs(), +q: Nat, +top: Nat, +l: Nat, +two: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +of: Ap.Of(ss, l, Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds)), +sm: Dpl.Small(q), +pg: Wa.Pages(bs, q), +vw: S.View.of(bs, l, two, w), +mv: Mo2.Moved(v, w, bb), +sb: Sc.Buffer.same(u, w, 1), h: Env(y, n, ms, st, ps, m0, shown, notes, ss, bs), g: Parts(n, ms, top, l, m, u, Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds))) -> Stand(y, n, st, ps, m0, shown, notes, ss, m, v, w, q, l, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds):
  ((+nd, +em), (+ey, (+cf, (+od, +re)))) = h
  (+wm, (_, (+ti, _))) = g
  +ou = {Msp.out(y, q, l, ss, shown, start, lim, bb, old, hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next, new, olds, sm, ey, Msp.has(y, l, Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds), m0, shown, notes, ss, bs, q, Dpl.small.fits(q, sm), pg, of, cf, od, re, ti)) : Msp.Out(y, q, l, ss, shown, start, lim, bb, old, hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next, new, olds)}
  (Msp.fine(y, n, ms, st, ps, m, q, l, ss, shown, start, lim, bb, old, hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next, new, olds, u, v, w, nd, em, sm, K.p2.fst(Wa.Pages(w, q), Sc.Buffer.same(bs, w, 1), Ens.pages.move(bs, l, two, w, q, pg, vw)), wm, sb, mv, ou), ou)
