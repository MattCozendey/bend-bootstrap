# After the first of two last stops: the memory
# ============================================
#
# A turn may have two stops. The first one leaves the checkpoint and the shown cells where they are and moves all else behind the next nursery (lanes_halt_ground.bend); then the program goes on in this nursery, and in the same turn comes
# into the second stop. Here: the memory after the first one is what the way into the second one asks for (Before of lanes_halt_plan.bend, Memory of lanes_halt_enter.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/gc_kept.bend as Ke
import ../../../../Compiler/Runtime/proofs/gc_went.bend as Gw
import ../../../../Compiler/Runtime/proofs/gc_list.bend as Li
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../Compiler/Runtime/proofs/lane_code.bend as Cd
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ../../../../Compiler/Runtime/proofs/lane_back.bend as Ba
import ../../../../Compiler/Runtime/proofs/lane_halted.bend as Hh
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as Rr
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/nums.bend as Nu
import ../../Link/proofs/frames.bend as Fm
import ../../Link/proofs/state.bend as Ls
import ../../Model/shared/memory.bend as Mm
import ./lanes_state.bend as S
import ./lanes_apart.bend as Ap
import ./lanes_now.bend as N
import ./lanes_make_numbers.bend as Mn
import ./lanes_make_common.bend as Mc
import ./lanes_halt_places.bend as P
import ./lanes_halt_trees.bend as T
import ./lanes_halt_plan.bend as Hp0
import ./lanes_halt_enter.bend as He
import ./lanes_halt_mid.bend as Hm1
import ./lanes_halt_memory.bend as Hm
import ./lanes_halt_after.bend as Af

def Spots() -> Data:
  List<&2, Gc.Spot>

def Words() -> Data:
  List<&2, Nt.Wd>

def Blks() -> Data:
  List<&2, A.Blk>

# What is known
# -------------

# The state of the stop, as T.Stop has it: the old space starts at the end b of the checkpoint, and the class c of the pieces gives the place z behind the next nursery
def Known(+y: Rt.Layout, +m: Words(), +shown: Spots(), +news: Spots(), +olds: Spots(), +start: Nat, +lim: Nat, +base: Nat, +b: Nat, +z: Nat, +gaps: Nat, +r: Gc.Regs, +p: Nat, +oks: List<&2, Bool>, +ds: Blks(), +xs: List<&2, S.Noted>, +c: U32, +k: Ss.Call, +d: Ss.Call, +ws: Words(), +x: Nat, +ys: Gc.Tree, +zs: Gc.Tree, +m1: Words(), +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g1: Hp.Eng, +cs: Spots(), +vs: Words(), +ys1: Gc.Tree, +zs1: Gc.Tree) -> Data:
  Gc.And(N.Halted.places(y, shown, news, olds, start, lim, base, b, z, gaps, r), Gc.And(N.Halted.watched(k, N.Call.word(k, ws), xs, m, shown, T.Space(start, lim, base, b, r, news, olds)),
    Gc.And(A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, U32.to_nat(Gc.Pages.most())), Gc.And({base == Rt.Layout.start(y) : Nat}, Gc.And(Gc.And(S.Yes(U32.is_lt(c, 4)), {z == Nat.add(N.Nursery.words(c), b) : Nat}), Gc.And(N.Halted.shown(Some{d}, y, shown, m),
      Gc.And(Gc.Le(Nat.add(Rt.Layout.spare(y), Rt.Layout.old(y)), b), Gc.Le(Rt.Layout.spare(y), N.Nursery.words(c)))))))))

# and the end of the collection, with its memory: x, ys and zs as in T.Got
def Ended(+y: Rt.Layout, +m: Words(), +shown: Spots(), +news: Spots(), +olds: Spots(), +start: Nat, +lim: Nat, +base: Nat, +b: Nat, +z: Nat, +gaps: Nat, +r: Gc.Regs, +p: Nat, +oks: List<&2, Bool>, +ds: Blks(), +xs: List<&2, S.Noted>, +c: U32, +k: Ss.Call, +d: Ss.Call, +ws: Words(), +x: Nat, +ys: Gc.Tree, +zs: Gc.Tree, +m1: Words(), +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g1: Hp.Eng, +cs: Spots(), +vs: Words(), +ys1: Gc.Tree, +zs1: Gc.Tree) -> Data:
  Gc.And(Gc.And(Gc.And(A.Rep(ds, Ss.Call.trees(k), ys), A.Rep(ds, T.Frames(xs), zs)), Gc.And(Lc.Sees.all(ys, m, news, olds, shown, ws), {x == 0n : Nat})),
    Ba.Landed(y, Rr.Places{start, lim, z}, Hh.None(), shown, P.First(base), x, m, T.Eng(p, oks), ws, ys, Lc.Keep(x, ys, zs), 0n, ds, m1, Gc.Regs{hp, l, from, to, top, full, end, next}, g1, cs, vs, ys1, zs1))

# THE STATEMENT: the nursery is the one at b, all cells of the lane are behind it, and there are no pieces. q: any page
def Goes(+y: Rt.Layout, +m: Words(), +shown: Spots(), +news: Spots(), +olds: Spots(), +start: Nat, +lim: Nat, +base: Nat, +b: Nat, +z: Nat, +gaps: Nat, +r: Gc.Regs, +p: Nat, +oks: List<&2, Bool>, +ds: Blks(), +xs: List<&2, S.Noted>, +c: U32, +k: Ss.Call, +d: Ss.Call, +ws: Words(), +x: Nat, +ys: Gc.Tree, +zs: Gc.Tree, +m1: Words(), +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g1: Hp.Eng, +cs: Spots(), +vs: Words(), +ys1: Gc.Tree, +zs1: Gc.Tree, +q: U32) -> Data:
  Gc.And(Hp0.Before(y, m1, shown, Nil{}, Nil{}, b, Nat.sub(z, Rt.Layout.spare(y)), base, z, b, Nat.sub(z, Rt.Layout.spare(y)), from, to, top, full, end, next, Nil{}, cs, b, 0n, Nil{}, q, c),
    He.Memory(y, m1, shown, Nil{}, Nil{}, b, Nat.sub(z, Rt.Layout.spare(y)), base, z, b, Nat.sub(z, Rt.Layout.spare(y)), from, to, top, full, end, next, Nil{}, cs, b, 0n, Nil{}, q, c, k, vs, Af.Noted.take(Cd.Keep(x, Gc.Tree.count(ys), Gc.Tree.count(zs)), xs)))

# The numbers
# -----------

def low.all(ks: Spots(), +b: Nat, h: Ap.Within(ks, 32n, b)) -> {ks == N.Shown.low(ks, b) : Spots()}:
  match ks h:
    case Nil{} _:
      {==}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{Tuple{_, +e}, r}:
      %Equal.sym(Bool, Nat.is_le(Nat.add(n, a), b), True{}, e) : {Con{Gc.Spot{a, n}, rest} == Bool.pick(Spots(), _, Con{Gc.Spot{a, n}, N.Shown.low(rest, b)}, N.Shown.low(rest, b)) : Spots()}
      %low.all(rest, b, r) : {Con{Gc.Spot{a, n}, rest} == Con{Gc.Spot{a, n}, _} : Spots()}
      {==}

# the end of a memory that the machine has
def end.near(+v: Mm.Buffers, +end: Nat, h: Hp.Ex(Nat, j => Gc.And({end == Nat.mul(j, Nt.Page.words()) : Nat}, Ls.Counts(True{}, v, 1, 16n, j)))) -> Mn.Near(end):
  (+j, (+e, (+q, (+le, (+lt, _))))) = h
  %Equal.sym(Nat, end, Nat.mul(j, Nt.Page.words()), e) : Mn.Near(_)
  %Equal.sym(Nat, Nat.mul(j, Nt.Page.words()), Mn.T(13n, j), Fm.mul.times2(13n, j)) : Mn.Near(_)
  Dou.times2.le(13n, j, U32.to_nat(65535), K.le.trans(j, q, U32.to_nat(65535), le, L.le.less(1n, q, U32.to_nat(65535), K.lt.le(q, Nu.n65536(), lt))))

def start.lim(+y: Rt.Layout, +ks: Spots(), +new: Spots(), +old: Spots(), +start: Nat, +lim: Nat, +base: Nat, +o: Nat, +z: Nat, +gaps: Nat, r: Gc.Regs, h: N.Halted.places(y, ks, new, old, start, lim, base, o, z, gaps, r)) ->
  Gc.And(Gc.Le(start, Nat.add(Rt.Layout.spare(y), lim)), Gc.And(Gc.Le(Nat.add(4n, S.Watch.words()), base), Gc.And(Ap.Within(ks, 32n, o), Hp.Spots.apart(ks, Nat.sub(base, S.Watch.words()), S.Watch.words())))):
  match r h:
    case Gc.Regs{_, _, _, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{Tuple{lb, Tuple{_, Tuple{_, Tuple{_, Tuple{sl, _}}}}}, Tuple{Tuple{_, wi}, wa}}}}:
      (sl, (lb, (wi, wa)))

# The cells
# ---------

def between.of(+y: Rt.Layout, +shown: Spots(), +base: Nat, +b: Nat, +z: Nat, +c: U32, +eb: {base == Rt.Layout.start(y) : Nat}, +lt: S.Yes(U32.is_lt(c, 4)), +ez: {z == Nat.add(N.Nursery.words(c), b) : Nat}, +ka: S.Yes(S.Spots.are_apart(shown)), +re: N.Shown.real(shown, y),
  +ob: Gc.Le(Nat.add(Rt.Layout.spare(y), Rt.Layout.old(y)), b), +sn: Gc.Le(Rt.Layout.spare(y), N.Nursery.words(c)), +start: Nat, +lim: Nat, h: Gc.And(Gc.Le(start, Nat.add(Rt.Layout.spare(y), lim)), Gc.And(Gc.Le(Nat.add(4n, S.Watch.words()), base), Gc.And(Ap.Within(shown, 32n, b), Hp.Spots.apart(shown, Nat.sub(base, S.Watch.words()), S.Watch.words()))))) ->
  Hm1.Between(y, shown, base, b, z, c):
  (_, (lb, (wi, wa))) = h
  ((ka, re), ((wi, wa), ((lb, eb), (ob, (ez, (sn, Mc.pieces.some(c, Mn.class(c, lt))))))))

def between(+y: Rt.Layout, +m: Words(), +shown: Spots(), +news: Spots(), +olds: Spots(), +start: Nat, +lim: Nat, +base: Nat, +b: Nat, +z: Nat, +gaps: Nat, +r: Gc.Regs, +p: Nat, +oks: List<&2, Bool>, +ds: Blks(), +xs: List<&2, S.Noted>, +c: U32, +k: Ss.Call, +d: Ss.Call, +ws: Words(), +x: Nat, +ys: Gc.Tree, +zs: Gc.Tree, +m1: Words(), +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g1: Hp.Eng, +cs: Spots(), +vs: Words(), +ys1: Gc.Tree, +zs1: Gc.Tree, h: Known(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1)) -> Hm1.Between(y, shown, base, b, z, c):
  (pl, (_, (_, (+eb, ((+lt, +ez), (((+ka, _), +re), (+ob, +sn))))))) = h
  between.of(y, shown, base, b, z, c, eb, lt, ez, ka, re, ob, sn, start, lim, start.lim(y, shown, news, olds, start, lim, base, b, z, gaps, r, pl))

def begins(+y: Rt.Layout, +m: Words(), +shown: Spots(), +news: Spots(), +olds: Spots(), +start: Nat, +lim: Nat, +base: Nat, +b: Nat, +z: Nat, +gaps: Nat, +r: Gc.Regs, +p: Nat, +oks: List<&2, Bool>, +ds: Blks(), +xs: List<&2, S.Noted>, +c: U32, +k: Ss.Call, +d: Ss.Call, +ws: Words(), +x: Nat, +ys: Gc.Tree, +zs: Gc.Tree, +m1: Words(), +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g1: Hp.Eng, +cs: Spots(), +vs: Words(), +ys1: Gc.Tree, +zs1: Gc.Tree, h: Known(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1)) -> Gc.Le(start, Nat.add(Rt.Layout.spare(y), lim)):
  (pl, _) = h
  L.fst(Gc.Le(start, Nat.add(Rt.Layout.spare(y), lim)), Gc.And(Gc.Le(Nat.add(4n, S.Watch.words()), base), Gc.And(Ap.Within(shown, 32n, b), Hp.Spots.apart(shown, Nat.sub(base, S.Watch.words()), S.Watch.words()))), start.lim(y, shown, news, olds, start, lim, base, b, z, gaps, r, pl))

def left(+y: Rt.Layout, +m: Words(), +shown: Spots(), +news: Spots(), +olds: Spots(), +start: Nat, +lim: Nat, +base: Nat, +b: Nat, +z: Nat, +gaps: Nat, +r: Gc.Regs, +p: Nat, +oks: List<&2, Bool>, +ds: Blks(), +xs: List<&2, S.Noted>, +c: U32, +k: Ss.Call, +d: Ss.Call, +ws: Words(), +x: Nat, +ys: Gc.Tree, +zs: Gc.Tree, +m1: Words(), +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g1: Hp.Eng, +cs: Spots(), +vs: Words(), +ys1: Gc.Tree, +zs1: Gc.Tree, +sl: Gc.Le(start, Nat.add(Rt.Layout.spare(y), lim)), h: Ended(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1)) -> Hm1.Left(z, from, to, top, full, end, next, cs):
  (_, (((fi, tp), _), _)) = h
  Hm1.left(y, Rr.Places{start, lim, z}, hp, l, from, to, top, full, end, next, cs, sl, fi, tp)

# The words of the call, and the watched frames
# ---------------------------------------------

def known.at(+y: Rt.Layout, +m: Words(), +shown: Spots(), +news: Spots(), +olds: Spots(), +start: Nat, +lim: Nat, +base: Nat, +b: Nat, +z: Nat, +gaps: Nat, +r: Gc.Regs, +ds: Blks(), +xs: List<&2, S.Noted>, +k: Ss.Call, +ws: Words(), +ys: Gc.Tree, +zs: Gc.Tree, +m1: Words(), +cs: Spots(), +vs: Words(), +x: Nat, +ss: Gw.Steps(), +ys1: Gc.Tree, +zs1: Gc.Tree,
  +fw: Gc.Le(List.length(&2, S.Noted, xs), 24n), +nf: N.Noted.fine(xs, k, 0n), +wt: N.Watched.at(S.Watched.noted(xs), m, S.Lay{news, olds}, shown, Nat.add(Nat.sub(base, 959n), 0n), N.Call.word(k, ws), List.length(&2, Fl.Frame, S.Call.frames(k))), +fl: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, U32.to_nat(Gc.Pages.most())), +ry: A.Rep(ds, Ss.Call.trees(k), ys), +rz: A.Rep(ds, T.Frames(xs), zs), +se: Lc.Sees.all(ys, m, news, olds, shown, ws),
  h: Gc.And(Gc.Le(start, Nat.add(Rt.Layout.spare(y), lim)), Gc.And(Gc.Le(Nat.add(4n, S.Watch.words()), base), Gc.And(Ap.Within(shown, 32n, b), Hp.Spots.apart(shown, Nat.sub(base, S.Watch.words()), S.Watch.words()))))) -> Af.Known(k, ds, U32.to_nat(Gc.Pages.most()), K.le.refl(U32.to_nat(Gc.Pages.most())), m, m1, news, olds, shown, shown, cs, ws, vs, base, x, ss, xs, ys, zs, ys1, zs1):
  (_, (+lb, _)) = h
  ((fl, (lb, fw)), ((ry, se), (rz, (nf, {(%T.watch.first(base, lb) : N.Watched.at(S.Watched.noted(xs), m, S.Lay{news, olds}, shown, _, N.Call.word(k, ws), List.length(&2, Fl.Frame, S.Call.frames(k))); wt) : N.Watched.at(S.Watched.noted(xs), m, S.Lay{news, olds}, shown, 1n+P.First(base), N.Call.word(k, ws), List.length(&2, Fl.Frame, S.Call.frames(k)))}))))

def known.of(+y: Rt.Layout, +m: Words(), +shown: Spots(), +news: Spots(), +olds: Spots(), +start: Nat, +lim: Nat, +base: Nat, +b: Nat, +z: Nat, +gaps: Nat, +r: Gc.Regs, +p: Nat, +oks: List<&2, Bool>, +ds: Blks(), +xs: List<&2, S.Noted>, +c: U32, +k: Ss.Call, +d: Ss.Call, +ws: Words(), +x: Nat, +ys: Gc.Tree, +zs: Gc.Tree, +m1: Words(), +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g1: Hp.Eng, +cs: Spots(), +vs: Words(), +ys1: Gc.Tree, +zs1: Gc.Tree, +ss: Gw.Steps(), h: Known(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1), e: Ended(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1)) -> Af.Known(k, ds, U32.to_nat(Gc.Pages.most()), K.le.refl(U32.to_nat(Gc.Pages.most())), m, m1, news, olds, shown, shown, cs, ws, vs, base, x, ss, xs, ys, zs, ys1, zs1):
  (pl, ((+nf, (((_, (_, (_, (_, +fw)))), _), +wt)), (+fl, _))) = h
  (((+ry, +rz), (+se, _)), _) = e
  known.at(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, ds, xs, k, ws, ys, zs, m1, cs, vs, x, ss, ys1, zs1, fw, nf, wt, fl, ry, rz, se, start.lim(y, shown, news, olds, start, lim, base, b, z, gaps, r, pl))

def ended.of(+y: Rt.Layout, +m: Words(), +shown: Spots(), +news: Spots(), +olds: Spots(), +start: Nat, +lim: Nat, +base: Nat, +b: Nat, +z: Nat, +gaps: Nat, +r: Gc.Regs, +p: Nat, +oks: List<&2, Bool>, +ds: Blks(), +xs: List<&2, S.Noted>, +c: U32, +k: Ss.Call, +d: Ss.Call, +ws: Words(), +x: Nat, +ys: Gc.Tree, +zs: Gc.Tree, +m1: Words(), +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g1: Hp.Eng, +cs: Spots(), +vs: Words(), +ys1: Gc.Tree, +zs1: Gc.Tree, +ss: Gw.Steps(), h: Ended(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1), +kp: Ke.Flat.kept(Nt.Mem.get(m1, Nt.Flat.at()), U32.to_nat(Gc.Pages.most()), ds, Li.Tree.app(ys, Lc.Keep(x, ys, zs)), Li.Tree.app(ys1, zs1)),
  +we: Gc.And(Lc.Went.all(ys, ss, m, ws, m1, vs), Gw.Went.at(Lc.Keep(x, ys, zs), ss, m, Gc.At.list{1n+P.First(base)}, m1, Gc.At.list{1n+P.First(base)}))) -> Af.Ended(k, ds, U32.to_nat(Gc.Pages.most()), K.le.refl(U32.to_nat(Gc.Pages.most())), m, m1, news, olds, shown, shown, cs, ws, vs, base, x, ss, xs, ys, zs, ys1, zs1):
  ((_, (_, lx)), ((_, (_, (_, (_, (_, (mk, (sz, sx))))))), _)) = h
  (kp, (we, ((sx, sz), (mk, lx))))

def held.at(+y: Rt.Layout, +m: Words(), +shown: Spots(), +news: Spots(), +olds: Spots(), +start: Nat, +lim: Nat, +base: Nat, +b: Nat, +z: Nat, +gaps: Nat, +r: Gc.Regs, +p: Nat, +oks: List<&2, Bool>, +ds: Blks(), +xs: List<&2, S.Noted>, +c: U32, +k: Ss.Call, +d: Ss.Call, +ws: Words(), +x: Nat, +ys: Gc.Tree, +zs: Gc.Tree, +m1: Words(), +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g1: Hp.Eng, +cs: Spots(), +vs: Words(), +ys1: Gc.Tree, +zs1: Gc.Tree, +ss: Gw.Steps(), +h: Known(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1), +e: Ended(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1), +kp: Ke.Flat.kept(Nt.Mem.get(m1, Nt.Flat.at()), U32.to_nat(Gc.Pages.most()), ds, Li.Tree.app(ys, Lc.Keep(x, ys, zs)), Li.Tree.app(ys1, zs1)),
  +we: Gc.And(Lc.Went.all(ys, ss, m, ws, m1, vs), Gw.Went.at(Lc.Keep(x, ys, zs), ss, m, Gc.At.list{1n+P.First(base)}, m1, Gc.At.list{1n+P.First(base)}))) -> Hm.Held(m1, k, vs, Af.Noted.take(Cd.Keep(x, Gc.Tree.count(ys), Gc.Tree.count(zs)), xs), shown, b, Nat.sub(z, Rt.Layout.spare(y)), base, z, Gc.Regs{b, Nat.sub(z, Rt.Layout.spare(y)), from, to, top, full, end, next}, Nil{}, cs):
  Af.after(k, ds, U32.to_nat(Gc.Pages.most()), K.le.refl(U32.to_nat(Gc.Pages.most())), m, m1, news, olds, shown, shown, cs, ws, vs, base, x, ss, xs, ys, zs, ys1, zs1, b, Nat.sub(z, Rt.Layout.spare(y)), z, Gc.Regs{b, Nat.sub(z, Rt.Layout.spare(y)), from, to, top, full, end, next}, known.of(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1, ss, h, e), ended.of(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1, ss, e, kp, we))

def held(+y: Rt.Layout, +m: Words(), +shown: Spots(), +news: Spots(), +olds: Spots(), +start: Nat, +lim: Nat, +base: Nat, +b: Nat, +z: Nat, +gaps: Nat, +r: Gc.Regs, +p: Nat, +oks: List<&2, Bool>, +ds: Blks(), +xs: List<&2, S.Noted>, +c: U32, +k: Ss.Call, +d: Ss.Call, +ws: Words(), +x: Nat, +ys: Gc.Tree, +zs: Gc.Tree, +m1: Words(), +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g1: Hp.Eng, +cs: Spots(), +vs: Words(), +ys1: Gc.Tree, +zs1: Gc.Tree, +h: Known(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1), +e: Ended(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1)) -> Hm.Held(m1, k, vs, Af.Noted.take(Cd.Keep(x, Gc.Tree.count(ys), Gc.Tree.count(zs)), xs), shown, b, Nat.sub(z, Rt.Layout.spare(y)), base, z, Gc.Regs{b, Nat.sub(z, Rt.Layout.spare(y)), from, to, top, full, end, next}, Nil{}, cs):
  (_, (_, (_, (_, (_, (_, (+kp, (+ss, +we)))))))) = e
  held.at(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1, ss, h, e, kp, we)

# The rest of the memory
# ----------------------

def closed.at(+shown: Spots(), +m: Words(), +m1: Words(), +b: Nat, +cl: Sh.Closed(shown, shown, m), +st: Sh.Stays(shown, m, m1), +wi: Ap.Within(shown, 32n, b)) -> Sh.Closed(N.Shown.low(shown, b), N.Shown.low(shown, b), m1):
  %low.all(shown, b, wi) : Sh.Closed(_, _, m1)
  Sh.closed.stay(shown, shown, m, m1, st, L.fst(Hp.Spots.same(shown, m, m1), {Hp.Mem.words(2n, m1, Rt.Bottom.frame()) == Hp.Mem.words(2n, m, Rt.Bottom.frame()) : Words()}, st), cl)

def within.of(+start: Nat, +sl: Nat, +base: Nat, +shown: Spots(), +b: Nat, h: Gc.And(Gc.Le(start, sl), Gc.And(Gc.Le(Nat.add(4n, S.Watch.words()), base), Gc.And(Ap.Within(shown, 32n, b), Hp.Spots.apart(shown, Nat.sub(base, S.Watch.words()), S.Watch.words()))))) -> Ap.Within(shown, 32n, b):
  (_, (_, (w, _))) = h
  w

def closed(+y: Rt.Layout, +m: Words(), +shown: Spots(), +news: Spots(), +olds: Spots(), +start: Nat, +lim: Nat, +base: Nat, +b: Nat, +z: Nat, +gaps: Nat, +r: Gc.Regs, +p: Nat, +oks: List<&2, Bool>, +ds: Blks(), +xs: List<&2, S.Noted>, +c: U32, +k: Ss.Call, +d: Ss.Call, +ws: Words(), +x: Nat, +ys: Gc.Tree, +zs: Gc.Tree, +m1: Words(), +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g1: Hp.Eng, +cs: Spots(), +vs: Words(), +ys1: Gc.Tree, +zs1: Gc.Tree, h: Known(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1), e: Ended(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1)) -> Sh.Closed(N.Shown.low(shown, b), N.Shown.low(shown, b), m1):
  (pl, (_, (_, (_, (_, (((_, +cl), _), _)))))) = h
  (_, (_, (_, (_, (_, (+st, _)))))) = e
  closed.at(shown, m, m1, b, cl, st, within.of(start, Nat.add(Rt.Layout.spare(y), lim), base, shown, b, start.lim(y, shown, news, olds, start, lim, base, b, z, gaps, r, pl)))

def flats(+y: Rt.Layout, +m: Words(), +shown: Spots(), +news: Spots(), +olds: Spots(), +start: Nat, +lim: Nat, +base: Nat, +b: Nat, +z: Nat, +gaps: Nat, +r: Gc.Regs, +p: Nat, +oks: List<&2, Bool>, +ds: Blks(), +xs: List<&2, S.Noted>, +c: U32, +k: Ss.Call, +d: Ss.Call, +ws: Words(), +x: Nat, +ys: Gc.Tree, +zs: Gc.Tree, +m1: Words(), +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g1: Hp.Eng, +cs: Spots(), +vs: Words(), +ys1: Gc.Tree, +zs1: Gc.Tree, e: Ended(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1)) -> Ah.Flats(m1, N.Pages.most()):
  (_, (_, (_, (_, (_, (_, ((+es, (f1, _)), _))))))) = e
  (es, f1)

def paged(+y: Rt.Layout, +m: Words(), +shown: Spots(), +news: Spots(), +olds: Spots(), +start: Nat, +lim: Nat, +base: Nat, +b: Nat, +z: Nat, +gaps: Nat, +r: Gc.Regs, +p: Nat, +oks: List<&2, Bool>, +ds: Blks(), +xs: List<&2, S.Noted>, +c: U32, +k: Ss.Call, +d: Ss.Call, +ws: Words(), +x: Nat, +ys: Gc.Tree, +zs: Gc.Tree, +m1: Words(), +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g1: Hp.Eng, +cs: Spots(), +vs: Words(), +ys1: Gc.Tree, +zs1: Gc.Tree, e: Ended(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1)) -> Hp.Ex(Nat, j => Gc.And({end == Nat.mul(j, N.Page.words()) : Nat}, Gc.And(Gc.Le(Rt.Layout.pages(y), j), Gc.Le(j, N.Pages.most())))):
  (_, ((_, (pg, (_, (py, _)))), (_, (_, ((+em, (_, (+lm, _))), _))))) = e
  (Hp.Eng.pages(g1), (pg, (py, {(%em : Gc.Le(Hp.Eng.pages(g1), _); lm) : Gc.Le(Hp.Eng.pages(g1), N.Pages.most())})))

# LEMMA: after a stop that is not the last one of its turn, the memory is ready for the next one
def goes(+y: Rt.Layout, +m: Words(), +shown: Spots(), +news: Spots(), +olds: Spots(), +start: Nat, +lim: Nat, +base: Nat, +b: Nat, +z: Nat, +gaps: Nat, +r: Gc.Regs, +p: Nat, +oks: List<&2, Bool>, +ds: Blks(), +xs: List<&2, S.Noted>, +c: U32, +k: Ss.Call, +d: Ss.Call, +ws: Words(), +x: Nat, +ys: Gc.Tree, +zs: Gc.Tree, +m1: Words(), +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g1: Hp.Eng, +cs: Spots(), +vs: Words(), +ys1: Gc.Tree, +zs1: Gc.Tree, +q: U32, +h: Known(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1), +e: Ended(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1), +ne: Mn.Near(end)) -> Goes(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1, q):
  (Hm1.again(y, m1, shown, base, b, z, from, to, top, full, end, next, cs, q, c, between(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1, h), left(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1, begins(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1, h), e), ne),
    (held(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1, h, e), (closed(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1, h, e), (flats(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1, e), paged(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1, e)))))
