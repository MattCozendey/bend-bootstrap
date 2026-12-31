# From one stop to the next
# =========================
#
# The state of a stop (Halted.memory of lanes_now.bend) and the end of its collection (leaves of lanes_halt_ground.bend) give what lanes_halt_between.bend and lanes_halt_again.bend take, when the stop is not the last one of its turn.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../Compiler/Runtime/proofs/lane_collected.bend as Cd
import ../../../../Compiler/Runtime/proofs/lane_halted.bend as Hh
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as Rr
import ../../../../Compiler/Runtime/proofs/lane_stopped.bend as Sd
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Link/proofs/rel.bend as Lr
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_make_numbers.bend as Mn
import ./lanes_halt_places.bend as P
import ./lanes_halt_trees.bend as T
import ./lanes_halt_ground.bend as Hg
import ./lanes_halt_between.bend as Hb

def Spots() -> Data:
  List<&2, Gc.Spot>

def Words() -> Data:
  List<&2, Nt.Wd>

def Blks() -> Data:
  List<&2, A.Blk>

# THE STATEMENT, for the end with the words: the class of the pieces is c, and the words of the checkpoint stay
def Joined(e: T.Stop, g: T.Got, o1: Cd.Out, +y: Rt.Layout, +two: Nat, +v: Mm.Buffers, +m: Words(), +k: Ss.Call, +d: Ss.Call, +ws: Words(), +oks: List<&2, Bool>) -> Data:
  match e g o1:
    case T.Stop{+shown, +news, +olds, +start, +lim, +base, _, +z, +gaps, +r, +p, +ds, +xs, +b, _} T.Got{+x, +ys, +zs, _} Cd.Out.goes{+m1, Gc.Regs{+hp, +l, +from, +to, +top, +full, +end, +next}, +g1, +cs, +vs, +ys1, +zs1}:
      Hp.Ex(U32, c => Gc.And(S.Link.is(v, two, G.At.class(), c), Gc.And(Hb.Known(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1), Gc.And(Hb.Ended(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1), Sh.Stays(Hg.Ground(y, b), m, m1)))))
    case _ _ Cd.Out.full{_, _, _, _}:
      Unit

# what lanes_halt_ground.bend says of the end o1
def Told(e: T.Stop, g: T.Got, +o1: Cd.Out, +y: Rt.Layout, +two: Nat, +v: Mm.Buffers, +m: Words(), +k: Ss.Call, +d: Ss.Call, +ws: Words(), +oks: List<&2, Bool>, +us: Words(), +vs0: Words(), +on: Bool) -> Data:
  match e g:
    case T.Stop{+shown, +news, +olds, +start, +lim, +base, +o, +z, +gaps, +r, +p, +ds, +xs, +b, +x0} T.Got{+x, +ys, +zs, +top0}:
      Gc.And(T.Got.is(T.Got{x, ys, zs, top0}, ds, k, xs, start, z, r, m, news, olds, shown, ws),
        Gc.And(Cd.Out.is(y, Rr.Places{start, lim, z}, Hh.None(), shown, us, vs0, Sd.Aim(y, 0n, z, top0, Hg.Ground(y, b), on), P.First(base), x, m, T.Eng(p, oks), ws, ys, zs, 0n, ds, o1), Hg.Left(x0, Hg.Ground(y, b), m, o1)))

def Stop.last(e: T.Stop) -> U32:
  match e:
    case T.Stop{_, _, _, _, _, _, _, _, _, _, _, _, _, _, +x0}:
      x0

def not.one(-X: Type, +x0: U32, +e: {x0 == 1 : U32}, +ne: {U32.is_eq(x0, 1) == False{} : Bool}) -> X:
  K.ff(X, Equal.sym(Bool, True{}, False{}, (%e : {U32.is_eq(_, 1) == False{} : Bool}; ne)))

def begins(+x0: U32, +y: Rt.Layout, +b: Nat, +shown: Spots(), +o: Nat, +z: Nat, +d: Ss.Call, +ne: {U32.is_eq(x0, 1) == False{} : Bool}, h: N.Halted.from(Some{d}, y, b, x0, shown, o, z)) -> {o == b : Nat}:
  match h:
    case Inl{Tuple{_, e}}:
      e
    case Inr{Tuple{+e, _}}:
      not.one({o == b : Nat}, x0, e, ne)

def Room(+v: Mm.Buffers, +two: Nat, +b: Nat, +z: Nat) -> Data:
  Hp.Ex(U32, c => Gc.And(S.Link.is(v, two, G.At.class(), c), Gc.And(S.Yes(U32.is_lt(c, 4)), {z == Nat.add(N.Nursery.words(c), b) : Nat})))

def room(+x0: U32, +v: Mm.Buffers, +two: Nat, +b: Nat, +z: Nat, +d: Ss.Call, +ne: {U32.is_eq(x0, 1) == False{} : Bool}, h: N.Halted.room(Some{d}, two, v, b, x0, z)) -> Room(v, two, b, z):
  match h:
    case Inl{+e}:
      not.one(Room(v, two, b, z), x0, e, ne)
    case Inr{g}:
      g

def stays(+x0: U32, +gd: Spots(), +m: Words(), +m1: Words(), +ne: {U32.is_eq(x0, 1) == False{} : Bool}, h: Gc.Alt({x0 == 1 : U32}, Sh.Stays(gd, m, m1))) -> Sh.Stays(gd, m, m1):
  match h:
    case Inl{+e}:
      not.one(Sh.Stays(gd, m, m1), x0, e, ne)
    case Inr{g}:
      g

# the spare words are fewer than those of the smallest nursery
def nursery.some(+c: U32, h: Mn.Class(c)) -> Gc.Le(64n, N.Nursery.words(c)):
  match h:
    case Inl{+e}:
      %Equal.sym(U32, c, 0, e) : Gc.Le(64n, N.Nursery.words(_))
      {==}
    case Inr{Inl{+e}}:
      %Equal.sym(U32, c, 1, e) : Gc.Le(64n, N.Nursery.words(_))
      {==}
    case Inr{Inr{Inl{+e}}}:
      %Equal.sym(U32, c, 2, e) : Gc.Le(64n, N.Nursery.words(_))
      {==}
    case Inr{Inr{Inr{+e}}}:
      %Equal.sym(U32, c, 3, e) : Gc.Le(64n, N.Nursery.words(_))
      {==}

def spare.fits(+y: Rt.Layout, +c: U32, +es: {Rt.Layout.spare(y) == 64n : Nat}, +lt: S.Yes(U32.is_lt(c, 4))) -> Gc.Le(Rt.Layout.spare(y), N.Nursery.words(c)):
  %Equal.sym(Nat, Rt.Layout.spare(y), 64n, es) : Gc.Le(_, N.Nursery.words(c))
  nursery.some(c, Mn.class(c, lt))

def joined(+y: Rt.Layout, +m: Words(), +shown: Spots(), +news: Spots(), +olds: Spots(), +start: Nat, +lim: Nat, +base: Nat, +b: Nat, +z: Nat, +gaps: Nat, +r: Gc.Regs, +p: Nat, +oks: List<&2, Bool>, +ds: Blks(), +xs: List<&2, S.Noted>, +c: U32, +k: Ss.Call, +d: Ss.Call, +ws: Words(), +x: Nat, +ys: Gc.Tree, +zs: Gc.Tree, +m1: Words(), +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g1: Hp.Eng, +cs: Spots(), +vs: Words(), +ys1: Gc.Tree, +zs1: Gc.Tree, +o: Nat, +x0: U32, +two: Nat, +v: Mm.Buffers, +es: {Rt.Layout.spare(y) == 64n : Nat}, +eo: {o == b : Nat}, +ob: Gc.Le(Nat.add(Rt.Layout.spare(y), Rt.Layout.old(y)), b), +pl: N.Halted.places(y, shown, news, olds, start, lim, base, o, z, gaps, r),
  +wt: N.Halted.watched(k, N.Call.word(k, ws), xs, m, shown, T.Space(start, lim, base, o, r, news, olds)), +fl: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, U32.to_nat(Gc.Pages.most())), +eb: {base == Rt.Layout.start(y) : Nat}, +sh: N.Halted.shown(Some{d}, y, shown, m), +en: Hb.Ended(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1), +st: Sh.Stays(Hg.Ground(y, b), m, m1),
  +cl: S.Link.is(v, two, G.At.class(), c), +lt: S.Yes(U32.is_lt(c, 4)), +ez: {z == Nat.add(N.Nursery.words(c), b) : Nat}) -> Gc.And(S.Link.is(v, two, G.At.class(), c), Gc.And(Hb.Known(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1), Gc.And(Hb.Ended(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1), Sh.Stays(Hg.Ground(y, b), m, m1)))):
  (cl, (((%eo : N.Halted.places(y, shown, news, olds, start, lim, base, _, z, gaps, r); pl), ((%eo : N.Halted.watched(k, N.Call.word(k, ws), xs, m, shown, T.Space(start, lim, base, _, r, news, olds)); wt), (fl, (eb, ((lt, ez), (sh, (ob, spare.fits(y, c, es, lt)))))))), (en, st)))

def with.room(+y: Rt.Layout, +m: Words(), +shown: Spots(), +news: Spots(), +olds: Spots(), +start: Nat, +lim: Nat, +base: Nat, +b: Nat, +z: Nat, +gaps: Nat, +r: Gc.Regs, +p: Nat, +oks: List<&2, Bool>, +ds: Blks(), +xs: List<&2, S.Noted>, +k: Ss.Call, +d: Ss.Call, +ws: Words(), +x: Nat, +ys: Gc.Tree, +zs: Gc.Tree, +m1: Words(), +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g1: Hp.Eng, +cs: Spots(), +vs: Words(), +ys1: Gc.Tree, +zs1: Gc.Tree, +o: Nat, +x0: U32, +two: Nat, +v: Mm.Buffers, +es: {Rt.Layout.spare(y) == 64n : Nat}, +eo: {o == b : Nat}, +ob: Gc.Le(Nat.add(Rt.Layout.spare(y), Rt.Layout.old(y)), b), +pl: N.Halted.places(y, shown, news, olds, start, lim, base, o, z, gaps, r),
  +wt: N.Halted.watched(k, N.Call.word(k, ws), xs, m, shown, T.Space(start, lim, base, o, r, news, olds)), +fl: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, U32.to_nat(Gc.Pages.most())), +eb: {base == Rt.Layout.start(y) : Nat}, +sh: N.Halted.shown(Some{d}, y, shown, m), en: @+c: U32 -> Hb.Ended(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1), +st: Sh.Stays(Hg.Ground(y, b), m, m1),
  h: Room(v, two, b, z)) -> Hp.Ex(U32, c => Gc.And(S.Link.is(v, two, G.At.class(), c), Gc.And(Hb.Known(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1), Gc.And(Hb.Ended(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1), Sh.Stays(Hg.Ground(y, b), m, m1))))):
  (+c, (+cl, (+lt, +ez))) = h
  (c, joined(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1, o, x0, two, v, es, eo, ob, pl, wt, fl, eb, sh, en(c), st, cl, lt, ez))

# LEMMA: from the state of the stop e and the end o1 of its collection
def join(e: T.Stop, g: T.Got, o1: Cd.Out, +y: Rt.Layout, +two: Nat, +v: Mm.Buffers, +m: Words(), +k: Ss.Call, +d: Ss.Call, +ws: Words(), +oks: List<&2, Bool>, +n: Lr.Nums, +us: Words(), +vs0: Words(), +on: Bool, +es: {Rt.Layout.spare(y) == 64n : Nat}, +ne: {U32.is_eq(Stop.last(e), 1) == False{} : Bool}, i: T.Stop.is(e, y, n, two, Some{d}, m, v), k0: T.Stop.kept(e, y, two, Some{d}, m, v, k, ws), t: Told(e, g, o1, y, two, v, m, k, d, ws, oks, us, vs0, on)) -> Joined(e, g, o1, y, two, v, m, k, d, ws, oks):
  match e g o1 ne i k0 t:
    case T.Stop{+shown, +news, +olds, +start, +lim, +base, +o, +z, +gaps, +r, +p, +ds, +xs, +b, +x0} T.Got{+x, +ys, +zs, +top0} Cd.Out.goes{+m1, Gc.Regs{+hp, +l, +from, +to, +top, +full, +end, +next}, +g1, +cs, +vs, +ys1, +zs1} +nx Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{fr, Tuple{_, ob}}}}}}
      Tuple{pl, Tuple{wt, Tuple{Tuple{_, Tuple{_, Tuple{_, fl}}}, Tuple{eb, Tuple{rm, sh}}}}} Tuple{Tuple{Tuple{lx, _}, Tuple{+rr, +se}}, Tuple{Tuple{+la, _}, lf}}:
      with.room(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1, o, x0, two, v, es, begins(x0, y, b, shown, o, z, d, nx, fr), ob, pl, wt, fl, eb, sh, +c => ((rr, (se, lx)), la), stays(x0, Hg.Ground(y, b), m, m1, nx, lf), room(x0, v, two, b, z, d, nx, rm))
    case T.Stop{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _} T.Got{_, _, _, _} Cd.Out.full{_, _, _, _} _ _ _ _:
      Unit{}
