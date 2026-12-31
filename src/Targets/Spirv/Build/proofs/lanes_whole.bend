# lanes: the memory of one lane after a collection, as Pieces.make asks for it
# ============================================================================
#
# Without a checkpoint Pieces.make shows the old cells, and they have to point only to such cells (Whole of lanes_make.bend). The state after a collection says where the cells are and what the words of the call and the watched
# frames hold. So the lane names only the old cells that these words reach (lanes_reached.bend): nothing in the memory or in the machine changes.
#
#   watched.to, watched.from  the watched frames as a list of words
#   whole                     all that names the old cells, with fewer of them

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Lh
import ../../../../Compiler/Runtime/proofs/lane_reached.bend as Rc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/rel_pure.bend as Pu
import ../../Model/shared/memory.bend as Mm
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_halt_trees.bend as T
import ./lanes_ground.bend as E
import ./lanes_checkpoint.bend as Ck
import ./lanes_make.bend as Mk
import ./lanes_reached.bend as Rd

# The watched frames
# ------------------

def Count(xs: List<&2, S.Frames()>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{_, rest}:
      1n+Count(rest)

def Words(+xs: List<&2, S.Frames()>, +m: H.Mem(), +a: Nat) -> H.Mem():
  Hp.Mem.words(Count(xs), m, a)

def word.to(+z: Gc.Tree, +m: H.Mem(), +olds: H.Spots(), +w: Nt.Wd, +none: H.Flat.none(m), h: S.Holds(m, S.Lay{Nil{}, olds}, Nil{}, z, w)) -> Ah.Holds(z, m, Nil{}, olds, w):
  Inl{(%K.app.nil(Gc.Spot, olds) : Gc.Holds.at(z, m, Nil{}, _, Gc.At.word{w}); Lh.sees.gc(z, m, Nil{}, olds, Nil{}, Unit{}, Gc.At.word{w}, T.sees(z, m, Nil{}, olds, Nil{}, Gc.At.word{w}, H.plain(m, S.Lay{Nil{}, olds}, Nil{}, z, w, none, h))))}

def watched.to(xs: List<&2, S.Frames()>, +m: H.Mem(), +olds: H.Spots(), +a: Nat, +none: H.Flat.none(m), h: S.Watched.at(xs, m, S.Lay{Nil{}, olds}, Nil{}, a)) -> Ah.Holds.all(T.Trees(xs), m, Nil{}, olds, Words(xs, m, a)):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+fs, +rest} Tuple{x, t}:
      (word.to(Re.Frames.tree(fs), m, olds, Nt.Mem.get(m, a), none, x), watched.to(rest, m, olds, 1n+a, none, t))

def watched.up(xs: List<&2, S.Frames()>, +m: H.Mem(), +olds: H.Spots(), +a: Nat, h: S.Holds.all(m, S.Lay{Nil{}, olds}, Nil{}, T.Trees(xs), Words(xs, m, a))) -> S.Watched.at(xs, m, S.Lay{Nil{}, olds}, Nil{}, a):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+fs, +rest} Tuple{x, t}:
      (x, watched.up(rest, m, olds, 1n+a, t))

def watched.from(+xs: List<&2, S.Frames()>, +m: H.Mem(), +olds: H.Spots(), +a: Nat, +none: H.Flat.none(m), h: Ah.Holds.all(T.Trees(xs), m, Nil{}, olds, Words(xs, m, a))) -> S.Watched.at(xs, m, S.Lay{Nil{}, olds}, Nil{}, a):
  watched.up(xs, m, olds, a, E.up.all(T.Trees(xs), m, Nil{}, olds, Words(xs, m, a), E.plain.all(T.Trees(xs), m, Nil{}, olds, Words(xs, m, a), none, Ah.all.each(T.Trees(xs), m, Nil{}, olds, Words(xs, m, a), h))))

# Where the cells are
# -------------------

def aged(+from: Nt.Wd, +to: Nt.Wd, +olds: H.Spots(), +hs: H.Spots(), +lo: Nat, +hi: Nat, h: Gc.Regs.aged(from, to, olds, lo, hi)) -> Gc.Regs.aged(from, to, Rc.Picked(olds, hs), lo, hi):
  (a, (b, c)) = h
  (a, (b, Rc.picked.aged(olds, hs, lo, hi, Gc.Wd.place(from), c)))

def within(+from: Nt.Wd, +to: Nt.Wd, +olds: H.Spots(), +lo: Nat, +hi: Nat, h: Gc.Regs.aged(from, to, olds, lo, hi)) -> Hp.Ex(Nat, x => Ap.Within(olds, lo, x)):
  (_, (_, c)) = h
  (hi, Ap.aged.within(olds, lo, hi, Gc.Wd.place(from), c))

def Alone(+m: H.Mem(), +notes: H.Spots(), +hp: Nat, +lim: Nat, +base: Nat, +old: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots()) -> S.Cells:
  S.Cells{m, Nil{}, notes, [S.Lane{0n, Ck.Before(hp, lim, base, old, hp, from, to, top, full, end, next, olds)}]}

def fine.within(+y: Rt.Layout, +m: H.Mem(), +notes: H.Spots(), +hp: Nat, +lim: Nat, +base: Nat, +old: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), h: S.Cells.fine(y, Alone(m, notes, hp, lim, base, old, from, to, top, full, end, next, olds))) -> Hp.Ex(Nat, x => Ap.Within(olds, old, x)):
  match h:
    case (((_, Inl{(_, (_, (_, (ag, _))))}), _), _):
      within(from, to, olds, old, top, ag)
    case (((_, Inr{(_, (_, (_, (_, (ag, _)))))}), _), _):
      within(from, to, olds, old, hp, ag)

def fine.picked(+y: Rt.Layout, +m: H.Mem(), +notes: H.Spots(), +hp: Nat, +lim: Nat, +base: Nat, +old: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), +hs: H.Spots(), h: S.Cells.fine(y, Alone(m, notes, hp, lim, base, old, from, to, top, full, end, next, olds))) ->
  S.Cells.fine(y, Alone(m, notes, hp, lim, base, old, from, to, top, full, end, next, Rc.Picked(olds, hs))):
  match h:
    case (((b, Inl{(l, (f, (s, (ag, t))))}), u), r):
      (((b, Inl{(l, (f, (s, (aged(from, to, olds, hs, old, top, ag), t))))}), u), r)
    case (((b, Inr{(l, (s, (o, (n, (ag, t)))))}), u), r):
      (((b, Inr{(l, (s, (o, (n, (aged(from, to, olds, hs, old, hp, ag), t)))))}), u), r)

def fit.picked(+y: Rt.Layout, r: Gc.Regs, +olds: H.Spots(), +hs: H.Spots(), h: Gc.Regs.fit(y, r, Nil{}, olds)) -> Gc.Regs.fit(y, r, Nil{}, Rc.Picked(olds, hs)):
  match r h:
    case Gc.Regs{+hp, _, +from, +to, +top, _, _, _} Inl{Tuple{l, Tuple{f, Tuple{s, Tuple{ag, t}}}}}:
      Inl{(l, (f, (s, (aged(from, to, olds, hs, Rt.Layout.old(y), top, ag), t))))}
    case Gc.Regs{+hp, _, +from, +to, _, _, _, _} Inr{Tuple{l, Tuple{n, Tuple{ag, t}}}}:
      Inr{(l, (n, (aged(from, to, olds, hs, Rt.Layout.old(y), hp, ag), t)))}

def tight.picked(q: Ss.Fix, +m: H.Mem(), +r: Gc.Regs, e: Hp.Eng, +olds: H.Spots(), +hs: H.Spots(), h: Ss.Here.tight(q, Ss.Here{m, r, e, Nil{}, olds})) -> Ss.Here.tight(q, Ss.Here{m, r, e, Nil{}, Rc.Picked(olds, hs)}):
  match q e h:
    case Ss.Fix{+y, _, _, _, _} Hp.Eng{_, _, _} Tuple{Tuple{Tuple{Tuple{g, Tuple{f, p}}, l}, fl}, rm}:
      ((((g, (fit.picked(y, r, olds, hs, f), p)), l), fl), rm)

# All of it
# ---------

# what the state says of the first lane alone that names its old cells: where they are, the call that goes on, and the watched frames xs, which are at the word at. Without a checkpoint the old cells point only to such ones
def Made(+g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +e: Hp.Eng, +m: H.Mem(), +notes: H.Spots(), +hp: Nat, +lim: Nat, +base: Nat, +old: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +fr: Nat, +fx: U32, +bs: Mm.Buffers, +xs: List<&2, S.Frames()>, +at: Nat, +olds: H.Spots()) -> Data:
  Gc.And(S.Cells.fine(N.Prog.layout(g), Alone(m, notes, hp, lim, base, old, from, to, top, full, end, next, olds)), Gc.And(Mk.Comes.now(g, q, c, e, m, Gc.Regs{hp, lim, from, to, top, full, end, next}, olds, fr, fx, bs),
    Gc.And(S.Watched.at(xs, m, S.Lay{Nil{}, olds}, Nil{}, at), Mk.Whole(None{}, N.Prog.layout(g), Alone(m, notes, hp, lim, base, old, from, to, top, full, end, next, olds), Ck.Before(hp, lim, base, old, hp, from, to, top, full, end, next, olds)))))

def whole.of(+g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +e: Hp.Eng, +m: H.Mem(), +notes: H.Spots(), +hp: Nat, +lim: Nat, +base: Nat, +old: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +fr: Nat, +fx: U32, +bs: Mm.Buffers, +xs: List<&2, S.Frames()>, +ta: Nat, +olds: H.Spots(), +a: Nat, +ws: H.Mem(), +eo: {old == Rt.Layout.old(N.Prog.layout(g)) : Nat}, +none: H.Flat.none(m),
  fi: S.Cells.fine(N.Prog.layout(g), Alone(m, notes, hp, lim, base, old, from, to, top, full, end, next, Rc.Picked(olds, Rd.Reach(Ss.Call.trees(c), ws, T.Trees(xs), Words(xs, m, ta), m)))),
  ha: Ls.Has(N.Prog.nums(g), Nt.Wd.adr{a}, bs, 0, fr), pl: Lr.Place.at(N.Prog.nums(g), Ss.Call.fn(c), fx), wm: {ws == Hp.Mem.words(List.length(&2, Nt.Wd, ws), m, a) : List<&2, Nt.Wd>},
  ti: Ss.Here.tight(q, Ss.Here{m, Gc.Regs{hp, lim, from, to, top, full, end, next}, e, Nil{}, Rc.Picked(olds, Rd.Reach(Ss.Call.trees(c), ws, T.Trees(xs), Words(xs, m, ta), m))}),
  go: Gc.And(N.Call.goes(c), Gc.And(Gc.Le(Rt.Layout.old(N.Prog.layout(g)), a), Gc.And(Gc.Le(Nat.add(List.length(&2, Nt.Wd, ws), a), top), Mk.Told(g, m, top, bs)))),
  r: Rd.Reached(m, Rc.Picked(olds, Rd.Reach(Ss.Call.trees(c), ws, T.Trees(xs), Words(xs, m, ta), m)), Ss.Call.trees(c), ws, T.Trees(xs), Words(xs, m, ta))) ->
    Hp.Ex(H.Spots(), o2 => Made(g, q, c, e, m, notes, hp, lim, base, old, from, to, top, full, end, next, fr, fx, bs, xs, ta, o2)):
  (h1, (h2, cl)) = r
  +o2 = {Rc.Picked(olds, Rd.Reach(Ss.Call.trees(c), ws, T.Trees(xs), Words(xs, m, ta), m)) : H.Spots()}
  (o2, (fi, ((a, (ws, (ha, (pl, (wm, (ti, (h1, go))))))), (watched.from(xs, m, o2, ta, none, h2), (eo, (none, cl))))))

def whole.in(+g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +e: Hp.Eng, +m: H.Mem(), +notes: H.Spots(), +hp: Nat, +lim: Nat, +base: Nat, +old: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +fr: Nat, +fx: U32, +bs: Mm.Buffers, +xs: List<&2, S.Frames()>, +ta: Nat, +olds: H.Spots(), +four: Gc.Le(4n, Rt.Layout.old(N.Prog.layout(g))), +eo: {old == Rt.Layout.old(N.Prog.layout(g)) : Nat}, +none: H.Flat.none(m),
  +fi: S.Cells.fine(N.Prog.layout(g), Alone(m, notes, hp, lim, base, old, from, to, top, full, end, next, olds)), cm: Mk.Comes.now(g, q, c, e, m, Gc.Regs{hp, lim, from, to, top, full, end, next}, olds, fr, fx, bs), wa: S.Watched.at(xs, m, S.Lay{Nil{}, olds}, Nil{}, ta), wi: Hp.Ex(Nat, x => Ap.Within(olds, old, x))) ->
    Hp.Ex(H.Spots(), o2 => Made(g, q, c, e, m, notes, hp, lim, base, old, from, to, top, full, end, next, fr, fx, bs, xs, ta, o2)):
  match cm wi:
    case Tuple{+a, Tuple{+ws, Tuple{ha, Tuple{pl, Tuple{wm, Tuple{ti, Tuple{al, go}}}}}}} Tuple{+x, +w}:
      +hs = {Rd.Reach(Ss.Call.trees(c), ws, T.Trees(xs), Words(xs, m, ta), m) : H.Spots()}
      whole.of(g, q, c, e, m, notes, hp, lim, base, old, from, to, top, full, end, next, fr, fx, bs, xs, ta, olds, a, ws, eo, none, fine.picked(N.Prog.layout(g), m, notes, hp, lim, base, old, from, to, top, full, end, next, olds, hs, fi), ha, pl, wm,
        tight.picked(q, m, Gc.Regs{hp, lim, from, to, top, full, end, next}, e, olds, hs, ti), go,
        Rd.reached(m, olds, Ss.Call.trees(c), ws, T.Trees(xs), Words(xs, m, ta), old, x, (%Equal.sym(Nat, old, Rt.Layout.old(N.Prog.layout(g)), eo) : Gc.Le(4n, _); four), w, none, H.pure.bare(Ss.Call.trees(c), Pu.call(c)), H.pure.bare(T.Trees(xs), T.trees.pure(xs)), al, watched.to(xs, m, olds, ta, none, wa)))

# LEMMA: the first lane is alone and nothing is shown, its old space is that of one lane, and there is no array. Then it is as Pieces.make asks, with the old cells that are needed
def whole(+g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +e: Hp.Eng, +m: H.Mem(), +notes: H.Spots(), +hp: Nat, +lim: Nat, +base: Nat, +old: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +fr: Nat, +fx: U32, +bs: Mm.Buffers, +xs: List<&2, S.Frames()>, +ta: Nat, +olds: H.Spots(), +four: Gc.Le(4n, Rt.Layout.old(N.Prog.layout(g))), +eo: {old == Rt.Layout.old(N.Prog.layout(g)) : Nat}, +none: H.Flat.none(m),
  +fi: S.Cells.fine(N.Prog.layout(g), Alone(m, notes, hp, lim, base, old, from, to, top, full, end, next, olds)), cm: Mk.Comes.now(g, q, c, e, m, Gc.Regs{hp, lim, from, to, top, full, end, next}, olds, fr, fx, bs), wa: S.Watched.at(xs, m, S.Lay{Nil{}, olds}, Nil{}, ta)) ->
    Hp.Ex(H.Spots(), o2 => Made(g, q, c, e, m, notes, hp, lim, base, old, from, to, top, full, end, next, fr, fx, bs, xs, ta, o2)):
  whole.in(g, q, c, e, m, notes, hp, lim, base, old, from, to, top, full, end, next, fr, fx, bs, xs, ta, olds, four, eo, none, fi, cm, wa, fine.within(N.Prog.layout(g), m, notes, hp, lim, base, old, from, to, top, full, end, next, olds, fi))
