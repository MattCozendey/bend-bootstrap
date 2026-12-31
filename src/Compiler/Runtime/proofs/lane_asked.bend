# collector of a lane: Rt.collect where memory is counted
# =======================================================
#
# collect.lane counts the words of all cells. The program knows only the trees of its roots: collect.asks needs no more. A frame that the machine watches is one of the frames
# of the call, the same cell and not another one with the same tree, so its cells are among those of the roots.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/nums.bend as Nu
import ../../Native/impl.bend as Nt
import ../../Native/proofs/view.bend as Nv
import ../../Select/impl.bend as Sel
import ./gc_slide.bend as Sl
import ../impl.bend as Rt
import ../lanes.bend as Rl
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./lane_major.bend as Mr
import ./gc_keep.bend as Kp
import ./gc_mem.bend as M
import ./gc_write.bend as Wr
import ./gc_marks.bend as Mk
import ./gc_sim.bend as Sm
import ./gc_fits.bend as Ft
import ./gc_list.bend as Li
import ./gc_copy.bend as Cp
import ./gc_back.bend as Bk
import ./gc_steps.bend as St
import ./gc_locals.bend as Lo
import ./gc_code.bend as Co
import ./gc_funs.bend as Fu
import ./gc_ensure.bend as En
import ./gc_reach.bend as Re
import ./gc_room.bend as Rm
import ./gc_major.bend as Mj
import ./gc_gather.bend as Ga
import ./gc_reserve.bend as Rs
import ./gc_tidy.bend as Ti
import ./gc_kept.bend as Ke
import ./gc_olds.bend as Ol
import ./gc_collect.bend as Cl
import ./gc_core.bend as Cr
import ./arr_spec.bend as A
import ./lane_regs.bend as R
import ./lane_shown.bend as Sh
import ./lane_room.bend as Lm
import ./lane_major.bend as Ma
import ./lane_whole.bend as W
import ./lane_gather.bend as G
import ./lane_sweep.bend as Sw
import ./lane_tidied.bend as Td
import ./lane_reserve.bend as Rv
import ./lane_hold.bend as H
import ./lane_code.bend as Lc
import ./lane_collect.bend as C
import ./lane_rooted.bend as Ro
import ./lane_back.bend as Ba
import ./lane_reached.bend as Rh
import ./lane_collected.bend as Cd

def Spots() -> Data:
  List<&2, Sp.Spot>

def Words() -> Data:
  List<&2, Nt.Wd>

# The state with fewer cells
# --------------------------

def all.picked(xs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +hs: Spots(), ws: Words(), me: Rh.Met(Rh.Hits.all(xs, m, ws), hs), h: C.Sees.all(xs, m, new, old, ks, ws)) -> C.Sees.all(xs, m, Rh.Picked(new, hs), Rh.Picked(old, hs), ks, ws):
  match xs ws me h:
    case Sp.Tree.nil{} Nil{} _ _:
      Unit{}
    case Sp.Tree.con{+x, +rest} Con{+w, +more} +me0 Tuple{g, t}:
      (Rh.picked.sees(x, m, new, old, ks, hs, Sp.At.word{w}, Rh.met.left(Rh.Hits(x, m, Sp.At.word{w}), Rh.Hits.all(rest, m, more), hs, me0), g), all.picked(rest, m, new, old, ks, hs, more, Rh.met.right(Rh.Hits(x, m, Sp.At.word{w}), Rh.Hits.all(rest, m, more), hs, me0), t))
    case Sp.Tree.nil{} Con{_, _} _ g:
      match g:
    case Sp.Tree.con{_, _} Nil{} _ g:
      match g:
    case Sp.Tree.leaf{_} _ _ g:
      match g:
    case Sp.Tree.cell{_, _, _} _ _ g:
      match g:

def none.picked(+new: Spots(), +hs: Spots(), e: {new == Nil{} : Spots()}) -> {Rh.Picked(new, hs) == Nil{} : Spots()}:
  Equal.cong(Spots(), Spots(), ps => Rh.Picked(ps, hs), new, Nil{}, e)

def fits.picked(+y: Rt.Layout, +q: R.Places, r: Sp.Regs, +new: Spots(), +old: Spots(), +hs: Spots(), h: C.Fits(y, q, r, new, old)) -> C.Fits(y, q, r, Rh.Picked(new, hs), Rh.Picked(old, hs)):
  match r h:
    case Sp.Regs{+hp, +l, +from, +to, +top, _, +end, _} Inl{Tuple{e, Tuple{fn, Tuple{ho, Tuple{Tuple{a, Tuple{b, fo}}, te}}}}}:
      Inl{(e, (Rh.picked.fit(new, hs, Lm.Start(q), hp, fn), (ho, ((a, (b, Rh.picked.aged(old, hs, Lm.Old(q), top, Sp.Wd.place(from), fo))), te))))}
    case Sp.Regs{+hp, +l, +from, +to, +top, _, +end, _} Inr{Tuple{ne, Tuple{sl, Tuple{ol, Tuple{en, Tuple{Tuple{a, Tuple{b, fo}}, more}}}}}}:
      Inr{(ne, (sl, (ol, (none.picked(new, hs, en), ((a, (b, Rh.picked.aged(old, hs, Lm.Old(q), hp, Sp.Wd.place(from), fo))), more)))))}

def fits.size(+y: Rt.Layout, +q: R.Places, r: Sp.Regs, +new: Spots(), +old: Spots(), +hs: Spots(), +bo: Rv.Before(y, q), h: C.Fits(y, q, r, new, old)) -> Sp.Le(Nat.add(Mk.Size(Rh.Picked(new, hs)), Mk.Size(Rh.Picked(old, hs))), Mk.Size(hs)):
  match r h:
    case Sp.Regs{+hp, _, +from, _, +top, _, _, _} Inl{Tuple{_, Tuple{+fn, Tuple{+ho, Tuple{Tuple{_, Tuple{_, +fo}}, _}}}}}:
      Rh.picked.both(new, old, hs, Lm.Start(q), hp, Lm.Old(q), top, Sp.Wd.place(from), fn, fo, K.le.trans(hp, Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q), ho, bo))
    case Sp.Regs{+hp, _, +from, _, _, _, _, _} Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{+en, Tuple{Tuple{_, Tuple{_, +fo}}, _}}}}}}:
      %Equal.sym(Spots(), new, Nil{}, en) : Sp.Le(Nat.add(Mk.Size(Rh.Picked(_, hs)), Mk.Size(Rh.Picked(old, hs))), Mk.Size(hs))
      Rh.picked.both(Nil{}, old, hs, 0n, 0n, Lm.Old(q), hp, Sp.Wd.place(from), {==}, fo, K.le.of_zero(Lm.Old(q)))

# LEMMA: it is enough that the cells which the words and the frames reach are among hs, and that a run may have as many words as these
def collect.among(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +f: Nt.Fn, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(),
  +asks: C.Asks(y, lq, fs, Sp.Tree.count(xs), x, a), +place: C.Place(y, q, lq, ks, us, w, G.Most(g)), +space: C.Space(y, q, lq, ks, w, x, m, r, g, new, old, ws, xs, zs), +arrays: C.Arrays(m, g, xs, zs, ds), +hs: Spots(),
  +me: Rh.Met(Rh.Hits.all(xs, m, ws), hs), +mz: Rh.Met(Rh.Hits(zs, m, Sp.At.list{1n+w}), hs), +few: Lm.Within(lq, Mk.Size(hs))) -> C.Collected(y, q, lq, ks, us, fs, w, x, m, r, g, ws, xs, zs, a, f, ds):
  (+p1, (+p2, ((+f4, (+ba, (+bo, +so))), +p3))) = place
  (+fit, (+s2, (+s3, (+s4, (+s5, (+s6, (+seez, +seex))))))) = space
  Cd.collect.lane(y, q, lq, ks, us, fs, w, x, xs, zs, a, f, ds, m, r, g, Rh.Picked(new, hs), Rh.Picked(old, hs), ws, asks, place, (fits.picked(y, q, r, new, old, hs, fit), (s2, (s3, (s4, (s5, (s6, (Rh.picked.sees(zs, m, new, old, ks, hs, Sp.At.list{1n+w}, mz, seez), all.picked(xs, m, new, old, ks, hs, ws, me, seex)))))))),
    Lm.within.le(lq, Nat.add(Mk.Size(Rh.Picked(new, hs)), Mk.Size(Rh.Picked(old, hs))), Mk.Size(hs), few, fits.size(y, q, r, new, old, hs, bo, fit)), arrays)

# The frames of a call
# --------------------

# the word that points to the frame below that of w, and the one i frames below, as S.Frame.down (Targets/Spirv/Build/proofs/lanes_state.bend) has it
def Frame.next(+m: Words(), w: Nt.Wd) -> Nt.Wd:
  match w:
    case Nt.Wd.ptr{_, _, a, _}:
      Nt.Mem.get(m, 1n+a)
    case _:
      Nt.Wd.none{}

def Frame.down(i: Nat, +m: Words(), w: Nt.Wd) -> Nt.Wd:
  match i:
    case 0n:
      w
    case 1n+p:
      Frame.down(p, m, Frame.next(m, w))

# u is the tree i frames below t: the second word of a frame is the frame below it
def Stack(i: Nat, t: Sp.Tree, +u: Sp.Tree) -> Data:
  match i t:
    case 0n +t0:
      {t0 == u : Sp.Tree}
    case 1n+p Sp.Tree.cell{_, _, Sp.Tree.con{_, Sp.Tree.con{t0, _}}}:
      Stack(p, t0, u)
    case _ _:
      Empty

def hit.past(ps: Spots(), +hs: Spots(), +a: Nat, +n: Nat, e: {Rh.Hit(hs, a, n) == True{} : Bool}) -> {Rh.Hit(Kp.app(ps, hs), a, n) == True{} : Bool}:
  match ps:
    case Nil{}:
      e
    case Con{+p, +rest}:
      Rh.or.right(Rh.Is(p, a, n), Rh.Hit(Kp.app(rest, hs), a, n), hit.past(rest, hs, a, n, e))

def or.more(a: Bool, -b: Bool, -c: Bool, e: {Bool.or(a, b) == True{} : Bool}, f: {b == True{} : Bool} -> {c == True{} : Bool}) -> {Bool.or(a, c) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      f(e)

def hit.before(hs: Spots(), +ps: Spots(), +a: Nat, +n: Nat, e: {Rh.Hit(hs, a, n) == True{} : Bool}) -> {Rh.Hit(Kp.app(hs, ps), a, n) == True{} : Bool}:
  match hs:
    case Nil{}:
      K.ff({Rh.Hit(ps, a, n) == True{} : Bool}, e)
    case Con{+p, +rest}:
      or.more(Rh.Is(p, a, n), Rh.Hit(rest, a, n), Rh.Hit(Kp.app(rest, ps), a, n), e, g => hit.before(rest, ps, a, n, g))

def met.past(js: Spots(), +ps: Spots(), +hs: Spots(), h: Rh.Met(js, hs)) -> Rh.Met(js, Kp.app(ps, hs)):
  match js h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+a, +n}, +rest} Tuple{e, t}:
      (hit.past(ps, hs, a, n, e), met.past(rest, ps, hs, t))

def met.before(js: Spots(), +ps: Spots(), +hs: Spots(), h: Rh.Met(js, hs)) -> Rh.Met(js, Kp.app(hs, ps)):
  match js h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+a, +n}, +rest} Tuple{e, t}:
      (hit.before(hs, ps, a, n, e), met.before(rest, ps, hs, t))

# what a frame reaches, the frame below it reaches too
def Downs(+p: Nat, +u: Sp.Tree, +m: Words(), +ks: Spots()) -> Type:
  @+t: Sp.Tree -> @+new: Spots() -> @+old: Spots() -> @+w: Nt.Wd -> Stack(p, t, u) -> Sh.Sees.at(t, m, new, old, ks, Sp.At.word{w}) -> Rh.Met(Rh.Hits(u, m, Sp.At.word{Frame.down(p, m, w)}), Rh.Hits(t, m, Sp.At.word{w}))

def down.here(+t: Sp.Tree, +u: Sp.Tree, +m: Words(), +w: Nt.Wd, e: {t == u : Sp.Tree}) -> Rh.Met(Rh.Hits(u, m, Sp.At.word{w}), Rh.Hits(t, m, Sp.At.word{w})):
  %e : Rh.Met(Rh.Hits(_, m, Sp.At.word{w}), Rh.Hits(t, m, Sp.At.word{w}))
  Rh.met.refl(Rh.Hits(t, m, Sp.At.word{w}))

# the trees of the words of a frame, one after the other
def Kids(+z: Sp.Tree, +y: Sp.Tree, +more: Sp.Tree) -> Sp.Tree:
  Sp.Tree.con{z, Sp.Tree.con{y, more}}

def next.kid(p: Nat, +u: Sp.Tree, +m: Words(), +ks: Spots(), +z: Sp.Tree, +y: Sp.Tree, +more: Sp.Tree, +new: Spots(), +old: Spots(), +a: Nat, st: Stack(p, y, u), kids: Sh.Sees.list(Kids(z, y, more), m, new, old, ks, a), ih: Downs(p, u, m, ks)) ->
  Rh.Met(Rh.Hits(u, m, Sp.At.word{Frame.down(p, m, Nt.Mem.get(m, 1n+a))}), Rh.Hits(y, m, Sp.At.word{Nt.Mem.get(m, 1n+a)})):
  (_, (h, _)) = kids
  ih(y, new, old, Nt.Mem.get(m, 1n+a), st, h)

# the cell at the bottom has no frame below it
def next.bottom(p: Nat, +u: Sp.Tree, +m: Words(), y: Sp.Tree, +w: Nt.Wd, st: Stack(p, y, u), z: Sp.Tree, +more: Sp.Tree, +a: Nat, h: Sp.Holds.leaves(Sp.Tree.con{z, Sp.Tree.con{y, more}}, m, a)) -> Rh.Met(Rh.Hits(u, m, Sp.At.word{Frame.down(p, m, w)}), Rh.Hits(y, m, Sp.At.word{w})):
  match p y st:
    case 0n +y0 e:
      down.here(y0, u, m, w, e)
    case 1n+_ Sp.Tree.leaf{_} g:
      match g:
    case 1n+_ Sp.Tree.nil{} g:
      match g:
    case 1n+_ Sp.Tree.con{_, _} g:
      match g:
    case 1n+(+q) Sp.Tree.cell{+t, +d, +xs} _:
      match z h:
        case Sp.Tree.leaf{_} Tuple{_, Tuple{_, g}}:
          match g:
        case Sp.Tree.nil{} g:
          match g:
        case Sp.Tree.con{_, _} g:
          match g:
        case Sp.Tree.cell{_, _, _} g:
          match g:

def next.where(+p: Nat, +u: Sp.Tree, +m: Words(), +ks: Spots(), +t: Nt.Cell, +z: Sp.Tree, +y: Sp.Tree, +more: Sp.Tree, +new: Spots(), +old: Spots(), +a: Nat, +st: Stack(p, y, u), wh: Sh.Where(t, Kids(z, y, more), m, new, old, ks, a), ih: Downs(p, u, m, ks)) ->
  Rh.Met(Rh.Hits(u, m, Sp.At.word{Frame.down(p, m, Nt.Mem.get(m, 1n+a))}), Rh.Hits(y, m, Sp.At.word{Nt.Mem.get(m, 1n+a)})):
  match wh:
    case Inl{(_, kids)}:
      next.kid(p, u, m, ks, z, y, more, new, old, a, st, kids, ih)
    case Inr{Inl{(_, kids)}}:
      next.kid(p, u, m, ks, z, y, more, Nil{}, Sp.Spots.gen(old, a), a, st, kids, ih)
    case Inr{Inr{Inl{(_, (_, kids))}}}:
      next.kid(p, u, m, ks, z, y, more, Nil{}, Nil{}, a, st, kids, ih)
    case Inr{Inr{Inr{(_, (_, (_, h)))}}}:
      next.bottom(p, u, m, y, Nt.Mem.get(m, 1n+a), st, z, more, a, h)

def next.cell(+p: Nat, +u: Sp.Tree, +m: Words(), +ks: Spots(), +t: Nt.Cell, +d: Bool, +z: Sp.Tree, +y: Sp.Tree, +more: Sp.Tree, +new: Spots(), +old: Spots(), +w: Nt.Wd, +st: Stack(p, y, u), h: Sh.Cell.of(t, d, Kids(z, y, more), m, new, old, ks, w), ih: Downs(p, u, m, ks)) ->
  Rh.Met(Rh.Hits(u, m, Sp.At.word{Frame.down(p, m, Frame.next(m, w))}), Rh.Hits(Sp.Tree.cell{t, d, Kids(z, y, more)}, m, Sp.At.word{w})):
  (+a, (+o, (e, (_, (_, wh))))) = h
  %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : Rh.Met(Rh.Hits(u, m, Sp.At.word{Frame.down(p, m, Frame.next(m, _))}), Rh.Hits(Sp.Tree.cell{t, d, Kids(z, y, more)}, m, Sp.At.word{_}))
  +js = Rh.Hits(u, m, Sp.At.word{Frame.down(p, m, Nt.Mem.get(m, 1n+a))})
  +hy = Rh.Hits(y, m, Sp.At.word{Nt.Mem.get(m, 1n+a)})
  +hm = Rh.Hits(more, m, Sp.At.list{2n+a})
  +hz = Rh.Hits(z, m, Sp.At.word{Nt.Mem.get(m, a)})
  Rh.met.more(js, Kp.app(hz, Kp.app(hy, hm)), Sp.Spot{a, Sp.Tree.count(Kids(z, y, more))}, met.past(js, hz, Kp.app(hy, hm), met.before(js, hm, hy, next.where(p, u, m, ks, t, z, y, more, new, old, a, st, wh, ih))))

def down.step(+p: Nat, +u: Sp.Tree, +m: Words(), +ks: Spots(), t: Sp.Tree, +new: Spots(), +old: Spots(), +w: Nt.Wd, st: Stack(1n+p, t, u), h: Sh.Sees.at(t, m, new, old, ks, Sp.At.word{w}), ih: Downs(p, u, m, ks)) ->
  Rh.Met(Rh.Hits(u, m, Sp.At.word{Frame.down(1n+p, m, w)}), Rh.Hits(t, m, Sp.At.word{w})):
  match t st h:
    case Sp.Tree.cell{+t0, +d, Sp.Tree.con{+z, Sp.Tree.con{+y, +more}}} +s g:
      next.cell(p, u, m, ks, t0, d, z, y, more, new, old, w, s, Sh.cell.inv(t0, d, Kids(z, y, more), m, new, old, ks, w, g), ih)
    case Sp.Tree.leaf{_} s _:
      match s:
    case Sp.Tree.nil{} s _:
      match s:
    case Sp.Tree.con{_, _} s _:
      match s:
    case Sp.Tree.cell{_, _, Sp.Tree.leaf{_}} s _:
      match s:
    case Sp.Tree.cell{_, _, Sp.Tree.nil{}} s _:
      match s:
    case Sp.Tree.cell{_, _, Sp.Tree.cell{_, _, _}} s _:
      match s:
    case Sp.Tree.cell{_, _, Sp.Tree.con{_, Sp.Tree.leaf{_}}} s _:
      match s:
    case Sp.Tree.cell{_, _, Sp.Tree.con{_, Sp.Tree.nil{}}} s _:
      match s:
    case Sp.Tree.cell{_, _, Sp.Tree.con{_, Sp.Tree.cell{_, _, _}}} s _:
      match s:

# LEMMA: all that a frame reaches, the first frame reaches
def down.met(p: Nat, +u: Sp.Tree, +m: Words(), +ks: Spots()) -> Downs(p, u, m, ks):
  match p:
    case 0n:
      +t => +new => +old => +w => st => h => down.here(t, u, m, w, st)
    case 1n+(+q):
      +t => +new => +old => +w => st => h => down.step(q, u, m, ks, t, new, old, w, st, h, down.met(q, u, m, ks))

# The words of a call
# -------------------

# the root i of xs and ws is the tree t in the word w
def Root(i: Nat, xs: Sp.Tree, ws: Words(), +t: Sp.Tree, +w: Nt.Wd) -> Data:
  match i xs ws:
    case 0n Sp.Tree.con{x, _} Con{v, _}:
      Sp.And({x == t : Sp.Tree}, {v == w : Nt.Wd})
    case 1n+p Sp.Tree.con{_, rest} Con{_, more}:
      Root(p, rest, more, t, w)
    case _ _ _:
      Empty

def root.sees(i: Nat, xs: Sp.Tree, ws: Words(), +t: Sp.Tree, +w: Nt.Wd, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), h: Root(i, xs, ws, t, w), g: C.Sees.all(xs, m, new, old, ks, ws)) -> Sh.Sees.at(t, m, new, old, ks, Sp.At.word{w}):
  match i xs ws h g:
    case 0n Sp.Tree.con{+x, _} Con{+v, _} Tuple{e, f} Tuple{g0, _}:
      %e : Sh.Sees.at(_, m, new, old, ks, Sp.At.word{w})
      %f : Sh.Sees.at(x, m, new, old, ks, Sp.At.word{_})
      g0
    case 1n+p Sp.Tree.con{_, +rest} Con{_, +more} h0 Tuple{_, t0}:
      root.sees(p, rest, more, t, w, m, new, old, ks, h0, t0)
    case 0n Sp.Tree.con{_, _} Nil{} h0 _:
      match h0:
    case 1n+_ Sp.Tree.con{_, _} Nil{} h0 _:
      match h0:
    case 0n Sp.Tree.nil{} _ h0 _:
      match h0:
    case 1n+_ Sp.Tree.nil{} _ h0 _:
      match h0:
    case 0n Sp.Tree.leaf{_} _ h0 _:
      match h0:
    case 1n+_ Sp.Tree.leaf{_} _ h0 _:
      match h0:
    case 0n Sp.Tree.cell{_, _, _} _ h0 _:
      match h0:
    case 1n+_ Sp.Tree.cell{_, _, _} _ h0 _:
      match h0:

def root.met(i: Nat, xs: Sp.Tree, ws: Words(), +t: Sp.Tree, +w: Nt.Wd, +m: Words(), +js: Spots(), h: Root(i, xs, ws, t, w), +g: Rh.Met(js, Rh.Hits(t, m, Sp.At.word{w}))) -> Rh.Met(js, Rh.Hits.all(xs, m, ws)):
  match i xs ws h:
    case 0n Sp.Tree.con{+x, +rest} Con{+v, +more} Tuple{e, f}:
      met.before(js, Rh.Hits.all(rest, m, more), Rh.Hits(x, m, Sp.At.word{v}), (%Equal.sym(Sp.Tree, x, t, e) : Rh.Met(js, Rh.Hits(_, m, Sp.At.word{v})); %Equal.sym(Nt.Wd, v, w, f) : Rh.Met(js, Rh.Hits(t, m, Sp.At.word{_})); g))
    case 1n+p Sp.Tree.con{+x, +rest} Con{+v, +more} h0:
      met.past(js, Rh.Hits(x, m, Sp.At.word{v}), Rh.Hits.all(rest, m, more), root.met(p, rest, more, t, w, m, js, h0, g))
    case 0n Sp.Tree.con{_, _} Nil{} h0:
      match h0:
    case 1n+_ Sp.Tree.con{_, _} Nil{} h0:
      match h0:
    case 0n Sp.Tree.nil{} _ h0:
      match h0:
    case 1n+_ Sp.Tree.nil{} _ h0:
      match h0:
    case 0n Sp.Tree.leaf{_} _ h0:
      match h0:
    case 1n+_ Sp.Tree.leaf{_} _ h0:
      match h0:
    case 0n Sp.Tree.cell{_, _, _} _ h0:
      match h0:
    case 1n+_ Sp.Tree.cell{_, _, _} _ h0:
      match h0:

# each frame of zs, in the words from a on, is one of the frames below t, whose word is w: so S.Watched.at says it
def Among(zs: Sp.Tree, +m: Words(), +a: Nat, +t: Sp.Tree, +w: Nt.Wd) -> Data:
  match zs:
    case Sp.Tree.con{+z, rest}:
      Sp.And(Hp.Ex(Nat, i => Sp.And(Stack(i, t, z), {Nt.Mem.get(m, a) == Frame.down(i, m, w) : Nt.Wd})), Among(rest, m, 1n+a, t, w))
    case _:
      Unit

def among.met(zs: Sp.Tree, +m: Words(), +ks: Spots(), +a: Nat, +t: Sp.Tree, +w: Nt.Wd, +new: Spots(), +old: Spots(), +g: Sh.Sees.at(t, m, new, old, ks, Sp.At.word{w}), h: Among(zs, m, a, t, w)) -> Rh.Met(Rh.Hits(zs, m, Sp.At.list{a}), Rh.Hits(t, m, Sp.At.word{w})):
  match zs h:
    case Sp.Tree.con{+z, +rest} Tuple{Tuple{+i, Tuple{st, e}}, h0}:
      Rh.met.app(Rh.Hits(z, m, Sp.At.word{Nt.Mem.get(m, a)}), Rh.Hits(rest, m, Sp.At.list{1n+a}), Rh.Hits(t, m, Sp.At.word{w}),
        (%Equal.sym(Nt.Wd, Nt.Mem.get(m, a), Frame.down(i, m, w), e) : Rh.Met(Rh.Hits(z, m, Sp.At.word{_}), Rh.Hits(t, m, Sp.At.word{w})); down.met(i, z, m, ks)(t)(new)(old)(w)(st)(g)), among.met(rest, m, ks, 1n+a, t, w, new, old, g, h0))
    case Sp.Tree.nil{} _:
      Unit{}
    case Sp.Tree.leaf{_} _:
      Unit{}
    case Sp.Tree.cell{_, _, _} _:
      Unit{}

# Where memory is counted, the frames that the machine watches are frames of the call, whose word is one of ws. With no count nothing is asked
def Watches(lq: Sp.Lim, +w: Nat, +m: Words(), +ws: Words(), +xs: Sp.Tree, +zs: Sp.Tree) -> Data:
  match lq:
    case Sp.Lim.none{}:
      Unit
    case Sp.Lim.most{_, _}:
      Hp.Ex(Nat, i => Hp.Ex(Sp.Tree, t => Hp.Ex(Nt.Wd, v => Sp.And(Root(i, xs, ws, t, v), Among(zs, m, 1n+w, t, v)))))

# a list of cells that has all, for the cells that a run may have
def Enough(+lq: Sp.Lim, +w: Nat, +m: Words(), +ws: Words(), +xs: Sp.Tree, +zs: Sp.Tree) -> Data:
  Hp.Ex(Spots(), hs => Sp.And(Rh.Met(Rh.Hits.all(xs, m, ws), hs), Sp.And(Rh.Met(Rh.Hits(zs, m, Sp.At.list{1n+w}), hs), Lm.Within(lq, Mk.Size(hs)))))

def enough.of(lq: Sp.Lim, +ks: Spots(), +w: Nat, +m: Words(), +ws: Words(), +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +new: Spots(), +old: Spots(), +see: C.Sees.all(xs, m, new, old, ks, ws), asks: Sp.Lim.asks(lq, xs, a), h: Watches(lq, w, m, ws, xs, zs)) -> Enough(lq, w, m, ws, xs, zs):
  match lq asks h:
    case Sp.Lim.none{} _ _:
      +ps = Rh.Hits.all(xs, m, ws)
      +qs = Rh.Hits(zs, m, Sp.At.list{1n+w})
      (Kp.app(ps, qs), (met.before(ps, qs, ps, Rh.met.refl(ps)), (met.past(qs, ps, qs, Rh.met.refl(qs)), Unit{})))
    case Sp.Lim.most{+l, _} Tuple{e, _} Tuple{+i, Tuple{+t, Tuple{+v, Tuple{+ro, am}}}}:
      +ps = Rh.Hits.all(xs, m, ws)
      (ps, (Rh.met.refl(ps), (root.met(i, xs, ws, t, v, m, Rh.Hits(zs, m, Sp.At.list{1n+w}), ro, among.met(zs, m, ks, 1n+w, t, v, new, old, root.sees(i, xs, ws, t, v, m, new, old, ks, ro, see), am)),
        K.le.trans(Mk.Size(ps), Sp.Tree.words(xs), l, Rh.hits.all.size(xs, m, ws), e))))

def asks.enough(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +f: Nt.Fn, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(),
  +asks: C.Asks(y, lq, fs, Sp.Tree.count(xs), x, a), +place: C.Place(y, q, lq, ks, us, w, G.Most(g)), +space: C.Space(y, q, lq, ks, w, x, m, r, g, new, old, ws, xs, zs), +arrays: C.Arrays(m, g, xs, zs, ds), h: Enough(lq, w, m, ws, xs, zs)) -> C.Collected(y, q, lq, ks, us, fs, w, x, m, r, g, ws, xs, zs, a, f, ds):
  (+hs, (+me, (+mz, +few))) = h
  collect.among(y, q, lq, ks, us, fs, w, x, xs, zs, a, f, ds, m, r, g, new, old, ws, asks, place, space, arrays, hs, me, mz, few)

# LEMMA: a collection of a lane outside of a stop. Where memory is counted, the trees of the words are those that a run may have
def collect.asks(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +f: Nt.Fn, +ds: List<&2, A.Blk>, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(),
  +asks: C.Asks(y, lq, fs, Sp.Tree.count(xs), x, a), +place: C.Place(y, q, lq, ks, us, w, G.Most(g)), +space: C.Space(y, q, lq, ks, w, x, m, r, g, new, old, ws, xs, zs), +arrays: C.Arrays(m, g, xs, zs, ds), +most: Sp.Lim.asks(lq, xs, a), +watches: Watches(lq, w, m, ws, xs, zs)) -> C.Collected(y, q, lq, ks, us, fs, w, x, m, r, g, ws, xs, zs, a, f, ds):
  (_, (_, (_, (_, (_, (_, (_, +see))))))) = space
  asks.enough(y, q, lq, ks, us, fs, w, x, xs, zs, a, f, ds, m, r, g, new, old, ws, asks, place, space, arrays, enough.of(lq, ks, w, m, ws, xs, zs, a, new, old, see, most, watches))
