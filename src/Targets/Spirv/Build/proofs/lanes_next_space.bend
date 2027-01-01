# The space of the next call
# ==========================
#
# Turns.law (lanes_turns.bend) gives the lane at the next call d, with the space s2 and the same places (Space.like). This file has what the state behind the turn says of s2, from Lane.tight at c and at d:
#
#   last     a helper has one piece of the memory, so its memory ends where it did
#   fit      the registers fit the places
#   regs     Go.Regs.go: whole pages, and the limit of the first lane
#   fine     the cells are fine with s2
#
# That the memory of the first lane does not end before (Ends) and that the old space ends before the memory (N.Regs.ends) are premises.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../Compiler/Runtime/proofs/lane_limits.bend as Ll
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_now.bend as N
import ./lanes_block.bend as Bl
import ./lanes_turns.bend as Tu
import ./lanes_ground.bend as Gr
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_memory.bend as Em
import ./lanes_ground_memory.bend as Mg
import ./lanes_goes.bend as Go
import ./lanes_room.bend as Ro
import ./lanes_room_rest.bend as Rr
import ./lanes_enter_step.bend as Es
import ./lanes_enter_again.bend as Ea
import ./lanes_shows_cells.bend as Sc
import ./lanes_joins_step.bend as Js

def Lanes() -> Data:
  List<&2, S.Lane>

# What Lane.tight says of the space
# ---------------------------------

def Most(x: Ss.Fix) -> Nat:
  match x:
    case Ss.Fix{_, _, +max, _, _}:
      max

def Pages(+y: Rt.Layout, +r: Gc.Regs) -> Data:
  Hp.Ex(Nat, p => Gc.And({Gc.Regs.end(r) == Nat.mul(p, N.Page.words()) : Nat}, Gc.And(Gc.Le(Rt.Layout.pages(y), p), Gc.Le(p, N.Pages.most()))))

def Facts(+y: Rt.Layout, +x: Ss.Fix, +l: Nat, s: S.Space) -> Data:
  match s:
    case S.Space{+start, +lim, _, +old, +r, S.Lay{+new, +olds}}:
      Gc.And(Lc.Fits(y, R.Places{start, lim, old}, r, new, olds), Gc.And(Pages(y, r), Gc.And(Em.Free(x, r), Gc.Alt({l == 0n : Nat}, {Gc.Regs.end(r) == Nat.mul(Most(x), Nt.Page.words()) : Nat}))))

def pages.le(g: Hp.Eng, h: En.Engine(g)) -> Gc.Le(Hp.Eng.pages(g), N.Pages.most()):
  match g h:
    case Hp.Eng{+p, +m, _} Tuple{a, b}:
      K.le.trans(p, m, N.Pages.most(), a, b)

def top.of(+l: Nat, far: Maybe<&2, Nat>, +g: Hp.Eng, +ks: Bl.Spots(), +max: Nat, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +em: {Hp.Eng.max(g) == max : Nat},
  wh: Gc.Alt(Gc.And({l == 0n : Nat}, {far == None{} : Maybe<&2, Nat>}), Gc.And(Gc.Le(1n, l), Hp.Ex(Nat, n => {far == Some{n} : Maybe<&2, Nat>}))), f: Bl.Far.fine(far, g, ks)) -> Gc.Alt({l == 0n : Nat}, {end == Nat.mul(max, Nt.Page.words()) : Nat}):
  match far wh f:
    case _ Inl{Tuple{z, _}} _:
      Inl{z}
    case None{} Inr{Tuple{_, Tuple{n, q}}} _:
      K.none.some(Nat, Gc.Alt({l == 0n : Nat}, {end == Nat.mul(max, Nt.Page.words()) : Nat}), n, q)
    case Some{_} Inr{_} Tuple{+q, _}:
      Inr{(%em : {end == Nat.mul(_, Nt.Page.words()) : Nat}; %q : {end == Nat.mul(_, Nt.Page.words()) : Nat}; e)}

def facts(x: Ss.Fix, p: Bl.Where, s: S.Space, +y: Rt.Layout, +l: Nat, +cs: S.Cells, +m: Bl.Words(), +g: Hp.Eng, +zs: Gc.Tree, ly: {Gr.Fix.layout(x) == y : Rt.Layout}, w: Bl.Where.is(l, y, cs, s, p), t: Bl.Lane.tight(x, p, Bl.Space.here(s, m, g), zs)) -> Facts(y, x, l, s):
  match x p s ly w t:
    case Ss.Fix{+y0, +lq, +max, +st, +ps} Bl.Where{+q, +us, +ks, +wa, +k, +far} S.Space{+start, +lim, +base, +old, +r, S.Lay{+new, +olds}} +ly Tuple{+eq, Tuple{_, Tuple{_, Tuple{_, al}}}} Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{f, Tuple{+e, Tuple{en, Tuple{+pg, Tuple{li, _}}}}}}}, Tuple{fa, Tuple{+em, _}}}}:
      %ly : Facts(_, Ss.Fix{y0, lq, max, st, ps}, l, S.Space{start, lim, base, old, r, S.Lay{new, olds}})
      ((%eq : Lc.Fits(y0, _, r, new, olds); f), ((Hp.Eng.pages(g), (e, (pg, pages.le(g, en)))), ((Hp.Eng.oks(g), (%em : Ll.Limited(y0, lq, _, Hp.Eng.oks(g), r); Ll.limited(y0, lq, Nil{}, r, g, li))),
        top.of(l, far, g, ks, max, Gc.Regs.end(r), e, em, al, fa))))

# LEMMA: the memory of a helper ends where it did
def last(+y: Rt.Layout, +x: Ss.Fix, +j: Nat, s: S.Space, s2: S.Space, a: Facts(y, x, 1n+j, s), b: Facts(y, x, 1n+j, s2)) -> {N.Space.last(s2) == N.Space.last(s) : Nat}:
  match s s2 a b:
    case S.Space{_, _, _, _, +r, S.Lay{_, _}} S.Space{_, _, _, _, +r2, S.Lay{_, _}} Tuple{_, Tuple{_, Tuple{_, Inl{z}}}} _:
      K.zero.succ({Gc.Regs.end(r2) == Gc.Regs.end(r) : Nat}, j, Equal.sym(Nat, 1n+j, 0n, z))
    case S.Space{_, _, _, _, +r, S.Lay{_, _}} S.Space{_, _, _, _, +r2, S.Lay{_, _}} Tuple{_, Tuple{_, Tuple{_, Inr{_}}}} Tuple{_, Tuple{_, Tuple{_, Inl{z}}}}:
      K.zero.succ({Gc.Regs.end(r2) == Gc.Regs.end(r) : Nat}, j, Equal.sym(Nat, 1n+j, 0n, z))
    case S.Space{_, _, _, _, +r, S.Lay{_, _}} S.Space{_, _, _, _, +r2, S.Lay{_, _}} Tuple{_, Tuple{_, Tuple{_, Inr{e}}}} Tuple{_, Tuple{_, Tuple{_, Inr{+e2}}}}:
      Equal.trans(Nat, Gc.Regs.end(r2), Nat.mul(Most(x), Nt.Page.words()), Gc.Regs.end(r), e2, Equal.sym(Nat, Gc.Regs.end(r), Nat.mul(Most(x), Nt.Page.words()), e))

def Ended(+l: Nat, +s: S.Space, +s2: S.Space) -> Data:
  Gc.Alt({l == 0n : Nat}, {N.Space.last(s2) == N.Space.last(s) : Nat})

def ended(l: Nat, +y: Rt.Layout, +x: Ss.Fix, +s: S.Space, +s2: S.Space, a: Facts(y, x, l, s), b: Facts(y, x, l, s2)) -> Ended(l, s, s2):
  match l a b:
    case 0n _ _:
      Inl{{==}}
    case 1n+(+j) a b:
      Inr{last(y, x, j, s, s2, a, b)}

# what is open for the first lane: its memory does not end before
def Later(l: Nat, +s: S.Space, +s2: S.Space) -> Data:
  Ro.First.has(l, Gc.Le(N.Space.last(s), N.Space.last(s2)))

def ends(l: Nat, +y: Rt.Layout, +x: Ss.Fix, +s: S.Space, +s2: S.Space, a: Facts(y, x, l, s), b: Facts(y, x, l, s2), h: Later(l, s, s2)) -> Ro.Ends(l, s, N.Space.last(s2)):
  match l a b h:
    case 0n _ _ h:
      Inr{({==}, h)}
    case 1n+(+j) a b _:
      Inl{last(y, x, j, s, s2, a, b)}

# LEMMA: the registers fit the places
def fit(+y: Rt.Layout, +x: Ss.Fix, +l: Nat, s: S.Space, s2: S.Space, k: Tu.Space.like(s, s2), f: S.Space.fit(y, s), b: Facts(y, x, l, s2)) -> S.Space.fit(y, s2):
  match s s2 k f b:
    case S.Space{_, _, +base, _, Gc.Regs{_, _, _, _, _, _, _, _}, S.Lay{_, _}} S.Space{+start2, +lim2, +base2, +old2, Gc.Regs{+hp, +r, +from, +to, +top, +full, +end, +next}, S.Lay{+new, +olds}} Tuple{_, Tuple{_, Tuple{+e, _}}} Tuple{lo, _} Tuple{g, _}:
      ((%Equal.sym(Nat, base2, base, e) : Gc.Le(Rt.Layout.start(y), _); lo), g)

# LEMMA: the registers of the next call
def regs(+y: Rt.Layout, +x: Ss.Fix, ck: Maybe<&2, Ss.Call>, +l: Nat, +r: Gc.Regs, s2: S.Space, b: Facts(y, x, l, s2), o: N.Regs.ends(Go.Space.regs(s2))) -> Go.Regs.go(y, x, ck, l, r, Go.Space.regs(s2)):
  match ck s2 b o:
    case None{} S.Space{_, _, _, _, +r2, S.Lay{_, _}} Tuple{_, Tuple{p, Tuple{f, _}}} o:
      Inr{((p, o), Inr{f})}
    case Some{_} S.Space{_, _, _, _, +r2, S.Lay{_, _}} Tuple{_, Tuple{p, _}} o:
      Inr{((p, o), Inr{Unit{}})}

def same(s: S.Space, s2: S.Space, k: Tu.Space.like(s, s2)) -> Go.Same(s, s2):
  match s s2 k:
    case S.Space{_, _, _, _, _, _} S.Space{_, _, _, _, _, _} k:
      k

# LEMMA: the step of the space
def shift(+g: N.Prog, +x: Ss.Fix, +ck: Maybe<&2, Ss.Call>, +l: Nat, +s: S.Space, +s2: S.Space, k: Tu.Space.like(s, s2), +a: Facts(N.Prog.layout(g), x, l, s), +b: Facts(N.Prog.layout(g), x, l, s2), o: N.Regs.ends(Go.Space.regs(s2))) -> Js.Shift(g, x, l, ck, s, s2):
  (same(s, s2, k), (regs(N.Prog.layout(g), x, ck, l, Go.Space.regs(s), s2, b, o), ended(l, N.Prog.layout(g), x, s, s2, a, b)))

# The cells
# ---------

# the lane has the same place in both ways to put a space
def put.if(b: Bool, +k: Nat, +l: Nat, +u: S.Space, +s: S.Space, +t: S.Space, +rest: Lanes(), +e: {Nat.is_eq(k, l) == b : Bool}, h: {Bool.pick(Maybe<&2, S.Space>, b, Some{u}, S.Spaces.of(rest, l)) == Some{s} : Maybe<&2, S.Space>}, ih: {S.Spaces.of(rest, l) == Some{s} : Maybe<&2, S.Space>} -> {Ea.Swap(rest, l, t) == P.Lanes.put(rest, l, t) : Lanes()}) ->
  {Bool.pick(Lanes(), b, Con{S.Lane{k, t}, rest}, Con{S.Lane{k, u}, Ea.Swap(rest, l, t)}) == Bool.pick(Lanes(), b, Con{S.Lane{l, t}, rest}, Con{S.Lane{k, u}, P.Lanes.put(rest, l, t)}) : Lanes()}:
  match b:
    case True{}:
      %K.eq.nat(k, l, e) : {Con{S.Lane{k, t}, rest} == Con{S.Lane{_, t}, rest} : Lanes()}
      {==}
    case False{}:
      Equal.cong(Lanes(), Lanes(), z => Con{S.Lane{k, u}, z}, Ea.Swap(rest, l, t), P.Lanes.put(rest, l, t), ih(h))

def put(ss: Lanes(), +l: Nat, +s: S.Space, +t: S.Space, h: {S.Spaces.of(ss, l) == Some{s} : Maybe<&2, S.Space>}) -> {Ea.Swap(ss, l, t) == P.Lanes.put(ss, l, t) : Lanes()}:
  match ss h:
    case Nil{} h:
      K.none.some(S.Space, {Ea.Swap(Nil{}, l, t) == P.Lanes.put(Nil{}, l, t) : Lanes()}, s, h)
    case Con{S.Lane{+k, +u}, +rest} h:
      put.if(Nat.is_eq(k, l), k, l, u, s, t, rest, {==}, h, g => put(rest, l, s, t, g))

def Nx() -> Nt.Wd:
  Nt.Wd.num{0n}

def spans(+y: Rt.Layout, s: S.Space, s2: S.Space, k: Tu.Space.like(s, s2)) -> Gc.And({S.Space.spans(y, s2) == S.Space.spans(y, Ro.Grown(s, N.Space.last(s2), Nx())) : H.Spots()}, {Ea.Old(s2) == Ea.Old(Ro.Grown(s, N.Space.last(s2), Nx())) : Nat}):
  match s s2 k:
    case S.Space{+start, +lim, +base, +old, Gc.Regs{_, _, _, _, _, _, _, _}, _} S.Space{+start2, +lim2, +base2, +old2, +r2, _} Tuple{e1, Tuple{e2, Tuple{e3, +e4}}}:
      ((%e1 : {S.Space.spans(y, S.Space{start2, lim2, base2, old2, r2, S.Lay{Nil{}, Nil{}}}) == S.Space.spans(y, S.Space{_, lim, base, old, r2, S.Lay{Nil{}, Nil{}}}) : H.Spots()}
        %e2 : {S.Space.spans(y, S.Space{start2, lim2, base2, old2, r2, S.Lay{Nil{}, Nil{}}}) == S.Space.spans(y, S.Space{start2, _, base, old, r2, S.Lay{Nil{}, Nil{}}}) : H.Spots()}
        %e3 : {S.Space.spans(y, S.Space{start2, lim2, base2, old2, r2, S.Lay{Nil{}, Nil{}}}) == S.Space.spans(y, S.Space{start2, lim2, _, old, r2, S.Lay{Nil{}, Nil{}}}) : H.Spots()}
        %e4 : {S.Space.spans(y, S.Space{start2, lim2, base2, old2, r2, S.Lay{Nil{}, Nil{}}}) == S.Space.spans(y, S.Space{start2, lim2, base2, _, r2, S.Lay{Nil{}, Nil{}}}) : H.Spots()}
        {==}), e4)

def fine.at(+y: Rt.Layout, +m: H.Mem(), +m2: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +l: Nat, +s: S.Space, +s2: S.Space, +w: S.Space, sp: Gc.And({S.Space.spans(y, s2) == S.Space.spans(y, w) : H.Spots()}, {Ea.Old(s2) == Ea.Old(w) : Nat}), +f: S.Space.fit(y, s2), h: S.Cells.fine(y, S.Cells{m2, shown, notes, P.Lanes.put(ss, l, w)})) ->
  S.Cells.fine(y, S.Cells{m2, shown, notes, P.Lanes.put(ss, l, s2)}):
  (e, o) = sp
  %Sc.put.twice(ss, l, w, s2) : S.Cells.fine(y, S.Cells{m2, shown, notes, _})
  %put(P.Lanes.put(ss, l, w), l, w, s2, Sc.put.of(ss, l, w)) : S.Cells.fine(y, S.Cells{m2, shown, notes, _})
  Ea.fine(y, S.Cells{m2, shown, notes, P.Lanes.put(ss, l, w)}, l, w, s2, f, e, o, Sc.put.of(ss, l, w), h)

# LEMMA: the cells with the space of the next call, in any memory
def fine(+y: Rt.Layout, +x: Ss.Fix, +m: H.Mem(), +m2: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +l: Nat, +s: S.Space, +s2: S.Space, +ws: Gc.Le(S.Watch.words(), Rt.Layout.start(y)), +of: Ap.Of(ss, l, s), +k: Tu.Space.like(s, s2), +a: Facts(y, x, l, s), +b: Facts(y, x, l, s2), +od: N.Spaces.order(ss, y), la: Later(l, s, s2), +h: S.Cells.fine(y, S.Cells{m, shown, notes, ss})) ->
  S.Cells.fine(y, S.Cells{m2, shown, notes, P.Lanes.put(ss, l, s2)}):
  +ft = Rr.space.fit(y, m, shown, notes, ss, l, s, of, h)
  fine.at(y, m, m2, shown, notes, ss, l, s, s2, Ro.Grown(s, N.Space.last(s2), Nx()), spans(y, s, s2, k), fit(y, x, l, s, s2, k, ft, b), Ro.fine.grown(y, m, m2, shown, notes, ss, l, s, N.Space.last(s2), Nx(), ws, of, ends(l, y, x, s, s2, a, b, la), ft, Rr.space.order(y, ss, l, s, of, od), h))
