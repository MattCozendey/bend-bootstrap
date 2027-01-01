# The places of the first lane, from one step to the next
# =======================================================
#
# Ki.Grows of ./lanes_stay_kind.bend, for the step of ./lanes_joins_step.bend: the lane keeps its places, and its memory ends where it did or at the end of a page. So what it has then is in the words from its old space on.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as Gl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_apart.bend as Ap
import ./lanes_behind_tasked.bend as Tk
import ./lanes_digits.bend as Dg
import ./lanes_goes.bend as Go
import ./lanes_ground_memory.bend as Mg
import ./lanes_holds.bend as H
import ./lanes_joins_step.bend as Js
import ./lanes_lane.bend as L
import ./lanes_next_opens.bend as Nx
import ./lanes_now.bend as N
import ./lanes_pieces.bend as P
import ./lanes_rest.bend as Re
import ./lanes_stay_kind.bend as Ki
import ./lanes_state.bend as S

def Spots() -> Data:
  List<&2, Gc.Spot>

def Lanes() -> Data:
  List<&2, S.Lane>

def Ms() -> Data:
  Maybe<&2, S.Space>

# The same cells
# --------------

def in.more(ps: List<&2, Gc.Spot>, +qs: List<&2, Gc.Spot>, +a: Nat, +n: Nat, h: S.In(qs, a, n)) -> S.In(List.append(&2, Gc.Spot, ps, qs), a, n):
  match ps:
    case Nil{}:
      h
    case Con{Gc.Spot{_, _}, rest}:
      Inr{in.more(rest, qs, a, n, h)}

def append.one(xs: List<&2, Gc.Spot>, +x: Gc.Spot, +rest: List<&2, Gc.Spot>) -> {List.append(&2, Gc.Spot, xs, Con{x, rest}) == List.append(&2, Gc.Spot, List.append(&2, Gc.Spot, xs, [x]), rest) : List<&2, Gc.Spot>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+y, +ys}:
      Equal.cong(List<&2, Gc.Spot>, List<&2, Gc.Spot>, zs => Con{y, zs}, List.append(&2, Gc.Spot, ys, Con{x, rest}), List.append(&2, Gc.Spot, List.append(&2, Gc.Spot, ys, [x]), rest), append.one(ys, x, rest))

def in.self(ps: List<&2, Gc.Spot>, +xs: List<&2, Gc.Spot>, +qs: List<&2, Gc.Spot>, +e: {qs == List.append(&2, Gc.Spot, xs, ps) : List<&2, Gc.Spot>}) -> Ki.Places.in(ps, qs):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest}:
      ((%Equal.sym(List<&2, Gc.Spot>, qs, List.append(&2, Gc.Spot, xs, Con{Gc.Spot{a, n}, rest}), e) : S.In(_, a, n); in.more(xs, Con{Gc.Spot{a, n}, rest}, a, n, Inl{(K.le.refl(a), K.le.refl(Nat.add(n, a)))})),
        in.self(rest, List.append(&2, Gc.Spot, xs, [Gc.Spot{a, n}]), qs, Equal.trans(List<&2, Gc.Spot>, qs, List.append(&2, Gc.Spot, xs, Con{Gc.Spot{a, n}, rest}), List.append(&2, Gc.Spot, List.append(&2, Gc.Spot, xs, [Gc.Spot{a, n}]), rest), e, append.one(xs, Gc.Spot{a, n}, rest))))

def grows.same(+h: L.Here, +cs: S.Cells) -> Ki.Grows(h, cs, cs):
  +y = {N.Prog.layout(Ki.Prog(h)) : Rt.Layout}
  +ss = {N.Cells.lanes(cs) : List<&2, S.Lane>}
  Inr{in.self(Re.Own.spans(ss, 0n, y), Re.Whole(Re.Lanes.only(ss, 0n), 0n), Re.Own.all(ss, 0n, y), {==})}

# The step that moves the end
# ---------------------------

def only.if(b: Bool, +k: Nat, +u: S.Space, +rest: Lanes(), +l: Nat, +s: S.Space, h: {Bool.pick(Ms(), b, Some{u}, S.Spaces.of(rest, l)) == Some{s} : Ms()}, next: {S.Spaces.of(rest, l) == Some{s} : Ms()} -> Sigma<&2, &2, Nat, i => {Re.Lanes.only(rest, l) == [S.Lane{i, s}] : Lanes()}>) -> Sigma<&2, &2, Nat, i => {Bool.pick(Lanes(), b, [S.Lane{k, u}], Re.Lanes.only(rest, l)) == [S.Lane{i, s}] : Lanes()}>:
  match b:
    case True{}:
      (k, Equal.cong(S.Space, Lanes(), z => [S.Lane{k, z}], u, s, K.some.inj(S.Space, u, s, h)))
    case False{}:
      next(h)

def only.some(ss: Lanes(), +l: Nat, +s: S.Space, h: Ap.Of(ss, l, s)) -> Sigma<&2, &2, Nat, i => {Re.Lanes.only(ss, l) == [S.Lane{i, s}] : Lanes()}>:
  match ss:
    case Nil{}:
      K.none.some(S.Space, Sigma<&2, &2, Nat, i => {Nil{} == [S.Lane{i, s}] : Lanes()}>, s, h)
    case Con{S.Lane{+k, +u}, +rest}:
      only.if(Nat.is_eq(k, l), k, u, rest, l, s, h, g => only.some(rest, l, s, g))

# the end of the memory: not past the words from the old space on
def far(+old: Nat, +e: Nat, +p: Nat, +q: {e == Nat.mul(p, N.Page.words()) : Nat}, +le: Gc.Le(p, N.Pages.most())) -> Gc.Le(Nat.add(Nat.sub(e, old), old), Nat.add(Re.Ahead(), old)):
  Gl.le.right(Nat.sub(e, old), Re.Ahead(), old, K.le.trans(Nat.sub(e, old), e, Re.Ahead(), K.sub.le(e, old), (%Equal.sym(Nat, e, Nat.mul(p, N.Page.words()), q) : Gc.Le(_, Re.Ahead()); K.le.trans(Nat.mul(p, N.Page.words()), Nat.mul(N.Pages.most(), N.Page.words()), Re.Ahead(), Dg.mul.le(p, N.Pages.most(), N.Page.words(), le), {==}))))

def at.end(r: Gc.Regs, +a: Nat) -> {Gc.Regs.end(Hp.Regs.at(r, a)) == Gc.Regs.end(r) : Nat}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

def bumped(+r: Gc.Regs, +r2: Gc.Regs, +a: Nat, b: {r2 == Hp.Regs.at(r, a) : Gc.Regs}) -> {Gc.Regs.end(r2) == Gc.Regs.end(r) : Nat}:
  %Equal.sym(Gc.Regs, r2, Hp.Regs.at(r, a), b) : {Gc.Regs.end(_) == Gc.Regs.end(r) : Nat}
  at.end(r, a)

# the last place: behind the old space, with the same end or a new one
def end(+y: Rt.Layout, +q: Ss.Fix, +ck: Maybe<&2, Ss.Call>, +l: Nat, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +r: Gc.Regs, +r2: Gc.Regs, rg: Go.Regs.go(y, q, ck, l, r, r2)) ->
  S.In([Gc.Spot{0n, 1n}, Gc.Spot{old, Re.Ahead()}, Gc.Spot{Nat.sub(base, S.Watch.words()), S.Watch.words()}, Gc.Spot{start, Nat.sub(Nat.add(Rt.Layout.spare(y), lim), start)}, Gc.Spot{old, Nat.sub(Gc.Regs.end(r), old)}], old, Nat.sub(Gc.Regs.end(r2), old)):
  match rg:
    case Inr{Tuple{Tuple{Tuple{+p, Tuple{+e, Tuple{_, +le}}}, _}, _}}:
      Inr{Inl{(K.le.refl(old), far(old, Gc.Regs.end(r2), p, e, le))}}
    case Inl{Tuple{+a, +b}}:
      +ee = {bumped(r, r2, a, b) : {Gc.Regs.end(r2) == Gc.Regs.end(r) : Nat}}
      Inr{Inr{Inr{Inr{Inl{(K.le.refl(old), (%Equal.sym(Nat, Gc.Regs.end(r2), Gc.Regs.end(r), ee) : Gc.Le(Nat.add(Nat.sub(_, old), old), Nat.add(Nat.sub(Gc.Regs.end(r), old), old)); K.le.refl(Nat.add(Nat.sub(Gc.Regs.end(r), old), old))))}}}}}

def places(+y: Rt.Layout, +q: Ss.Fix, +ck: Maybe<&2, Ss.Call>, +l: Nat, +i: Nat, +j: Nat, s: S.Space, s2: S.Space, sa: Go.Same(s, s2), rg: Go.Regs.go(y, q, ck, l, Go.Space.regs(s), Go.Space.regs(s2))) ->
  Ki.Places.in(S.Spaces.spans([S.Lane{j, s2}], y), List.append(&2, Gc.Spot, Re.Whole([S.Lane{i, s}], 0n), S.Spaces.spans([S.Lane{i, s}], y))):
  match s s2 sa rg:
    case S.Space{+start, +lim, +base, +old, +r, +w} S.Space{+start2, +lim2, +base2, +old2, +r2, +w2} Tuple{+e1, Tuple{+e2, Tuple{+e3, +e4}}} rg:
      +qs = {List.append(&2, Gc.Spot, Re.Whole([S.Lane{i, S.Space{start, lim, base, old, r, w}}], 0n), S.Spaces.spans([S.Lane{i, S.Space{start, lim, base, old, r, w}}], y)) : Spots()}
      %Equal.sym(Nat, start2, start, e1) : Ki.Places.in(S.Spaces.spans([S.Lane{j, S.Space{_, lim2, base2, old2, r2, w2}}], y), qs)
      %Equal.sym(Nat, lim2, lim, e2) : Ki.Places.in(S.Spaces.spans([S.Lane{j, S.Space{start, _, base2, old2, r2, w2}}], y), qs)
      %Equal.sym(Nat, base2, base, e3) : Ki.Places.in(S.Spaces.spans([S.Lane{j, S.Space{start, lim, _, old2, r2, w2}}], y), qs)
      %Equal.sym(Nat, old2, old, e4) : Ki.Places.in(S.Spaces.spans([S.Lane{j, S.Space{start, lim, base, _, r2, w2}}], y), qs)
      (Inr{Inr{Inl{(K.le.refl(Nat.sub(base, S.Watch.words())), K.le.refl(Nat.add(S.Watch.words(), Nat.sub(base, S.Watch.words()))))}}},
        (Inr{Inr{Inr{Inl{(K.le.refl(start), K.le.refl(Nat.add(Nat.sub(Nat.add(Rt.Layout.spare(y), lim), start), start)))}}}},
          (end(y, q, ck, l, start, lim, base, old, r, r2, rg), Unit{})))

def grow.on(+y: Rt.Layout, +q: Ss.Fix, +ck: Maybe<&2, Ss.Call>, +ss: Lanes(), +s: S.Space, +s2: S.Space, sa: Go.Same(s, s2), rg: Go.Regs.go(y, q, ck, 0n, Go.Space.regs(s), Go.Space.regs(s2)), a: Sigma<&2, &2, Nat, i => {Re.Lanes.only(ss, 0n) == [S.Lane{i, s}] : Lanes()}>, b: Sigma<&2, &2, Nat, i => {Re.Lanes.only(P.Lanes.put(ss, 0n, s2), 0n) == [S.Lane{i, s2}] : Lanes()}>) ->
  Ki.Places.in(Re.Own.spans(P.Lanes.put(ss, 0n, s2), 0n, y), Re.Own.all(ss, 0n, y)):
  match a b:
    case Tuple{+i, e} Tuple{+j, d}:
      %Equal.sym(Lanes(), Re.Lanes.only(P.Lanes.put(ss, 0n, s2), 0n), [S.Lane{j, s2}], d) : Ki.Places.in(S.Spaces.spans(_, y), Re.Own.all(ss, 0n, y))
      %Equal.sym(Lanes(), Re.Lanes.only(ss, 0n), [S.Lane{i, s}], e) : Ki.Places.in(S.Spaces.spans([S.Lane{j, s2}], y), List.append(&2, Gc.Spot, Re.Whole(_, 0n), S.Spaces.spans(_, y)))
      places(y, q, ck, 0n, i, j, s, s2, sa, rg)

def grow.at(l: Nat, +y: Rt.Layout, +q: Ss.Fix, +ck: Maybe<&2, Ss.Call>, +ss: Lanes(), +s: S.Space, +s2: S.Space, of: Ap.Of(ss, l, s), sa: Go.Same(s, s2), rg: Go.Regs.go(y, q, ck, l, Go.Space.regs(s), Go.Space.regs(s2))) ->
  Gc.Alt({Nat.is_eq(l, 0n) == False{} : Bool}, Ki.Places.in(Re.Own.spans(P.Lanes.put(ss, l, s2), 0n, y), Re.Own.all(ss, 0n, y))):
  match l of rg:
    case 1n+_ _ _:
      Inl{{==}}
    case 0n of rg:
      Inr{grow.on(y, q, ck, ss, s, s2, sa, rg, only.some(ss, 0n, s, of), only.some(P.Lanes.put(ss, 0n, s2), 0n, s2, Nx.put.of(ss, 0n, s2, {==})))}

# LEMMA
def grow(+h: L.Here, +q: Ss.Fix, +ck: Maybe<&2, Ss.Call>, +m: H.Mem(), +shown: Spots(), +notes: Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space, +of: Ap.Of(ss, L.Here.l(h), s), sh: Js.Shift(Ki.Prog(h), q, L.Here.l(h), ck, s, s2)) -> Ki.Grows(h, S.Cells{m, shown, notes, ss}, Js.Now(m, shown, notes, ss, L.Here.l(h), s2)):
  match sh:
    case Tuple{sa, Tuple{rg, _}}:
      grow.at(L.Here.l(h), N.Prog.layout(Ki.Prog(h)), q, ck, ss, s, s2, of, sa, rg)
