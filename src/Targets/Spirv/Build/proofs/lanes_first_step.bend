# The pass in which the first lane decides, as a step of ./lanes_rest.bend
# ========================================================================
#
# It writes in zones of the lane, and no cell of the state is another one: Step of ./lanes_rest.bend, with the same cells before and after, no record and no note that goes away. This is for any turn of the first lane of that kind.

import Base
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/writes.bend as W
import ./lanes_apart.bend as Ap
import ./lanes_first_zones.bend as Fz
import ./lanes_lists.bend as Ll
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_rest_real.bend as Rr
import ./lanes_saved.bend as Sa
import ./lanes_state.bend as S

def Spots() -> Data:
  List<&2, Gc.Spot>

def Lanes() -> Data:
  List<&2, S.Lane>

# Lists of places
# ---------------

def had.con(ps: Spots(), +qs: Spots(), +x: Gc.Spot, h: Re.All.had(ps, qs)) -> Re.All.had(ps, Con{x, qs}):
  match ps x h:
    case Nil{} _ _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest} Gc.Spot{+b, +m} Tuple{h0, h1}:
      (Inr{h0}, had.con(rest, qs, Gc.Spot{b, m}, h1))

def had.app(ps: Spots(), +qs: Spots()) -> Re.All.had(ps, List.append(&2, Gc.Spot, ps, qs)):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest}:
      (Inl{({==}, {==})}, had.con(rest, List.append(&2, Gc.Spot, rest, qs), Gc.Spot{a, n}, had.app(rest, qs)))

def had.self(ps: Spots()) -> Re.All.had(ps, ps):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest}:
      (Inl{({==}, {==})}, had.con(rest, rest, Gc.Spot{a, n}, had.self(rest)))

# The end of its space
# --------------------

def nil.back(ps: Spots(), +hi: Nat, h: Ap.Within(ps, 0n, hi)) -> Ap.Within(List.append(&2, Gc.Spot, ps, Nil{}), 0n, hi):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{b, r}:
      (b, nil.back(rest, hi, r))

def last(ps: Spots(), +qs: Spots(), +hi: Nat, h: Ap.Within(List.append(&2, Gc.Spot, ps, qs), 0n, hi)) -> Ap.Within(qs, 0n, hi):
  match ps h:
    case Nil{} h:
      h
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{_, r}:
      last(rest, qs, hi, r)

def only.pick(b: Bool, +k: Nat, +s: S.Space, +rest: Lanes(), +l: Nat, +y: Rt.Layout, +hi: Nat, h: Gc.And(Ap.Within(S.Space.spans(y, s), 0n, hi), Ap.Within(S.Spaces.spans(Re.Lanes.only(rest, l), y), 0n, hi))) ->
  Ap.Within(S.Spaces.spans(Bool.pick(Lanes(), b, [S.Lane{k, s}], Re.Lanes.only(rest, l)), y), 0n, hi):
  match b h:
    case True{} Tuple{a, _}:
      nil.back(S.Space.spans(y, s), hi, a)
    case False{} Tuple{_, c}:
      c

def only.next(+k: Nat, +s: S.Space, +rest: Lanes(), +l: Nat, +y: Rt.Layout, +hi: Nat, h: Gc.And(Ap.Within(S.Space.spans(y, s), 0n, hi), Ap.Within(S.Spaces.spans(rest, y), 0n, hi)), f: Ap.Within(S.Spaces.spans(rest, y), 0n, hi) -> Ap.Within(Re.Own.spans(rest, l, y), 0n, hi)) ->
  Ap.Within(Re.Own.spans(Con{S.Lane{k, s}, rest}, l, y), 0n, hi):
  match h:
    case (a, b):
      only.pick(Nat.is_eq(k, l), k, s, rest, l, y, hi, (a, f(b)))

def only(ss: Lanes(), +l: Nat, +y: Rt.Layout, +hi: Nat, h: Ap.Within(S.Spaces.spans(ss, y), 0n, hi)) -> Ap.Within(Re.Own.spans(ss, l, y), 0n, hi):
  match ss:
    case Nil{}:
      Unit{}
    case Con{S.Lane{+k, +s}, +rest}:
      only.next(k, s, rest, l, y, hi, Ll.within.app(S.Space.spans(y, s), S.Spaces.spans(rest, y), 0n, hi, h), z => only(rest, l, y, hi, z))

def ends.of(+y: Rt.Layout, +u: Mm.Buffers, +w: Mm.Buffers, +shown: Spots(), +notes: Spots(), +ss: Lanes(), +n: U32, +e: {W.Size(w, 1) == Some{n} : Maybe<&2, U32>}, h: Ap.Within(List.append(&2, Gc.Spot, shown, List.append(&2, Gc.Spot, notes, S.Spaces.spans(ss, y))), 0n, U32.to_nat(U32.shrn(n, 1n)))) ->
  Hp.Ex(U32, n => Gc.And({W.Size(w, 1) == Some{n} : Maybe<&2, U32>}, Ap.Within(Re.Own.spans(ss, 0n, y), 0n, U32.to_nat(U32.shrn(n, 1n))))):
  +hi = U32.to_nat(U32.shrn(n, 1n))
  (n, (e, only(ss, 0n, y, hi, last(notes, S.Spaces.spans(ss, y), hi, last(shown, List.append(&2, Gc.Spot, notes, S.Spaces.spans(ss, y)), hi, h)))))

def ends(+g: N.Prog, cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +sz: {W.Size(w, 1) == W.Size(u, 1) : Maybe<&2, U32>}, h: N.Cells.real(N.Prog.layout(g), u, cs)) -> Re.Ends.right(0n, g, cs, w):
  match cs h:
    case S.Cells{_, +shown, +notes, +ss} Tuple{_, Tuple{+n, Tuple{+e, r}}}:
      ends.of(N.Prog.layout(g), u, w, shown, notes, ss, n, Equal.trans(Maybe<&2, U32>, W.Size(w, 1), W.Size(u, 1), Some{n}, sz, e), r)

# The cells
# ---------

def cells(+y: Rt.Layout, cs: S.Cells, +f: S.Cells.fine(y, cs), +o: N.Spaces.order(N.Cells.lanes(cs), y), +w: N.Spaces.few(N.Cells.lanes(cs))) -> Re.Cells.step(y, 0n, Nil{}, Nil{}, cs, cs):
  match cs f o w:
    case S.Cells{+m, +shown, +notes, +ss} +f +o +w:
      ((f, f), (((Nil{}, ({==}, Unit{})), {==}), (((((Nil{}, (notes, ({==}, (Unit{}, had.self(notes))))), had.app(notes, Nil{})), (Unit{}, Unit{})), ((o, w), (Nil{}, ({==}, Unit{})))))))

def fits.of(+u: Mm.Buffers, +w: Mm.Buffers, +sz: {W.Size(w, 1) == W.Size(u, 1) : Maybe<&2, U32>}, h: Re.Memory.fits(u)) -> Re.Memory.fits(w):
  match h:
    case (+n, (+e, l)):
      (n, (Equal.trans(Maybe<&2, U32>, W.Size(w, 1), W.Size(u, 1), Some{n}, sz, e), l))

# LAW. u: before the pass, w: after it
def step(+g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ro: Re.Room(N.Prog.two(g)), +k: Sa.Keeps(Re.Zones(g, 0n, cs, Nil{}, Fz.Links(), Nil{}), u, w), +f: S.Cells.fine(N.Prog.layout(g), cs), +o: N.Spaces.order(N.Cells.lanes(cs), N.Prog.layout(g)), +fw: N.Spaces.few(N.Cells.lanes(cs)),
  +re: N.Cells.real(N.Prog.layout(g), u, cs), +mf: Re.Memory.fits(u)) -> Re.Step(g, 0n, Nil{}, Fz.Links(), Nil{}, cs, cs, u, w):
  +sz = {Rr.size.keeps(Re.Zones(g, 0n, cs, Nil{}, Fz.Links(), Nil{}), u, w, 1, k, {==}) : {W.Size(w, 1) == W.Size(u, 1) : Maybe<&2, U32>}}
  (({==}, ro), (k, (cells(N.Prog.layout(g), cs, f, o, fw), ((Inl{{==}}, Unit{}), (Fz.fine(), (ends(g, cs, u, w, sz, re), fits.of(u, w, sz, mf)))))))
