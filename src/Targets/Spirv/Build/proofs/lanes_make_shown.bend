# lanes: what the checkpoint keeps when the pieces come
# =====================================================
#
# N.Check.kept of lanes_now.bend after Pieces.make: no lane writes between the old space of one lane and the end b of the checkpoint, each shown cell is on one side of b, and those before b point only to such ones. Without a
# checkpoint the memory of one lane was so (Whole of lanes_make.bend), and with one it was said before, and the new shown cells are behind b.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Lh
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Machine/group.bend as G
import ../../tuning.bend as Tu
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_fresh.bend as Fr
import ./lanes_show.bend as Sh
import ./lanes_checkpoint.bend as Ck
import ./lanes_ground.bend as E
import ./lanes_ground_turn.bend as Gt
import ./lanes_ground_start.bend as Eg
import ./lanes_make_memory.bend as Mx

# The sides
# ---------

def sides.app(xs: H.Spots(), +ys: H.Spots(), +b: Nat, h: N.Shown.sides(xs, b), g: N.Shown.sides(ys, b)) -> N.Shown.sides(Ap.app(xs, ys), b):
  match xs h:
    case Nil{} _:
      g
    case Con{Gc.Spot{_, _}, rest} Tuple{c, t}:
      (c, sides.app(rest, ys, b, t, g))

def sides.before(ps: H.Spots(), +lo: Nat, +b: Nat, h: Ap.Within(ps, lo, b)) -> N.Shown.sides(ps, b):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{_, _}, rest} Tuple{Tuple{_, c}, t}:
      (Inl{c}, sides.before(rest, lo, b, t))

def sides.behind(ps: H.Spots(), +lo: Nat, +hi: Nat, +b: Nat, +le: Gc.Le(b, lo), h: Ap.Within(ps, lo, hi)) -> N.Shown.sides(ps, b):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, _}, rest} Tuple{Tuple{c, _}, t}:
      (Inr{K.le.trans(b, lo, a, le, c)}, sides.behind(rest, lo, hi, b, le, t))

# The cells before b
# ------------------

def pick.app(c: Bool, +x: Gc.Spot, +xs: H.Spots(), +ys: H.Spots()) -> {Bool.pick(List<&2, Gc.Spot>, c, Con{x, Ap.app(xs, ys)}, Ap.app(xs, ys)) == Ap.app(Bool.pick(List<&2, Gc.Spot>, c, Con{x, xs}, xs), ys) : H.Spots()}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def low.app(xs: H.Spots(), +ys: H.Spots(), +b: Nat) -> {N.Shown.low(Ap.app(xs, ys), b) == Ap.app(N.Shown.low(xs, b), N.Shown.low(ys, b)) : H.Spots()}:
  match xs:
    case Nil{}:
      {==}
    case Con{Gc.Spot{+a, +n}, +rest}:
      %Equal.sym(H.Spots(), N.Shown.low(Ap.app(rest, ys), b), Ap.app(N.Shown.low(rest, b), N.Shown.low(ys, b)), low.app(rest, ys, b)) :
        {Bool.pick(List<&2, Gc.Spot>, Nat.is_le(Nat.add(n, a), b), Con{Gc.Spot{a, n}, _}, _) == Ap.app(Bool.pick(List<&2, Gc.Spot>, Nat.is_le(Nat.add(n, a), b), Con{Gc.Spot{a, n}, N.Shown.low(rest, b)}, N.Shown.low(rest, b)), N.Shown.low(ys, b)) : H.Spots()}
      pick.app(Nat.is_le(Nat.add(n, a), b), Gc.Spot{a, n}, N.Shown.low(rest, b), N.Shown.low(ys, b))

def low.all(ps: H.Spots(), +lo: Nat, +b: Nat, h: Ap.Within(ps, lo, b)) -> {N.Shown.low(ps, b) == ps : H.Spots()}:
  match ps h:
    case Nil{} _:
      {==}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{Tuple{_, c}, t}:
      %Equal.sym(Bool, Nat.is_le(Nat.add(n, a), b), True{}, c) : {Bool.pick(List<&2, Gc.Spot>, _, Con{Gc.Spot{a, n}, N.Shown.low(rest, b)}, N.Shown.low(rest, b)) == Con{Gc.Spot{a, n}, rest} : H.Spots()}
      %Equal.sym(H.Spots(), N.Shown.low(rest, b), rest, low.all(rest, lo, b, t)) : {Con{Gc.Spot{a, n}, _} == Con{Gc.Spot{a, n}, rest} : H.Spots()}
      {==}

def not.le.of(c: Bool, +a: Nat, +b: Nat, +h: Gc.Le(1n+b, a), e: {Nat.is_le(a, b) == c : Bool}) -> {c == False{} : Bool}:
  match c:
    case True{}:
      K.ff(({True{} == False{} : Bool}), Equal.trans(Bool, False{}, Nat.is_le(1n+b, b), True{}, Equal.sym(Bool, Nat.is_le(1n+b, b), False{}, Na.succ.not(b)), K.le.trans(1n+b, a, b, h, e)))
    case False{}:
      {==}

def not.le(+a: Nat, +b: Nat, +h: Gc.Le(1n+b, a)) -> {Nat.is_le(a, b) == False{} : Bool}:
  not.le.of(Nat.is_le(a, b), a, b, h, {==})

# the cells behind b are none of them
def low.none(ps: H.Spots(), +lo: Nat, +hi: Nat, +b: Nat, +le: Gc.Le(1n+b, lo), h: Ap.Within(ps, lo, hi)) -> {N.Shown.low(ps, b) == Nil{} : H.Spots()}:
  match ps h:
    case Nil{} _:
      {==}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{Tuple{c, _}, t}:
      %Equal.sym(Bool, Nat.is_le(Nat.add(n, a), b), False{}, not.le(Nat.add(n, a), b, K.le.trans(1n+b, lo, Nat.add(n, a), le, K.le.trans(lo, a, Nat.add(n, a), c, K.le.right(n, a))))) : {Bool.pick(List<&2, Gc.Spot>, _, Con{Gc.Spot{a, n}, N.Shown.low(rest, b)}, N.Shown.low(rest, b)) == Nil{} : H.Spots()}
      low.none(rest, lo, hi, b, le, t)

# Without a checkpoint
# --------------------

# cells that end before the word x
def below.within(ps: H.Spots(), +x: Nat, h: S.Spots.below(ps, x)) -> Ap.Within(ps, 0n, x):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{l, t}:
      ((K.le.of_zero(a), (%K.add.comm(a, n) : Gc.Le(_, x); l)), below.within(rest, x, t))

def last.of(+m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +s: S.Space, h: S.Cells.fine(Tu.layout(), S.Cells{m, shown, notes, [S.Lane{0n, s}]})) -> S.Cells.last(Tu.layout(), shown, notes, [S.Lane{0n, s}]):
  match h:
    case (_, (a, _)):
      a

# the frames that the first lane watches are before the old space of one lane
def watch(+base: Nat, eb: {base == Rt.Layout.start(Tu.layout()) : Nat}) -> Gc.Le(Nat.add(S.Watch.words(), Nat.sub(base, S.Watch.words())), Rt.Layout.old(Tu.layout())):
  %Equal.sym(Nat, base, Rt.Layout.start(Tu.layout()), eb) : Gc.Le(Nat.add(S.Watch.words(), Nat.sub(_, S.Watch.words())), Rt.Layout.old(Tu.layout()))
  {==}

# x: where the pieces begin, b: where the checkpoint ends
def clear(+b: Nat, +x: Nat, +n: Nat, +p: Nat, +nb: Nat, +k: Nat, +base: Nat, +e: Nat, +next: Nt.Wd, +notes: H.Spots(), +lb: Gc.Le(Rt.Layout.old(Tu.layout()), b), +bx: Gc.Le(b, x), +eb: {base == Rt.Layout.start(Tu.layout()) : Nat}, old: Hp.Spots.apart(notes, Rt.Layout.old(Tu.layout()), Nat.sub(b, Rt.Layout.old(Tu.layout())))) ->
    Hp.Spots.apart(Ap.app(Ap.app(Fr.Pieces(n, x, p), notes), S.Spaces.spans([S.Lane{0n, Ck.After(Tu.layout(), k, base, n, x, p, nb, e, next)}], Tu.layout())), Rt.Layout.old(Tu.layout()), Nat.sub(b, Rt.Layout.old(Tu.layout()))):
  Eg.clear.made(Tu.layout(), b, x, n, p, nb, k, base, e, next, notes, lb, bx, old, Inl{watch(base, eb)})

def Notes.below(+notes: H.Spots(), +old: Nat, h: S.Spots.below(notes, old), +k: Nat, +eo: {old == Rt.Layout.old(Tu.layout()) : Nat}) -> Hp.Spots.apart(notes, Rt.Layout.old(Tu.layout()), k):
  Eg.notes.before(notes, Rt.Layout.old(Tu.layout()), k, (%eo : S.Spots.below(notes, _); h))

# What is shown has words, behind the start of the old space, and the notes are behind the checkpoint
# ---------------------------------------------------------------------------------------------------

def real.cells(ps: H.Spots(), +y: Rt.Layout, +lo: Nat, +hi: Nat, +ol: Gc.Le(Rt.Layout.old(y), lo), h: Ap.Within(ps, lo, hi)) -> N.Shown.real(H.Spots.cells(ps), y):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{_, 0n}, rest} Tuple{_, t}:
      real.cells(rest, y, lo, hi, ol, t)
    case Con{Gc.Spot{+a, 1n+(+n)}, rest} Tuple{Tuple{l, _}, t}:
      ((K.le.of_zero(n), K.le.trans(Rt.Layout.old(y), lo, a, ol, l)), real.cells(rest, y, lo, hi, ol, t))

def real.join(xs: H.Spots(), +ys: H.Spots(), +y: Rt.Layout, h: N.Shown.real(xs, y), g: N.Shown.real(ys, y)) -> N.Shown.real(Ap.app(xs, ys), y):
  match xs h:
    case Nil{} _:
      g
    case Con{Gc.Spot{_, _}, rest} Tuple{c, t}:
      (c, real.join(rest, ys, y, t, g))

def pieces.past(n: Nat, +x: Nat, +p: Nat, +notes: H.Spots(), +b: Nat, +bx: Gc.Le(b, x), g: N.Notes.past(notes, b)) -> N.Notes.past(Ap.app(Fr.Pieces(n, x, p), notes), b):
  match n:
    case 0n:
      g
    case 1n+j:
      (bx, pieces.past(j, Nat.add(p, x), p, notes, b, K.le.trans(b, x, Nat.add(p, x), bx, K.le.right(p, x)), g))

# LEMMA: the first checkpoint
def none.kept(+d: Ss.Call, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +olds: H.Spots(), +s: S.Space, +old: Nat, +top: Nat, +mark: Nat, +x: Nat, +n: Nat, +p: Nat, +nb: Nat, +k: Nat, +base: Nat, +e: Nat, +next: Nt.Wd, +ag: Gc.Spots.aged(olds, old, top, mark), +tx: Gc.Le(top, x), +eo: {old == Rt.Layout.old(Tu.layout()) : Nat}, +eb: {base == Rt.Layout.start(Tu.layout()) : Nat}, +zs: {shown == Nil{} : H.Spots()}, +zn: {notes == Nil{} : H.Spots()},
  bs: S.Spots.below(shown, old), bn: S.Spots.below(notes, old), cl: Lh.Closed(Ap.app(H.Spots.cells(olds), shown), Ap.app(H.Spots.cells(olds), shown), m), past: N.Spaces.past([S.Lane{0n, Ck.After(Tu.layout(), k, base, n, x, p, nb, e, next)}], x)) -> N.Check.kept(Tu.layout(), Some{d}, x, G.Mode.many(), S.Cells{m, Ap.app(H.Spots.cells(olds), shown), Ap.app(Fr.Pieces(n, x, p), notes), [S.Lane{0n, Ck.After(Tu.layout(), k, base, n, x, p, nb, e, next)}]}):
  +ox = {K.le.trans(old, top, x, Ap.aged.le(olds, old, top, mark, ag), tx) : Gc.Le(old, x)}
  +cw = {Mx.widen(H.Spots.cells(olds), old, top, x, tx, Sh.cells.within(olds, old, top, Ap.aged.within(olds, old, top, mark, ag))) : Ap.Within(H.Spots.cells(olds), 0n, x)}
  +sw = {Mx.widen(shown, 0n, old, x, ox, below.within(shown, old, bs)) : Ap.Within(shown, 0n, x)}
  +lx = {(%eo : Gc.Le(_, x); ox) : Gc.Le(Rt.Layout.old(Tu.layout()), x)}
  ((past, clear(x, x, n, p, nb, k, base, e, next, notes, lx, K.le.refl(x), eb, Notes.below(notes, old, bn, Nat.sub(x, Rt.Layout.old(Tu.layout())), eo))),
    (sides.app(H.Spots.cells(olds), shown, x, sides.before(H.Spots.cells(olds), 0n, x, cw), sides.before(shown, 0n, x, sw)),
      ((%Equal.sym(H.Spots(), N.Shown.low(Ap.app(H.Spots.cells(olds), shown), x), Ap.app(H.Spots.cells(olds), shown), low.all(Ap.app(H.Spots.cells(olds), shown), 0n, x, Mx.within.app(H.Spots.cells(olds), shown, 0n, x, cw, sw))) : Lh.Closed(_, _, m); cl), (real.join(H.Spots.cells(olds), shown, Tu.layout(), real.cells(olds, Tu.layout(), old, top, (%eo : Gc.Le(_, old); K.le.refl(old)), Ap.aged.within(olds, old, top, mark, ag)), (%Equal.sym(H.Spots(), shown, Nil{}, zs) : N.Shown.real(_, Tu.layout()); Unit{})),
        Gt.past.join(Ap.app(Fr.Pieces(n, x, p), notes), Nil{}, x, pieces.past(n, x, p, notes, x, K.le.refl(x), (%Equal.sym(H.Spots(), notes, Nil{}, zn) : N.Notes.past(_, x); Unit{})), Unit{})))))

# LEMMA: a checkpoint that stays
def some.kept(+d: Ss.Call, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +olds: H.Spots(), +ss: List<&2, S.Lane>, +old: Nat, +top: Nat, +mark: Nat, +b: Nat, +x: Nat, +n: Nat, +p: Nat, +nb: Nat, +k: Nat, +base: Nat, +e: Nat, +next: Nt.Wd, +ag: Gc.Spots.aged(olds, old, top, mark), +lb: Gc.Le(Rt.Layout.old(Tu.layout()), b), +bo: Gc.Le(1n+b, old), +bx: Gc.Le(b, x), +eb: {base == Rt.Layout.start(Tu.layout()) : Nat},
  was: N.Check.kept(Tu.layout(), Some{d}, b, G.Mode.off(), S.Cells{m, shown, notes, ss}), past: N.Spaces.past([S.Lane{0n, Ck.After(Tu.layout(), k, base, n, x, p, nb, e, next)}], b)) -> N.Check.kept(Tu.layout(), Some{d}, b, G.Mode.many(), S.Cells{m, Ap.app(H.Spots.cells(olds), shown), Ap.app(Fr.Pieces(n, x, p), notes), [S.Lane{0n, Ck.After(Tu.layout(), k, base, n, x, p, nb, e, next)}]}):
  match was:
    case ((_, ap), (sd, (cl, (rl, ot)))):
      +cw = {Sh.cells.within(olds, old, top, Ap.aged.within(olds, old, top, mark, ag)) : Ap.Within(H.Spots.cells(olds), old, top)}
      +le = {K.le.trans(b, 1n+b, old, K.le.right(1n, b), bo) : Gc.Le(b, old)}
      ((past, clear(b, x, n, p, nb, k, base, e, next, notes, lb, bx, eb, L.fst(Hp.Spots.apart(notes, Rt.Layout.old(Tu.layout()), Nat.sub(b, Rt.Layout.old(Tu.layout()))), Hp.Spots.apart(S.Spaces.spans(ss, Tu.layout()), Rt.Layout.old(Tu.layout()), Nat.sub(b, Rt.Layout.old(Tu.layout()))), Ap.apart.app(notes, S.Spaces.spans(ss, Tu.layout()), Rt.Layout.old(Tu.layout()), Nat.sub(b, Rt.Layout.old(Tu.layout())), ap)))),
        (sides.app(H.Spots.cells(olds), shown, b, sides.behind(H.Spots.cells(olds), old, top, b, le, cw), sd),
          ((%Equal.sym(H.Spots(), N.Shown.low(Ap.app(H.Spots.cells(olds), shown), b), N.Shown.low(shown, b), Equal.trans(H.Spots(), N.Shown.low(Ap.app(H.Spots.cells(olds), shown), b), Ap.app(N.Shown.low(H.Spots.cells(olds), b), N.Shown.low(shown, b)), N.Shown.low(shown, b), low.app(H.Spots.cells(olds), shown, b),
            (%Equal.sym(H.Spots(), N.Shown.low(H.Spots.cells(olds), b), Nil{}, low.none(H.Spots.cells(olds), old, top, b, bo, cw)) : {Ap.app(_, N.Shown.low(shown, b)) == N.Shown.low(shown, b) : H.Spots()}; {==}))) : Lh.Closed(_, _, m); cl), (real.join(H.Spots.cells(olds), shown, Tu.layout(), real.cells(olds, Tu.layout(), old, top, K.le.trans(Rt.Layout.old(Tu.layout()), b, old, lb, le), Ap.aged.within(olds, old, top, mark, ag)), rl), Gt.past.join(Ap.app(Fr.Pieces(n, x, p), notes), Nil{}, b, pieces.past(n, x, p, notes, b, bx, Gt.others.notes(Tu.layout(), b, m, shown, notes, ss, ot)), Unit{})))))
