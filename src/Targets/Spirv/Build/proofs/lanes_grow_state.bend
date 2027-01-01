# The state stays, when the host changed only its words
# ==============================================================
#
# The clauses of lanes_now.bend on all tasks, all records and all lanes, on top of lanes_still_lane.bend and lanes_still_task.bend. The number o of the lanes that are done is not changed here.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice_view.bend as Sv
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_now.bend as N
import ./lanes_grow.bend as Q
import ./lanes_grow_lane.bend as L
import ./lanes_host.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_grow_held.bend as Hd
import ./lanes_words.bend as Lw
import ./lanes_solo_answer.bend as Sh
import ./lanes_holds.bend as Ho
import ./lanes_grow_task.bend as T
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ./lanes_fresh_code.bend as Fc
import ./lanes_links.bend as Ln
import ./lanes_clean_code.bend as Cc
import ./lanes_sole.bend as Ec
import ./lanes_sole_none.bend as En
import ./lanes_sole_step.bend as Eo
import ./lanes_sole_stays.bend as Es
import ./lanes_rest_slots.bend as Is

def Nats() -> Data:
  List<&2, Nat>

def Word32s() -> Data:
  List<&2, U32>

# a lane ended, and there are 64 at most
def Ended(+l: Nat, +r: Q.Host, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Gc.And(Sw.Small(two), Q.Near(l, r, two, bs, cs))

def near(+l: Nat, +r: Q.Host, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, h: Ended(l, r, two, bs, cs)) -> Q.Near(l, r, two, bs, cs):
  match h:
    case (_, n):
      n

def seen(+l: Nat, +r: Q.Host, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, h: Ended(l, r, two, bs, cs), +i: Nat, +v: Mm.Buffers, +hi: {Nat.is_lt(i, 64n) == True{} : Bool}, +vw: S.View.of(bs, i, two, v)) -> Q.Seen(Nat.is_eq(i, l), r, i, two, v, cs):
  match h:
    case (+sm, +n):
      Q.seen(l, r, i, two, v, bs, cs, hi, sm, n, vw)

def first.of(+l: Nat, +r: Q.Host, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, h: Ended(l, r, two, bs, cs)) -> Q.Sim(Nat.is_eq(0n, l), r, two, bs, cs):
  match h:
    case Tuple{+sm, n}:
      Q.first(l, r, two, bs, cs, sm, n)

def Fit(+g: N.Prog) -> Data:
  S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(N.Prog.two(g))))

def fit(+g: N.Prog, +l: Nat, +r: Q.Host, +bs: Mm.Buffers, +cs: Mm.Buffers, h: Ended(l, r, N.Prog.two(g), bs, cs)) -> Fit(g):
  match h:
    case Tuple{+sm, _}:
      Q.small(N.Prog.two(g), sm)

# the host looks at the first slice
def zero(+i: Nat, +l: Nat, +r: Q.Host, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, h: Ended(l, r, two, bs, cs), m: Q.Sim(Nat.is_eq(i, l), r, two, v, u)) -> Q.Sim(Nat.is_eq(i, 0n), r, two, v, u):
  match h:
    case Tuple{_, Tuple{+e, _}}:
      (%e : Q.Sim(Nat.is_eq(i, _), r, two, v, u); m)

def seen.zero(+l: Nat, +r: Q.Host, +two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, h: Ended(l, r, two, bs, cs), m: Q.Seen(Nat.is_eq(0n, l), r, 0n, two, v, cs)) -> Q.Seen(True{}, r, 0n, two, v, cs):
  match h:
    case Tuple{_, Tuple{+e, _}}:
      (%e : Q.Seen(Nat.is_eq(0n, _), r, 0n, two, v, cs); m)

# The memory of the state
# -----------------------

def whole.base(r: Q.Host, +two: Nat, +bs: Mm.Buffers, h: Q.Base(r, two, bs)) -> H.Whole(bs, 1):
  match r h:
    case Q.Host{_, _, _, _} Tuple{_, Tuple{Tuple{a, _}, _}}:
      a

def whole(+l: Nat, +r: Q.Host, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, h: Ended(l, r, two, bs, cs)) -> H.Whole(bs, 1):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, b}}}}:
      whole.base(r, two, bs, b)

# the memory is whole, and has the places
def RealAt(+g: N.Prog, +ks: S.Cells, +bs: Mm.Buffers) -> Data:
  Gc.And(H.Whole(bs, 1), N.Cells.real(N.Prog.layout(g), bs, ks))

def size.same(+bs: Mm.Buffers, +v: Mm.Buffers, +x: U32, e: Sc.Buffer.same(v, bs, 1), +s: {W.Size(bs, 1) == Some{x} : Maybe<&2, U32>}) -> {W.Size(v, 1) == Some{x} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, W.Size(v, 1), W.Size(bs, 1), Some{x}, Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, m => W.Size.of(m), Mm.Buffers.at(v, 1), Mm.Buffers.at(bs, 1), e), s)

def one.view(+bs: Mm.Buffers, +i: Nat, +two: Nat, +v: Mm.Buffers, vw: S.View.of(bs, i, two, v)) -> Sc.Buffer.same(v, bs, 1):
  match vw:
    case Tuple{_, Tuple{_, Tuple{e, _}}}:
      e

def cells.view(+y: Rt.Layout, ks: S.Cells, +bs: Mm.Buffers, +v: Mm.Buffers, +e: Sc.Buffer.same(v, bs, 1), h: N.Cells.real(y, bs, ks)) -> N.Cells.real(y, v, ks):
  match ks h:
    case S.Cells{_, _, _, _} Tuple{a, Tuple{+x, Tuple{+a1, a2}}}:
      (a, (x, (size.same(bs, v, x, e, a1), a2)))

def whole.view(+bs: Mm.Buffers, +v: Mm.Buffers, +e: Sc.Buffer.same(v, bs, 1), h: H.Whole(bs, 1)) -> H.Whole(v, 1):
  match h:
    case Tuple{+x, Tuple{+s, r}}:
      (x, (size.same(bs, v, x, e, s), r))

def real.view(+g: N.Prog, +ks: S.Cells, +i: Nat, +p: S.Space, +bs: Mm.Buffers, +v: Mm.Buffers, +vw: S.View.of(bs, i, N.Prog.two(g), v), h: RealAt(g, ks, bs), of: {S.Spaces.of(N.Cells.lanes(ks), i) == Some{p} : Maybe<&2, S.Space>}) -> Hd.Real(N.Prog.layout(g), ks, i, p, v):
  match h:
    case Tuple{w, c}:
      +e = {one.view(bs, i, N.Prog.two(g), v, vw) : Sc.Buffer.same(v, bs, 1)}
      (whole.view(bs, v, e, w), (of, cells.view(N.Prog.layout(g), ks, bs, v, e, c)))

def real.cells(+g: N.Prog, +ks: S.Cells, +bs: Mm.Buffers, +v: Mm.Buffers, vw: S.View.of(bs, 0n, N.Prog.two(g), v), h: RealAt(g, ks, bs)) -> N.Cells.real(N.Prog.layout(g), v, ks):
  match h:
    case Tuple{_, c}:
      cells.view(N.Prog.layout(g), ks, bs, v, one.view(bs, 0n, N.Prog.two(g), v, vw), c)

# a longer memory has the places too
def size.eq(+bs: Mm.Buffers, +x: U32, +n: U32, +a: {W.Size(bs, 1) == Some{x} : Maybe<&2, U32>}, +b: {W.Size(bs, 1) == Some{n} : Maybe<&2, U32>}) -> {n == x : U32}:
  K.some.inj(U32, n, x, Equal.trans(Maybe<&2, U32>, Some{n}, W.Size(bs, 1), Some{x}, Equal.sym(Maybe<&2, U32>, W.Size(bs, 1), Some{n}, b), a))

def real(+y: Rt.Layout, ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, e: L.Memory.same(bs, cs), h: N.Cells.real(y, bs, ks)) -> N.Cells.real(y, cs, ks):
  match ks e h:
    case S.Cells{_, +shown, +notes, +ss} Tuple{_, Tuple{+n, Tuple{+m, Tuple{Tuple{+n1, +m1}, +le}}}} Tuple{a, Tuple{+x, Tuple{+a1, a2}}}:
      (a, (m, (m1, Ap.within.up(List.append(&2, Gc.Spot, shown, List.append(&2, Gc.Spot, notes, S.Spaces.spans(ss, y))), 0n, U32.to_nat(U32.shrn(x, 1n)), U32.to_nat(U32.shrn(m, 1n)), Sh.shr.mono(x, m, (%size.eq(bs, x, n, a1, n1) : Gc.Le(U32.to_nat(_), U32.to_nat(m)); le)), a2))))

# A word that is there stays when the memory grows
def has.memory(+n: Lr.Nums, +ms: Lw.Marks(), +w: Nt.Wd, +v: Mm.Buffers, +u: Mm.Buffers, +i: Nat, +e: L.Memory.same(v, u), h: Lw.Has(n, ms, w, v, 1, i)) -> Lw.Has(n, ms, w, u, 1, i):
  match h:
    case (+lo, (+hi, (z, (a, c)))):
      (lo, (hi, (z, (Q.read(v, u, Ls.At(i), lo, e, a), Q.read(v, u, U32.add(Ls.At(i), 1), hi, e, c)))))

def word.told(w: Maybe<&2, Nt.Wd>, +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +u: Mm.Buffers, +i: Nat, +e: L.Memory.same(v, u), h: Se.Word.told(w, n, ms, v, i)) -> Se.Word.told(w, n, ms, u, i):
  match w h:
    case None{} _:
      Unit{}
    case Some{+w} h:
      has.memory(n, ms, w, v, u, i, e, h)

def words.told(k: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +m: Ho.Mem(), +v: Mm.Buffers, +u: Mm.Buffers, +a: Nat, +e: L.Memory.same(v, u), h: Se.Words.told(k, n, ms, m, v, a)) -> Se.Words.told(k, n, ms, m, u, a):
  match k h:
    case 0n _:
      Unit{}
    case 1n+p Tuple{x, xs}:
      (word.told(Nt.Wds.get(m, a), n, ms, v, u, a, e, x), words.told(p, n, ms, m, v, u, 1n+a, e, xs))

def spots.told(ps: Ho.Spots(), +n: Lr.Nums, +ms: Lw.Marks(), +m: Ho.Mem(), +v: Mm.Buffers, +u: Mm.Buffers, +e: L.Memory.same(v, u), h: Se.Spots.told(ps, n, ms, m, v)) -> Se.Spots.told(ps, n, ms, m, u):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +k}, rest} Tuple{x, xs}:
      (words.told(k, n, ms, m, v, u, a, e, x), spots.told(rest, n, ms, m, v, u, e, xs))

def told(+n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +u: Mm.Buffers, c: S.Cells, +e: L.Memory.same(v, u), h: Se.Cells.told(n, ms, v, c)) -> Se.Cells.told(n, ms, u, c):
  match c h:
    case S.Cells{+m, +shown, +notes, _} h:
      spots.told(Con{Se.Bottom(), List.append(&2, Gc.Spot, shown, notes)}, n, ms, m, v, u, e, h)

def first(+l: Nat, +r: Q.Host, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +h: Ended(l, r, two, bs, cs)) -> Q.Sim(Nat.is_eq(0n, l), r, two, bs, cs):
  first.of(l, r, two, bs, cs, h)

def memory(+l: Nat, +r: Q.Host, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +h: Ended(l, r, two, bs, cs)) -> L.Memory.same(bs, cs):
  Q.memory(Nat.is_eq(0n, l), r, two, bs, cs, first(l, r, two, bs, cs, h))

# Where an answer of the host stands
# ----------------------------------

def other.bank(r: Q.Host) -> {U32.is_eq(N.Other(Me.Bit(Q.Bank(r))), 1) == Bool.not(Q.Bank(r)) : Bool}:
  match r:
    case Q.Host{True{}, _, _, _}:
      {==}
    case Q.Host{False{}, _, _, _}:
      {==}

def other.word(r: Q.Host) -> {Q.Is.link(Bt.Place(Bool.not(Q.Bank(r)), 0n)) == False{} : Bool}:
  match r:
    case Q.Host{True{}, _, _, _}:
      {==}
    case Q.Host{False{}, _, _, _}:
      {==}

def place.low(c: Bool) -> Gc.Le(1n+Bt.Place(c, 0n), 128n):
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def shown(xs: Word32s(), +j: Nat, +l: Nat, +r: Q.Host, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: U32, +n: Ended(l, r, two, bs, cs), +hj: Gc.Le(Nat.add(j, List.length(&2, U32, xs)), 64n), h: Bt.Shown(xs, j, bs, two, Bool.not(Q.Bank(r)), e)) -> Bt.Shown(xs, j, cs, two, Bool.not(Q.Bank(r)), e):
  match xs hj h:
    case Nil{} _ _:
      Unit{}
    case Con{+x, +rest} +hj Tuple{Tuple{+w, Tuple{a, c}}, more}:
      +hk = {(%K.add.succ(j, List.length(&2, U32, rest)) : Gc.Le(_, 64n); hj) : Gc.Le(1n+Nat.add(j, List.length(&2, U32, rest)), 64n)}
      ((w, (Q.slot(l, r, two, bs, cs, j, Bt.Place(Bool.not(Q.Bank(r)), 0n), w, near(l, r, two, bs, cs, n), K.le.lt(j, 64n, K.le.trans(1n+j, 1n+Nat.add(j, List.length(&2, U32, rest)), 64n, K.le.add(j, List.length(&2, U32, rest)), hk)), place.low(Bool.not(Q.Bank(r))),
          Q.loose.no(Nat.is_eq(j, l), Q.Is.link(Bt.Place(Bool.not(Q.Bank(r)), 0n)), other.word(r)), a), c)),
        shown(rest, 1n+j, l, r, two, bs, cs, e, n, hk, more))

def shows(+xs: Word32s(), +l: Nat, +r: Q.Host, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: U32, +n: Ended(l, r, two, bs, cs), +hj: Gc.Le(List.length(&2, U32, xs), 64n), h: N.Shows(xs, bs, two, N.Other(Me.Bit(Q.Bank(r))), e)) -> N.Shows(xs, cs, two, N.Other(Me.Bit(Q.Bank(r))), e):
  %Equal.sym(Bool, U32.is_eq(N.Other(Me.Bit(Q.Bank(r))), 1), Bool.not(Q.Bank(r)), other.bank(r)) : Bt.Shown(xs, 0n, cs, two, _, e)
  shown(xs, 0n, l, r, two, bs, cs, e, n, hj, (%other.bank(r) : Bt.Shown(xs, 0n, bs, two, _, e); h))

# An offer on a board
# -------------------

def record.word(r: Q.Host, k: Nat, h: Gc.Le(1n+k, 4n)) -> {Q.Is.link(Bt.Place(Bool.not(Q.Bank(r)), 1n+k)) == False{} : Bool}:
  match r k h:
    case Q.Host{True{}, _, _, _} 0n _:
      {==}
    case Q.Host{True{}, _, _, _} 1n _:
      {==}
    case Q.Host{True{}, _, _, _} 2n _:
      {==}
    case Q.Host{True{}, _, _, _} 3n _:
      {==}
    case Q.Host{False{}, _, _, _} 0n _:
      {==}
    case Q.Host{False{}, _, _, _} 1n _:
      {==}
    case Q.Host{False{}, _, _, _} 2n _:
      {==}
    case Q.Host{False{}, _, _, _} 3n _:
      {==}
    case +r 4n+k h:
      K.ff(({Q.Is.link(Bt.Place(Bool.not(Q.Bank(r)), 5n+k)) == False{} : Bool}), h)

def record.low(c: Bool, +k: Nat, +h: Gc.Le(1n+k, 8n)) -> Gc.Le(1n+Bt.Place(c, 1n+k), 128n):
  match c:
    case True{}:
      K.le.trans(1n+k, 8n, 13n, h, {==})
    case False{}:
      K.le.trans(1n+k, 8n, 18n, h, {==})

def few(a: Bool, b: Bool, c: Bool) -> Gc.Le(Nat.add(As.One(a), Nat.add(Nat.double(As.One(b)), Nat.double(Nat.double(As.One(c))))), 7n):
  match a b c:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} False{} False{}:
      {==}
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

def few.word(+x: U32, +k: Nat, h: S.Yes(Nat.is_lt(k, As.Open(x)))) -> Gc.Le(1n+k, 8n):
  K.le.trans(1n+k, As.Open(x), 8n, K.lt.le(k, As.Open(x), h), K.le.trans(As.Open(x), 7n, 8n, few(As.Bit(2n, x), As.Bit(3n, x), As.Bit(4n, x)), {==}))

# a lane that shows an offer is one of xs
def shows.low(j: Nat, xs: Word32s(), +k: Nat, h: S.Yes(Nat.is_lt(k, As.Open(Gr.Nth(j, xs))))) -> Gc.Le(1n+j, List.length(&2, U32, xs)):
  match j xs:
    case 0n Nil{}:
      K.lt.zero((Gc.Le(1n, 0n)), k, h)
    case 1n+j Nil{}:
      K.lt.zero((Gc.Le(2n+j, 0n)), k, h)
    case 0n Con{_, rest}:
      K.le.of_zero(List.length(&2, U32, rest))
    case 1n+j Con{_, rest}:
      shows.low(j, rest, k, h)

def takes.last(+xs: Word32s(), +m: Nat, +j: Nat, +k: Nat, h: As.Takes(xs, m, j, k)) -> S.Yes(Nat.is_lt(k, As.Open(Gr.Nth(j, xs)))):
  match h:
    case (_, (_, a)):
      a

def takes.lane(+xs: Word32s(), +m: Nat, +j: Nat, +k: Nat, +hx: Gc.Le(List.length(&2, U32, xs), 64n), h: As.Takes(xs, m, j, k)) -> {Nat.is_lt(j, 64n) == True{} : Bool}:
  K.le.lt(j, 64n, K.le.trans(1n+j, List.length(&2, U32, xs), 64n, shows.low(j, xs, k, takes.last(xs, m, j, k, h)), hx))

def record(+l: Nat, +r: Q.Host, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +j: Nat, +k: Nat, +x: U32, +n: Ended(l, r, two, bs, cs), +hj: {Nat.is_lt(j, 64n) == True{} : Bool}, +hk: Gc.Le(1n+k, 8n), +nl: {Nat.is_eq(j, l) && Q.Is.link(Bt.Place(Bool.not(Q.Bank(r)), 1n+k)) == False{} : Bool}, h: Bt.Slot.is(bs, two, j, Bt.Place(U32.is_eq(N.Other(Me.Bit(Q.Bank(r))), 1), 1n+k), x)) ->
  Bt.Slot.is(cs, two, j, Bt.Place(U32.is_eq(N.Other(Me.Bit(Q.Bank(r))), 1), 1n+k), x):
  %Equal.sym(Bool, U32.is_eq(N.Other(Me.Bit(Q.Bank(r))), 1), Bool.not(Q.Bank(r)), other.bank(r)) : Bt.Slot.is(cs, two, j, Bt.Place(_, 1n+k), x)
  Q.slot(l, r, two, bs, cs, j, Bt.Place(Bool.not(Q.Bank(r)), 1n+k), x, near(l, r, two, bs, cs, n), hj, record.low(Bool.not(Q.Bank(r)), k, hk), nl, (%other.bank(r) : Bt.Slot.is(bs, two, j, Bt.Place(_, 1n+k), x); h))

def later.of(l: Nat, j: Nat, h: Gc.Le(1n+l, j)) -> {Nat.is_eq(j, l) == False{} : Bool}:
  match l j h:
    case 0n 0n h:
      K.ff(({Nat.is_eq(0n, 0n) == False{} : Bool}), h)
    case 0n 1n+_ _:
      {==}
    case 1n+l 0n h:
      K.ff(({Nat.is_eq(0n, 1n+l) == False{} : Bool}), h)
    case 1n+l 1n+j h:
      later.of(l, j, h)

# a lane after l is not l
def later(+l: Nat, +j: Nat, +o: Nat, +a: Gc.Le(1n+l, o), +b: Gc.Le(o, j)) -> {Nat.is_eq(j, l) == False{} : Bool}:
  later.of(l, j, K.le.trans(1n+l, o, j, a, b))

def wide.word(r: Q.Host, +two: Nat, +b: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +x: U32, +m: Q.Sim(b, r, two, bs, cs), h: S.Link.is(bs, two, U32.add(G.At.width(), N.Other(Me.Bit(Q.Bank(r)))), x)) -> S.Link.is(cs, two, U32.add(G.At.width(), N.Other(Me.Bit(Q.Bank(r)))), x):
  match r m:
    case Q.Host{True{}, +y, +z, +k} +m:
      Q.link(b, Q.Host{True{}, y, z, k}, two, bs, cs, 82n, x, m, {==}, {==}, h)
    case Q.Host{False{}, +y, +z, +k} +m:
      Q.link(b, Q.Host{False{}, y, z, k}, two, bs, cs, 83n, x, m, {==}, {==}, h)

def wide(+xs: Word32s(), +l: Nat, +r: Q.Host, +two: Nat, +w: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: Ended(l, r, two, bs, cs), h: N.Read.wide(xs, bs, two, N.Other(Me.Bit(Q.Bank(r))), w)) -> N.Read.wide(xs, cs, two, N.Other(Me.Bit(Q.Bank(r))), w):
  match h:
    case (a, (+x, (b, c))):
      (a, (x, (wide.word(r, two, Nat.is_eq(0n, l), bs, cs, x, first(l, r, two, bs, cs, n), b), c)))

def wide.low(+xs: Word32s(), +bs: Mm.Buffers, +two: Nat, +b: U32, +w: Nat, h: N.Read.wide(xs, bs, two, b, w)) -> Gc.Le(List.length(&2, U32, xs), w):
  match h:
    case (a, _):
      a

def taken(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Q.Host, +bs: Mm.Buffers, +cs: Mm.Buffers, +id: Nat, +n: Ended(l, r, N.Prog.two(g), bs, cs), +hw: Gc.Le(w, 64n), +ho: Gc.Le(1n+l, o), h: N.Taken(N.Turn{g, q, s, Me.Bit(Q.Bank(r)), e, w}, o, bs, id)) -> N.Taken(N.Turn{g, q, s, Me.Bit(Q.Bank(r)), e, w}, o, cs, id):
  match h:
    case Tuple{+xs, Tuple{+m, Tuple{+j, Tuple{+k, Tuple{Tuple{+a1, a2}, Tuple{a3, Tuple{+a4, Tuple{+a5, a6}}}}}}}}:
      +hx = {K.le.trans(List.length(&2, U32, xs), w, 64n, wide.low(xs, bs, N.Prog.two(g), N.Other(Me.Bit(Q.Bank(r))), w, a4), hw) : Gc.Le(List.length(&2, U32, xs), 64n)}
      (xs, (m, (j, (k, ((a1, a2), (shows(xs, l, r, N.Prog.two(g), bs, cs, e, n, hx, a3), (wide(xs, l, r, N.Prog.two(g), w, bs, cs, n, a4), (a5, record(l, r, N.Prog.two(g), bs, cs, j, k, S.Bytes(id), n, takes.lane(xs, m, j, k, hx, a5), few.word(Gr.Nth(j, xs), k, takes.last(xs, m, j, k, a5)),
        (%Equal.sym(Bool, Nat.is_eq(j, l), False{}, later(l, j, o, ho, a1)) : {_ && Q.Is.link(Bt.Place(Bool.not(Q.Bank(r)), 1n+k)) == False{} : Bool}; {==}), a6)))))))))

def none(+b: Bool, +r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +m: Q.Sim(b, r, two, v, u), h: N.Offers.none(two, v)) -> N.Offers.none(two, u):
  match h:
    case Tuple{+x, Tuple{+y, Tuple{a, Tuple{c, d}}}}:
      (x, (y, (Q.link(b, r, two, v, u, 44n, x, m, {==}, {==}, a), (Q.link(b, r, two, v, u, 45n, y, m, {==}, {==}, c), d))))

# A lane that waits for its turn
# ------------------------------

def offers(l: Nat, +b: Bool, +r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +m: Q.Sim(b, r, two, v, u), h: N.Still.offers(l, v, two)) -> N.Still.offers(l, u, two):
  match l h:
    case 0n h:
      none(b, r, two, v, u, m, h)
    case 1n+_ Tuple{a, c}:
      (Q.link(b, r, two, v, u, 44n, 0, m, {==}, {==}, a), Q.link(b, r, two, v, u, 45n, 0, m, {==}, {==}, c))

def blank.low(+b: Bool, +r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +m: Q.Sim(b, r, two, v, u), h: K.P2(Cc.Read(v, 17, 0), K.P2(Cc.Read(v, 19, 0), K.P2(Cc.Read(v, 21, 0), K.P2(Cc.Read(v, 23, 0), K.P2(Cc.Read(v, 25, 0), Cc.Read(v, 27, 0))))))) -> K.P2(Cc.Read(u, 17, 0), K.P2(Cc.Read(u, 19, 0), K.P2(Cc.Read(u, 21, 0), K.P2(Cc.Read(u, 23, 0), K.P2(Cc.Read(u, 25, 0), Cc.Read(u, 27, 0)))))):
  match h:
    case (a1, (a2, (a3, (a4, (a5, a6))))):
      (Q.control(b, r, two, v, u, 17n, 0, m, {==}, {==}, a1), (Q.control(b, r, two, v, u, 19n, 0, m, {==}, {==}, a2), (Q.control(b, r, two, v, u, 21n, 0, m, {==}, {==}, a3), (Q.control(b, r, two, v, u, 23n, 0, m, {==}, {==}, a4), (Q.control(b, r, two, v, u, 25n, 0, m, {==}, {==}, a5), Q.control(b, r, two, v, u, 27n, 0, m, {==}, {==}, a6))))))

def blank.high(+b: Bool, +r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +m: Q.Sim(b, r, two, v, u), h: K.P2(Cc.Read(v, 29, 0), K.P2(Cc.Read(v, 41, 0), K.P2(Cc.Read(v, 43, 0), K.P2(Cc.Read(v, 51, 0), Cc.Read(v, 55, 0)))))) -> K.P2(Cc.Read(u, 29, 0), K.P2(Cc.Read(u, 41, 0), K.P2(Cc.Read(u, 43, 0), K.P2(Cc.Read(u, 51, 0), Cc.Read(u, 55, 0))))):
  match h:
    case (a1, (a2, (a3, (a4, a5)))):
      (Q.control(b, r, two, v, u, 29n, 0, m, {==}, {==}, a1), (Q.control(b, r, two, v, u, 41n, 0, m, {==}, {==}, a2), (Q.control(b, r, two, v, u, 43n, 0, m, {==}, {==}, a3), (Q.control(b, r, two, v, u, 51n, 0, m, {==}, {==}, a4), Q.control(b, r, two, v, u, 55n, 0, m, {==}, {==}, a5)))))

def blank(+k: Lr.Nums, +b: Bool, +r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +w: Nt.Wd, +m: Q.Sim(b, r, two, v, u), h: Fc.Blank(k, v, w)) -> Fc.Blank(k, u, w):
  match h:
    case (h1, (h2, (h3, h4))):
      (L.has(k, w, b, r, two, v, u, 15n, 30n, {==}, {==}, m, {==}, {==}, {==}, h1), (L.has(k, Nt.Wd.num{0n}, b, r, two, v, u, 22n, 44n, {==}, {==}, m, {==}, {==}, {==}, h2), (blank.low(b, r, two, v, u, m, h3), blank.high(b, r, two, v, u, m, h4))))

# z: it is not the first lane, so the host wrote nothing in it
def helper(+k: Lr.Nums, +b: Bool, +r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +m: Q.Sim(b, r, two, v, u), +z: Q.Sim(False{}, r, two, v, u), h: Fc.Helper(k, v)) -> Fc.Helper(k, u):
  (b0, (k0, (k1, (k2, (k3, (k4, (k5, (k6, (k7, (k8, (k9, k10))))))))))) = h
  (blank(k, b, r, two, v, u, Nt.Wd.raw{Nil{}}, m, b0), (Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 57), Me.Read(v, 0, 57), Some{0}, Q.same(False{}, r, two, v, u, 57n, Q.first.lt(two, 57n, {==}), {==}, z), k0), (Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 64), Me.Read(v, 0, 64), Some{0}, Q.same(False{}, r, two, v, u, 64n, Q.first.lt(two, 64n, {==}), {==}, z), k1), (Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 65), Me.Read(v, 0, 65), Some{0}, Q.same(False{}, r, two, v, u, 65n, Q.first.lt(two, 65n, {==}), {==}, z), k2), (Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 32), Me.Read(v, 0, 32), Some{0}, Q.same(False{}, r, two, v, u, 32n, Q.first.lt(two, 32n, {==}), {==}, z), k3), (Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 33), Me.Read(v, 0, 33), Some{0}, Q.same(False{}, r, two, v, u, 33n, Q.first.lt(two, 33n, {==}), {==}, z), k4), (Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 34), Me.Read(v, 0, 34), Some{0}, Q.same(False{}, r, two, v, u, 34n, Q.first.lt(two, 34n, {==}), {==}, z), k5), (Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 35), Me.Read(v, 0, 35), Some{0}, Q.same(False{}, r, two, v, u, 35n, Q.first.lt(two, 35n, {==}), {==}, z), k6), (Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 36), Me.Read(v, 0, 36), Some{0}, Q.same(False{}, r, two, v, u, 36n, Q.first.lt(two, 36n, {==}), {==}, z), k7), (Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 37), Me.Read(v, 0, 37), Some{0}, Q.same(False{}, r, two, v, u, 37n, Q.first.lt(two, 37n, {==}), {==}, z), k8), (Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 38), Me.Read(v, 0, 38), Some{0}, Q.same(False{}, r, two, v, u, 38n, Q.first.lt(two, 38n, {==}), {==}, z), k9), Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 39), Me.Read(v, 0, 39), Some{0}, Q.same(False{}, r, two, v, u, 39n, Q.first.lt(two, 39n, {==}), {==}, z), k10))))))))))))

def room(+k: Lr.Nums, +b: Bool, +r: Q.Host, +two: Nat, +e: U32, +l: Nat, +ks: S.Cells, +v: Mm.Buffers, +u: Mm.Buffers, +m: Q.Sim(b, r, two, v, u), h: N.Room.idle(k, two, e, l, ks, v)) -> N.Room.idle(k, two, e, l, ks, u):
  match h:
    case Inl{Tuple{a, c}}:
      Inl{(L.made(b, r, two, v, u, e, m, a), blank(k, b, r, two, v, u, Nt.Wd.raw{Nil{}}, m, c))}
    case Inr{Tuple{+x, Tuple{a, c}}}:
      Inr{(x, (a, T.rests(k, ks, b, r, two, v, u, x, m, c)))}

def room.seen(+k: Lr.Nums, +b: Bool, +r: Q.Host, +two: Nat, +e: U32, +l: Nat, +ks: S.Cells, +v: Mm.Buffers, +cs: Mm.Buffers, h: N.Room.idle(k, two, e, l, ks, v), z: Q.Seen(b, r, l, two, v, cs)) -> Hp.Ex(Mm.Buffers, u => Gc.And(S.View.of(cs, l, two, u), N.Room.idle(k, two, e, l, ks, u))):
  match z:
    case (+u, (vw, +m)):
      (u, (vw, room(k, b, r, two, e, l, ks, v, u, m, h)))

def room.at(i: Nat, +l: Nat, +r: Q.Host, +k: Lr.Nums, +two: Nat, +e: U32, +ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: Ended(l, r, two, bs, cs), +hi: {Nat.is_lt(i, 64n) == True{} : Bool}, h: N.Room.at(i, k, two, e, ks, bs)) -> N.Room.at(i, k, two, e, ks, cs):
  match i hi h:
    case 0n _ h:
      room(k, Nat.is_eq(0n, l), r, two, e, 0n, ks, bs, cs, first(l, r, two, bs, cs, n), h)
    case 1n++p +hi Tuple{+v, Tuple{+vw, a}}:
      room.seen(k, Nat.is_eq(1n+p, l), r, two, e, 1n+p, ks, v, cs, a, seen(l, r, two, bs, cs, n, 1n+p, v, hi, vw))

def pieces.read(r: Q.Host, +two: Nat, +b: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +x: U32, +m: Q.Sim(b, r, two, bs, cs), h: S.Link.is(bs, two, U32.add(G.At.pieces(), N.Other(Me.Bit(Q.Bank(r)))), x)) -> S.Link.is(cs, two, U32.add(G.At.pieces(), N.Other(Me.Bit(Q.Bank(r)))), x):
  match r m:
    case Q.Host{True{}, +y, +z, +k} +m:
      Q.link(b, Q.Host{True{}, y, z, k}, two, bs, cs, 52n, x, m, {==}, {==}, h)
    case Q.Host{False{}, +y, +z, +k} +m:
      Q.link(b, Q.Host{False{}, y, z, k}, two, bs, cs, 53n, x, m, {==}, {==}, h)

def due.piece(i: Nat, +l: Nat, +r: Q.Host, +y: Rt.Layout, +two: Nat, +ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: Ended(l, r, two, bs, cs), h: N.Due.piece(i, y, two, N.Other(Me.Bit(Q.Bank(r))), ks, bs)) -> N.Due.piece(i, y, two, N.Other(Me.Bit(Q.Bank(r))), ks, cs):
  match i h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{+q, Tuple{+k, Tuple{+c, Tuple{a, more}}}}:
      (q, (k, (c, (pieces.read(r, two, Nat.is_eq(0n, l), bs, cs, N.Pieces.word(G.Mode.many(), q, k, c), first(l, r, two, bs, cs, n), a), more))))

def still.seen(+i: Nat, +b: Bool, +r: Q.Host, +two: Nat, +v: Mm.Buffers, +cs: Mm.Buffers, h: N.Lane.still(i, v, two), z: Q.Seen(b, r, i, two, v, cs)) -> Hp.Ex(Mm.Buffers, u => Gc.And(S.View.of(cs, i, two, u), N.Lane.still(i, u, two))):
  match h z:
    case Tuple{a, c} Tuple{+u, Tuple{vw, +m}}:
      (u, (vw, (Q.link(b, r, two, v, u, 17n, 0, m, {==}, {==}, a), offers(i, b, r, two, v, u, m, c))))

def waits(+l: Nat, +r: Q.Host, +k: Lr.Nums, +y: Rt.Layout, +two: Nat, +e: U32, +i: Nat, +ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: Ended(l, r, two, bs, cs), +hi: {Nat.is_lt(i, 64n) == True{} : Bool}, h: N.Lane.waits(k, y, two, N.Other(Me.Bit(Q.Bank(r))), e, i, ks, bs)) -> N.Lane.waits(k, y, two, N.Other(Me.Bit(Q.Bank(r))), e, i, ks, cs):
  match h:
    case ((+v, (+vw, a)), (c, d)):
      (still.seen(i, Nat.is_eq(i, l), r, two, v, cs, a, seen(l, r, two, bs, cs, n, i, v, hi, vw)), (room.at(i, l, r, k, two, e, ks, bs, cs, n, hi, c), due.piece(i, l, r, y, two, ks, bs, cs, n, d)))

def due(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Q.Host, +ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, u: S.Task, +n: Ended(l, r, N.Prog.two(g), bs, cs), +hw: Gc.Le(w, 64n), h: N.Task.due(N.Turn{g, q, s, Me.Bit(Q.Bank(r)), e, w}, o, ks, bs, u)) -> N.Task.due(N.Turn{g, q, s, Me.Bit(Q.Bank(r)), e, w}, o, ks, cs, u):
  match u h:
    case S.Task{Some{S.Own{+id, +f, +fs}}, S.Hand.runs{+m}, +p, +es} Tuple{Tuple{Tuple{+o1, +o2}, a1}, Tuple{a2, Tuple{a3, Tuple{+xs, Tuple{+j, Tuple{+k, Tuple{+a4, Tuple{a5, Tuple{+a6, Tuple{+a7, a8}}}}}}}}}}:
      +hx = {K.le.trans(List.length(&2, U32, xs), w, 64n, wide.low(xs, bs, N.Prog.two(g), N.Other(Me.Bit(Q.Bank(r))), w, a6), hw) : Gc.Le(List.length(&2, U32, xs), 64n)}
      (((o1, o2), waits(l, r, N.Prog.nums(g), N.Prog.layout(g), N.Prog.two(g), e, m, ks, bs, cs, n, K.le.lt(m, 64n, K.le.trans(1n+m, w, 64n, o2, hw)), a1)), (a2, (a3, (xs, (j, (k, (a4, (shows(xs, l, r, N.Prog.two(g), bs, cs, e, n, hx, a5), (wide(xs, l, r, N.Prog.two(g), w, bs, cs, n, a6), (a7, record(l, r, N.Prog.two(g), bs, cs, j, k, S.Bytes(id), n, takes.lane(xs, m, j, k, hx, a7), K.le.trans(1n+k, 4n, 8n, a4, {==}),
        Q.loose.no(Nat.is_eq(j, l), Q.Is.link(Bt.Place(Bool.not(Q.Bank(r)), 1n+k)), record.word(r, k, a4)), a8)))))))))))
    case S.Task{None{}, _, _, _} h:
      h
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.leaves{_}, _, _} h:
      h
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.left{}, _, _} h:
      h
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.parks{}, _, _} h:
      h

def opens(ids: Nats(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Q.Host, +owns: Nats(), +bs: Mm.Buffers, +cs: Mm.Buffers, +n: Ended(l, r, N.Prog.two(g), bs, cs), +hw: Gc.Le(w, 64n), +ho: Gc.Le(1n+l, o), h: N.Opens.now(ids, N.Turn{g, q, s, Me.Bit(Q.Bank(r)), e, w}, o, owns, bs)) ->
  N.Opens.now(ids, N.Turn{g, q, s, Me.Bit(Q.Bank(r)), e, w}, o, owns, cs):
  match ids h:
    case Nil{} _:
      Unit{}
    case Con{+id, rest} Tuple{Inl{a}, more}:
      (Inl{a}, opens(rest, g, q, s, e, w, o, l, r, owns, bs, cs, n, hw, ho, more))
    case Con{+id, rest} Tuple{Inr{a}, more}:
      (Inr{taken(g, q, s, e, w, o, l, r, bs, cs, id, n, hw, ho, a)}, opens(rest, g, q, s, e, w, o, l, r, owns, bs, cs, n, hw, ho, more))

def takers(k: Nat, +m: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Q.Host, +ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, +xs: Word32s(), +ts: List<&2, S.Task>, +n: Ended(l, r, N.Prog.two(g), bs, cs), +hw: Gc.Le(w, 64n), h: N.Takers.now(k, m, N.Turn{g, q, s, Me.Bit(Q.Bank(r)), e, w}, o, ks, bs, xs, ts)) ->
  N.Takers.now(k, m, N.Turn{g, q, s, Me.Bit(Q.Bank(r)), e, w}, o, ks, cs, xs, ts):
  match k h:
    case 0n _:
      Unit{}
    case 1n+k Tuple{Inl{a}, more}:
      (Inl{a}, takers(k, 1n+m, g, q, s, e, w, o, l, r, ks, bs, cs, xs, ts, n, hw, more))
    case 1n+k Tuple{Inr{Inl{a}}, more}:
      (Inr{Inl{a}}, takers(k, 1n+m, g, q, s, e, w, o, l, r, ks, bs, cs, xs, ts, n, hw, more))
    case 1n+k Tuple{Inr{Inr{Tuple{+u, Tuple{a, Tuple{b, d}}}}}, more}:
      (Inr{Inr{(u, (a, (b, due(g, q, s, e, w, o, l, r, ks, bs, cs, u, n, hw, d))))}}, takers(k, 1n+m, g, q, s, e, w, o, l, r, ks, bs, cs, xs, ts, n, hw, more))

def min.left(a: Nat, b: Nat) -> Gc.Le(Nat.min(a, b), a):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+a 1n+b:
      min.left(a, b)

def min.low(+w: Nat, +w0: Nat, +hw: Gc.Le(w, 64n)) -> Gc.Le(Nat.min(w, w0), 64n):
  K.le.trans(Nat.min(w, w0), w, 64n, min.left(w, w0), hw)

def deal(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Q.Host, +w0: Nat, +ts: List<&2, S.Task>, +ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: Ended(l, r, N.Prog.two(g), bs, cs), +hw: Gc.Le(w, 64n), h: N.Deal.now(N.Turn{g, q, s, Me.Bit(Q.Bank(r)), e, w}, o, w0, ts, ks, bs)) -> N.Deal.now(N.Turn{g, q, s, Me.Bit(Q.Bank(r)), e, w}, o, w0, ts, ks, cs):
  match h:
    case Tuple{+xs, Tuple{a, Tuple{+b, c}}}:
      (xs, (shows(xs, l, r, N.Prog.two(g), bs, cs, e, n, (%Equal.sym(Nat, List.length(&2, U32, xs), Nat.min(w, w0), b) : Gc.Le(_, 64n); min.low(w, w0, hw)), a), (b, takers(Nat.sub(w, o), o, g, q, s, e, w, o, l, r, ks, bs, cs, xs, ts, n, hw, c))))

# The words of a lane
# -------------------

def Tasks() -> Data:
  List<&2, S.Task>

def echo(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Q.Host, +b: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +notes: List<&2, Gc.Spot>, +ts: Tasks(), +said: Nats(), +n: Ended(l, r, N.Prog.two(g), bs, cs), +hw: Gc.Le(w, 64n), +ho: Gc.Le(1n+l, o), +m: Q.Sim(b, r, N.Prog.two(g), v, u),
  h: N.Echo.now(N.Turn{g, q, s, Me.Bit(Q.Bank(r)), e, w}, o, N.Prog.two(g), v, bs, notes, ts, said)) -> N.Echo.now(N.Turn{g, q, s, Me.Bit(Q.Bank(r)), e, w}, o, N.Prog.two(g), u, cs, notes, ts, said):
  match h:
    case Inl{a}:
      Inl{Q.link(b, r, N.Prog.two(g), v, u, 104n, 0, m, {==}, {==}, a)}
    case Inr{Tuple{+id, Tuple{+i, Tuple{+x, Tuple{a1, Tuple{a2, Tuple{Tuple{a3, b3}, Tuple{a4, Tuple{a5, Inl{Tuple{a6, Inl{a7}}}}}}}}}}}}:
      Inr{(id, (i, (x, (Q.link(b, r, N.Prog.two(g), v, u, 104n, U32.add(S.Bytes(id), U32.shln(i, 2n)), m, {==}, {==}, a1), (Q.link(b, r, N.Prog.two(g), v, u, 105n, x, m, {==}, {==}, a2), ((a3, L.note(bs, cs, id, U32.sub(5, i), x, memory(l, r, N.Prog.two(g), bs, cs, n), b3)), (a4, (a5, Inl{(a6, Inl{a7})}))))))))}
    case Inr{Tuple{+id, Tuple{+i, Tuple{+x, Tuple{a1, Tuple{a2, Tuple{Tuple{a3, b3}, Tuple{a4, Tuple{a5, Inl{Tuple{a6, Inr{a7}}}}}}}}}}}}:
      Inr{(id, (i, (x, (Q.link(b, r, N.Prog.two(g), v, u, 104n, U32.add(S.Bytes(id), U32.shln(i, 2n)), m, {==}, {==}, a1), (Q.link(b, r, N.Prog.two(g), v, u, 105n, x, m, {==}, {==}, a2), ((a3, L.note(bs, cs, id, U32.sub(5, i), x, memory(l, r, N.Prog.two(g), bs, cs, n), b3)), (a4, (a5, Inl{(a6, Inr{taken(g, q, s, e, w, o, l, r, bs, cs, id, n, hw, ho, a7)})}))))))))}
    case Inr{Tuple{+id, Tuple{+i, Tuple{+x, Tuple{a1, Tuple{a2, Tuple{Tuple{a3, b3}, Tuple{a4, Tuple{a5, Inr{a6}}}}}}}}}}:
      Inr{(id, (i, (x, (Q.link(b, r, N.Prog.two(g), v, u, 104n, U32.add(S.Bytes(id), U32.shln(i, 2n)), m, {==}, {==}, a1), (Q.link(b, r, N.Prog.two(g), v, u, 105n, x, m, {==}, {==}, a2), ((a3, L.note(bs, cs, id, U32.sub(5, i), x, memory(l, r, N.Prog.two(g), bs, cs, n), b3)), (a4, (a5, Inr{a6}))))))))}

# the two words of the entry k
def entry.first(+b: Bool, +r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +k: Nat, +x: U32, +m: Q.Sim(b, r, two, v, u), +hk: Gc.Le(1n+k, 8n), h: S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(k))), x)) -> S.Link.is(u, two, Gr.U(Nat.add(64n, Nat.double(k))), x):
  L.entry(b, r, two, v, u, Nat.double(k), x, m, L.entry.first(Nat.double(k), L.half.fit(k, hk)), h)

def entry.second(+b: Bool, +r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +k: Nat, +x: U32, +m: Q.Sim(b, r, two, v, u), +hk: Gc.Le(1n+k, 8n), h: S.Link.is(v, two, Gr.U(Nat.add(65n, Nat.double(k))), x)) -> S.Link.is(u, two, Gr.U(Nat.add(65n, Nat.double(k))), x):
  L.entry(b, r, two, v, u, 1n+Nat.double(k), x, m, L.entry.second(Nat.double(k), L.half.fit(k, hk)), h)

def noted.one(+i: Nat, +b: Bool, +r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +notes: List<&2, Gc.Spot>, +m: Q.Sim(b, r, two, v, u), +hi: Gc.Le(1n+i, 8n), h: Gc.Alt(S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(i))), 0), Gc.Alt(S.Link.is(v, two, Gr.U(Nat.add(65n, Nat.double(i))), 3), Hp.Ex(Nat, id => Gc.And(S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(i))), S.Bytes(id)), Gc.Spots.has(notes, id, S.Record.words())))))) ->
  Gc.Alt(S.Link.is(u, two, Gr.U(Nat.add(64n, Nat.double(i))), 0), Gc.Alt(S.Link.is(u, two, Gr.U(Nat.add(65n, Nat.double(i))), 3), Hp.Ex(Nat, id => Gc.And(S.Link.is(u, two, Gr.U(Nat.add(64n, Nat.double(i))), S.Bytes(id)), Gc.Spots.has(notes, id, S.Record.words()))))):
  match h:
    case Inl{a}:
      Inl{entry.first(b, r, two, v, u, i, 0, m, hi, a)}
    case Inr{Inl{a}}:
      Inr{Inl{entry.second(b, r, two, v, u, i, 3, m, hi, a)}}
    case Inr{Inr{Tuple{+id, Tuple{a, c}}}}:
      Inr{Inr{(id, (entry.first(b, r, two, v, u, i, S.Bytes(id), m, hi, a), c))}}

def flag(+bs: Mm.Buffers, +cs: Mm.Buffers, +id: Nat, +i: U32, +e: L.Memory.same(bs, cs), h: N.Flag.right(bs, id, i)) -> N.Flag.right(cs, id, i):
  match h:
    case Inl{a}:
      Inl{L.note(bs, cs, id, i, 0, e, a)}
    case Inr{a}:
      Inr{L.note(bs, cs, id, i, 1, e, a)}

def noted(k: Nat, +i: Nat, +b: Bool, +r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +notes: List<&2, Gc.Spot>, +m: Q.Sim(b, r, two, v, u), +hk: Gc.Le(Nat.add(k, i), 8n), h: N.Entries.noted(k, i, v, two, notes)) -> N.Entries.noted(k, i, u, two, notes):
  match k hk h:
    case 0n _ _:
      Unit{}
    case 1n++p +hk Tuple{a, more}:
      +hi = {K.le.trans(1n+i, 1n+Nat.add(p, i), 8n, K.le.right(p, i), hk) : Gc.Le(1n+i, 8n)}
      (noted.one(i, b, r, two, v, u, notes, m, hi, a), noted(p, 1n+i, b, r, two, v, u, notes, m, (%Equal.sym(Nat, Nat.add(p, 1n+i), 1n+Nat.add(p, i), K.add.succ(p, i)) : Gc.Le(_, 8n); hk), more))

def free(+b: Bool, +r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +notes: List<&2, Gc.Spot>, +owns: Nats(), +wants: Nats(), +said: Nats(), +e: L.Memory.same(bs, cs), +m: Q.Sim(b, r, two, v, u), h: N.Lane.free(two, v, bs, notes, owns, wants, said)) -> N.Lane.free(two, u, cs, notes, owns, wants, said):
  match h:
    case Inl{Tuple{a, Tuple{c, d}}}:
      Inl{(Q.link(b, r, two, v, u, 17n, 0, m, {==}, {==}, a), (Q.link(b, r, two, v, u, 44n, 0, m, {==}, {==}, c), Q.link(b, r, two, v, u, 45n, 0, m, {==}, {==}, d)))}
    case Inr{Tuple{a, Tuple{+no, Tuple{+id, Tuple{+k, Tuple{+a1, Tuple{a2, Tuple{a3, Tuple{a4, Tuple{a5, Tuple{a6, Tuple{Tuple{a7, a8}, Tuple{c1, Tuple{Tuple{c2, c3}, Tuple{Tuple{c4, c5}, c6}}}}}}}}}}}}}}}:
      Inr{(Q.link(b, r, two, v, u, 17n, 4, m, {==}, {==}, a), (none(b, r, two, v, u, m, no), (id, (k, (a1, (Q.link(b, r, two, v, u, 20n, Gr.U(1n+k), m, {==}, {==}, a2), (entry.first(b, r, two, v, u, k, S.Bytes(id), m, a1, a3), (a4, (a5, (a6,
        ((L.note(bs, cs, id, 2, 0, e, a7), L.note(bs, cs, id, 3, 0, e, a8)), (c1, ((flag(bs, cs, id, 6, e, c2), flag(bs, cs, id, 7, e, c3)), ((Q.link(b, r, two, v, u, 44n, Gr.U(1n+k), m, {==}, {==}, c4), entry.second(b, r, two, v, u, k, 5, m, a1, c5)),
          noted(1n+k, 0n, b, r, two, v, u, notes, m, (%Equal.sym(Nat, Nat.add(k, 0n), k, K.add.zero(k)) : Gc.Le(1n+_, 8n); a1), c6)))))))))))))))}

def piece(+g: N.Prog, +e: U32, +i: Nat, ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +r: Q.Host, +v: Mm.Buffers, +u: Mm.Buffers, +p: U32, +k: U32, +c: U32, +busy: Bool, +m: Q.Sim(b, r, N.Prog.two(g), v, u), h: N.Piece.now(g, e, i, ks, bs, v, p, k, c, busy)) -> N.Piece.now(g, e, i, ks, cs, u, p, k, c, busy):
  match ks h:
    case S.Cells{+s1, +s2, +s3, +s4} Inl{Tuple{Tuple{a, l}, Tuple{+x, Tuple{a1, Tuple{a2, Tuple{Tuple{a4, o4}, Inl{a3}}}}}}}:
      Inl{((Q.link(b, r, N.Prog.two(g), v, u, 86n, U32.inc(e), m, {==}, {==}, a), l), (x, (a1, (a2, ((Q.control(b, r, N.Prog.two(g), v, u, 42n, S.Bytes(N.Space.old(x)), m, {==}, {==}, a4), o4), Inl{a3})))))}
    case S.Cells{+s1, +s2, +s3, +s4} Inl{Tuple{Tuple{a, l}, Tuple{+x, Tuple{a1, Tuple{a2, Tuple{Tuple{a4, o4}, Inr{a3}}}}}}}:
      Inl{((Q.link(b, r, N.Prog.two(g), v, u, 86n, U32.inc(e), m, {==}, {==}, a), l), (x, (a1, (a2, ((Q.control(b, r, N.Prog.two(g), v, u, 42n, S.Bytes(N.Space.old(x)), m, {==}, {==}, a4), o4), Inr{T.rests(N.Prog.nums(g), S.Cells{s1, s2, s3, s4}, b, r, N.Prog.two(g), v, u, x, m, a3)})))))}
    case S.Cells{_, _, _, _} Inr{Tuple{a, a1}}:
      Inr{(L.made(b, r, N.Prog.two(g), v, u, e, m, a), a1)}

def has.free(+b: Bool, +r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +notes: List<&2, Gc.Spot>, +owns: Nats(), +wants: Nats(), +said: Nats(), -X: Data, +e: L.Memory.same(bs, cs), +m: Q.Sim(b, r, two, v, u), h: Gc.Alt(X, N.Lane.free(two, v, bs, notes, owns, wants, said))) -> Gc.Alt(X, N.Lane.free(two, u, cs, notes, owns, wants, said)):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{a}:
      Inr{free(b, r, two, v, u, bs, cs, notes, owns, wants, said, e, m, a)}

def full(+b: Bool, +r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +m: Q.Sim(b, r, two, v, u), h: N.Full.right(two, v)) -> N.Full.right(two, u):
  match h:
    case Inl{a}:
      Inl{Q.link(b, r, two, v, u, 87n, 0, m, {==}, {==}, a)}
    case Inr{a}:
      Inr{Q.link(b, r, two, v, u, 87n, 1, m, {==}, {==}, a)}

def has(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Q.Host, +b: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +ts: Tasks(), +said: Nats(), +ks: S.Cells, +p: U32, +k: U32, +c: U32, +i: Nat, +n: Ended(l, r, N.Prog.two(g), bs, cs), +hw: Gc.Le(w, 64n), +ho: Gc.Le(1n+l, o), +m: Q.Sim(b, r, N.Prog.two(g), v, u),
  h: N.Lane.has(N.Turn{g, q, s, Me.Bit(Q.Bank(r)), e, w}, g, e, o, ts, said, ks, bs, v, p, k, c, i)) -> N.Lane.has(N.Turn{g, q, s, Me.Bit(Q.Bank(r)), e, w}, g, e, o, ts, said, ks, cs, u, p, k, c, i):
  match h:
    case (a0, (a1, (a2, a3))):
      (full(b, r, N.Prog.two(g), v, u, m, a0), (echo(g, q, s, e, w, o, l, r, b, v, u, bs, cs, N.Cells.notes(ks), ts, said, n, hw, ho, m, a1), (has.free(b, r, N.Prog.two(g), v, u, bs, cs, N.Cells.notes(ks), S.Tasks.owns(ts), S.Tasks.wants(ts), said, S.Yes(S.Nats.has(S.Tasks.lanes(ts), 1n+i)), memory(l, r, N.Prog.two(g), bs, cs, n), m, a2),
        piece(g, e, i, ks, bs, cs, b, r, v, u, p, k, c, S.Nats.has(S.Tasks.lanes(ts), 1n+i), m, a3))))

# the status of a lane that is not the first one stays 0
def right(+v: Mm.Buffers, +u: Mm.Buffers, m: S.Words.both(5n, u, 0, 0n, v, 0, 0n), h: N.Status.right(v)) -> N.Status.right(u):
  match m:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{x, _}}}}}:
      Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 0), Me.Read(v, 0, 0), Some{0}, x, h)

# whether the lane knows the epoch
def Knows(+t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ts: Tasks(), +said: Nats(), +ks: S.Cells, +bs: Mm.Buffers, +v: Mm.Buffers, +p: U32, +k: U32, +c: U32, +i: Nat) -> Data:
  Gc.Alt(Gc.And(Hp.Ex(U32, x => Gc.And(S.Link.is(v, N.Prog.two(g), G.At.epoch(), x), S.Yes(U32.is_lt(x, e)))), Gc.And(N.Made.before(v, N.Prog.two(g), e), N.Piece.free(i, ks, p, k, c))), Gc.And(S.Link.is(v, N.Prog.two(g), G.At.epoch(), e), N.Lane.has(t, g, e, o, ts, said, ks, bs, v, p, k, c, i)))

def knows(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Q.Host, +b: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +ts: Tasks(), +said: Nats(), +ks: S.Cells, +p: U32, +k: U32, +c: U32, +i: Nat, +n: Ended(l, r, N.Prog.two(g), bs, cs), +hw: Gc.Le(w, 64n), +ho: Gc.Le(1n+l, o), +m: Q.Sim(b, r, N.Prog.two(g), v, u),
  h: Knows(N.Turn{g, q, s, Me.Bit(Q.Bank(r)), e, w}, g, e, o, ts, said, ks, bs, v, p, k, c, i)) -> Knows(N.Turn{g, q, s, Me.Bit(Q.Bank(r)), e, w}, g, e, o, ts, said, ks, cs, u, p, k, c, i):
  match h:
    case Inl{Tuple{Tuple{+x, Tuple{a, a1}}, Tuple{a2, a3}}}:
      Inl{((x, (Q.link(b, r, N.Prog.two(g), v, u, 47n, x, m, {==}, {==}, a), a1)), (L.made(b, r, N.Prog.two(g), v, u, e, m, a2), a3))}
    case Inr{Tuple{a, a1}}:
      Inr{(Q.link(b, r, N.Prog.two(g), v, u, 47n, e, m, {==}, {==}, a), has(g, q, s, e, w, o, l, r, b, v, u, bs, cs, ts, said, ks, p, k, c, i, n, hw, ho, m, a1))}

def lane(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Q.Host, +v: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +ts: Tasks(), +said: Nats(), +ks: S.Cells, +p: U32, +k: U32, +c: U32, +i: Nat, +n: Ended(l, r, N.Prog.two(g), bs, cs), +hw: Gc.Le(w, 64n), +ho: Gc.Le(1n+l, o), +hi: {Nat.is_lt(1n+i, 64n) == True{} : Bool}, +vv: S.View.of(bs, 1n+i, N.Prog.two(g), v), +x: N.Status.right(v), +bk: Fc.Helper(N.Prog.nums(g), v),
  h: Knows(N.Turn{g, q, s, Me.Bit(Q.Bank(r)), e, w}, g, e, o, ts, said, ks, bs, v, p, k, c, i), z: Q.Seen(Nat.is_eq(1n+i, l), r, 1n+i, N.Prog.two(g), v, cs)) -> Hp.Ex(Mm.Buffers, u => Gc.And(Gc.And(S.View.of(cs, 1n+i, N.Prog.two(g), u), Gc.And(N.Status.right(u), Fc.Helper(N.Prog.nums(g), u))), Knows(N.Turn{g, q, s, Me.Bit(Q.Bank(r)), e, w}, g, e, o, ts, said, ks, cs, u, p, k, c, i))):
  match z:
    case (+u, (+vw, +m)):
      (u, ((vw, (right(v, u, Q.status(False{}, r, N.Prog.two(g), v, u, zero(1n+i, l, r, N.Prog.two(g), bs, cs, v, u, n, m)), x), helper(N.Prog.nums(g), Nat.is_eq(1n+i, l), r, N.Prog.two(g), v, u, m, zero(1n+i, l, r, N.Prog.two(g), bs, cs, v, u, n, m), bk))), knows(g, q, s, e, w, o, l, r, Nat.is_eq(1n+i, l), v, u, bs, cs, ts, said, ks, p, k, c, i, n, hw, ho, m, h)))

def lanes(j: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Q.Host, +bs: Mm.Buffers, +cs: Mm.Buffers, +ts: Tasks(), +said: Nats(), +ks: S.Cells, +p: U32, +k: U32, +c: U32, +n: Ended(l, r, N.Prog.two(g), bs, cs), +hw: Gc.Le(w, 64n), +ho: Gc.Le(1n+l, o), +hj: Gc.Le(1n+j, 64n), h: N.Lanes.now(j, N.Turn{g, q, s, Me.Bit(Q.Bank(r)), e, w}, g, e, o, ts, said, ks, bs, p, k, c)) ->
  N.Lanes.now(j, N.Turn{g, q, s, Me.Bit(Q.Bank(r)), e, w}, g, e, o, ts, said, ks, cs, p, k, c):
  match j hj h:
    case 0n _ _:
      Unit{}
    case 1n++i +hj Tuple{Tuple{+v, Tuple{Tuple{+vw, Tuple{+x, +bk}}, a}}, more}:
      +hi = {K.le.trans(1n+i, 2n+i, 64n, K.le.succ(1n+i, 1n+i, K.le.refl(1n+i)), hj) : Gc.Le(1n+i, 64n)}
      (lane(g, q, s, e, w, o, l, r, v, bs, cs, ts, said, ks, p, k, c, i, n, hw, ho, K.le.lt(1n+i, 64n, hj), vw, x, bk, a, seen(l, r, N.Prog.two(g), bs, cs, n, 1n+i, v, K.le.lt(1n+i, 64n, hj), vw)), lanes(i, g, q, s, e, w, o, l, r, bs, cs, ts, said, ks, p, k, c, n, hw, ho, hi, more))

# The records
# -----------

def linked(+b: Bool, +r: Q.Host, +two: Nat, +i: Nat, +v: Mm.Buffers, +cs: Mm.Buffers, +q: Nat, +x: U32, +hq: Gc.Le(1n+q, 128n), +nl: {b && Q.Is.link(q) == False{} : Bool}, h: S.Link.is(v, two, Gr.U(q), x), z: Q.Seen(b, r, i, two, v, cs)) -> N.Lane.link(cs, two, i, Gr.U(q), x):
  match z:
    case (+u, (vw, +m)):
      (u, (vw, Q.link.at(b, r, two, v, u, q, x, m, hq, nl, h)))

def lane.link(+l: Nat, +r: Q.Host, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +i: Nat, +q: Nat, +x: U32, +n: Ended(l, r, two, bs, cs), +hi: {Nat.is_lt(i, 64n) == True{} : Bool}, +hq: Gc.Le(1n+q, 128n), +nl: {Nat.is_eq(i, l) && Q.Is.link(q) == False{} : Bool}, h: N.Lane.link(bs, two, i, Gr.U(q), x)) -> N.Lane.link(cs, two, i, Gr.U(q), x):
  match h:
    case (+v, (+vw, a)):
      linked(Nat.is_eq(i, l), r, two, i, v, cs, q, x, hq, nl, a, seen(l, r, two, bs, cs, n, i, v, hi, vw))

def echo.waits(+l: Nat, +r: Q.Host, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: U32, +o: Nat, +id: Nat, +i: U32, +x: U32, +n: Ended(l, r, two, bs, cs), h: N.Echo.waits(bs, two, e, o, id, i, x)) -> N.Echo.waits(cs, two, e, o, id, i, x):
  match h:
    case Tuple{+m, Tuple{a1, Tuple{+a2, Tuple{a3, Tuple{a4, a5}}}}}:
      +hm = {K.le.lt(m, 64n, a2) : {Nat.is_lt(m, 64n) == True{} : Bool}}
      (m, (a1, (a2, (lane.link(l, r, two, bs, cs, m, 47n, e, n, hm, {==}, Q.loose.no(Nat.is_eq(m, l), Q.Is.link(47n), {==}), a3), (lane.link(l, r, two, bs, cs, m, 104n, U32.add(S.Bytes(id), U32.shln(i, 2n)), n, hm, {==}, Q.loose.no(Nat.is_eq(m, l), Q.Is.link(104n), {==}), a4),
        lane.link(l, r, two, bs, cs, m, 105n, x, n, hm, {==}, Q.loose.no(Nat.is_eq(m, l), Q.Is.link(105n), {==}), a5))))))

def word(+l: Nat, +r: Q.Host, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: U32, +o: Nat, +id: Nat, +i: U32, +x: U32, +n: Ended(l, r, two, bs, cs), h: N.Word.comes(bs, two, e, o, id, i, x)) -> N.Word.comes(cs, two, e, o, id, i, x):
  match h:
    case Inl{a}:
      Inl{L.note(bs, cs, id, i, x, memory(l, r, two, bs, cs, n), a)}
    case Inr{Tuple{Tuple{+y, Tuple{b1, b2}}, a}}:
      Inr{((y, (L.note(bs, cs, id, i, y, memory(l, r, two, bs, cs, n), b1), b2)), echo.waits(l, r, two, bs, cs, e, o, id, i, x, n, a))}

# the words 2 and 3 of the offers
def fresh.one(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Q.Host, +owns: Nats(), +bs: Mm.Buffers, +cs: Mm.Buffers, +id: Nat, +n: Ended(l, r, N.Prog.two(g), bs, cs), +hw: Gc.Le(w, 64n), +ho: Gc.Le(1n+l, o), h: N.Fresh.one(N.Turn{g, q, s, Me.Bit(Q.Bank(r)), e, w}, o, owns, bs, id)) -> N.Fresh.one(N.Turn{g, q, s, Me.Bit(Q.Bank(r)), e, w}, o, owns, cs, id):
  match h:
    case Inl{Tuple{a, b}}:
      Inl{(L.note(bs, cs, id, 2, 0, memory(l, r, N.Prog.two(g), bs, cs, n), a), L.note(bs, cs, id, 3, 0, memory(l, r, N.Prog.two(g), bs, cs, n), b))}
    case Inr{Inl{Tuple{a, b}}}:
      Inr{Inl{(a, taken(g, q, s, e, w, o, l, r, bs, cs, id, n, hw, ho, b))}}
    case Inr{Inr{Tuple{+i, Tuple{+y, Tuple{a, b}}}}}:
      Inr{Inr{(i, (y, (a, echo.waits(l, r, N.Prog.two(g), bs, cs, e, 0n, id, i, y, n, b))))}}

def fresh(ids: Nats(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Q.Host, +owns: Nats(), +bs: Mm.Buffers, +cs: Mm.Buffers, +n: Ended(l, r, N.Prog.two(g), bs, cs), +hw: Gc.Le(w, 64n), +ho: Gc.Le(1n+l, o), h: N.Fresh.now(ids, N.Turn{g, q, s, Me.Bit(Q.Bank(r)), e, w}, o, owns, bs)) -> N.Fresh.now(ids, N.Turn{g, q, s, Me.Bit(Q.Bank(r)), e, w}, o, owns, cs):
  match ids h:
    case Nil{} _:
      Unit{}
    case Con{+id, +rest} Tuple{a, more}:
      (fresh.one(g, q, s, e, w, o, l, r, owns, bs, cs, id, n, hw, ho, a), fresh(rest, g, q, s, e, w, o, l, r, owns, bs, cs, n, hw, ho, more))

def said(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Q.Host, ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, x: S.Said, +n: Ended(l, r, N.Prog.two(g), bs, cs), h: N.Said.now(N.Turn{g, q, s, Me.Bit(Q.Bank(r)), e, w}, o, ks, bs, x)) -> N.Said.now(N.Turn{g, q, s, Me.Bit(Q.Bank(r)), e, w}, o, ks, cs, x):
  match ks x h:
    case S.Cells{_, _, _, _} S.Said{+id, _, _} Tuple{a1, Tuple{a2, a3}}:
      (word(l, r, N.Prog.two(g), bs, cs, e, o, id, U32.add(2, Me.Bit(Q.Bank(r))), 2, n, a1), (word(l, r, N.Prog.two(g), bs, cs, e, 0n, id, U32.add(2, N.Other(Me.Bit(Q.Bank(r)))), 2, n, a2), a3))

def saids(ss: List<&2, S.Said>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Q.Host, +ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: Ended(l, r, N.Prog.two(g), bs, cs), h: N.Saids.now(ss, N.Turn{g, q, s, Me.Bit(Q.Bank(r)), e, w}, o, ks, bs)) -> N.Saids.now(ss, N.Turn{g, q, s, Me.Bit(Q.Bank(r)), e, w}, o, ks, cs):
  match ss h:
    case Nil{} _:
      Unit{}
    case Con{x, rest} Tuple{a, more}:
      (said(g, q, s, e, w, o, l, r, ks, bs, cs, x, n, a), saids(rest, g, q, s, e, w, o, l, r, ks, bs, cs, n, more))

# The tasks
# ---------

# each lane that has a place is one of the 64
def low.if(b: Bool, +k: Nat, +l: Nat, +p: S.Space, +z: S.Space, +rest: List<&2, S.Lane>, +e: {Nat.is_eq(k, l) == b : Bool}, +a: Gc.Le(1n+k, 64n), h: {Bool.pick(Maybe<&2, S.Space>, b, Some{z}, S.Spaces.of(rest, l)) == Some{p} : Maybe<&2, S.Space>}, next: {S.Spaces.of(rest, l) == Some{p} : Maybe<&2, S.Space>} -> {Nat.is_lt(l, 64n) == True{} : Bool}) -> {Nat.is_lt(l, 64n) == True{} : Bool}:
  match b:
    case True{}:
      %K.eq.nat(k, l, e) : {Nat.is_lt(_, 64n) == True{} : Bool}
      K.le.lt(k, 64n, a)
    case False{}:
      next(h)

def low(ss: List<&2, S.Lane>, +l: Nat, +p: S.Space, h: N.Spaces.few(ss), e: {S.Spaces.of(ss, l) == Some{p} : Maybe<&2, S.Space>}) -> {Nat.is_lt(l, 64n) == True{} : Bool}:
  match ss h:
    case Nil{} _:
      K.none.some(S.Space, ({Nat.is_lt(l, 64n) == True{} : Bool}), p, e)
    case Con{S.Lane{+k, +z}, +rest} Tuple{+a, +more}:
      low.if(Nat.is_eq(k, l), k, l, p, z, rest, {==}, a, e, f => low(rest, l, p, more, f))

# what the lane has that goes on with the call c
def At.goes(+ix: Maybe<&2, N.Far>, +g: N.Prog, +e: U32, +said: Nats(), +ks: S.Cells, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +v: Mm.Buffers) -> Data:
  Gc.And(S.Link.is(v, N.Prog.two(g), G.At.epoch(), e), Gc.And(Gc.And(S.Link.is(v, N.Prog.two(g), 17, S.Doing(l, own)), Gc.And(N.Own.place(own, v, N.Prog.two(g)), N.Ready.of(v, N.Prog.two(g), own, es, said))),
    Hp.Ex(S.Space, s => Gc.And({S.Spaces.of(N.Cells.lanes(ks), l) == Some{s} : Maybe<&2, S.Space>}, Gc.Alt(N.Lane.goes.far(ix, g, l, own, c, es, ks, s, v), Gc.Alt(N.Lane.comes.far(ix, g, l, own, c, es, ks, s, v), N.Lane.gathers.far(ix, g, l, own, c, es, ks, s, v)))))))

def goes.lane(+ix: Maybe<&2, N.Far>, +g: N.Prog, +e: U32, +said: Nats(), +ks: S.Cells, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +v: Mm.Buffers, +ord: N.Spaces.few(N.Cells.lanes(ks)), h: At.goes(ix, g, e, said, ks, l, own, c, es, v)) -> {Nat.is_lt(l, 64n) == True{} : Bool}:
  match h:
    case (_, (_, (+p, (+a, _)))):
      low(N.Cells.lanes(ks), l, p, ord, a)

def goes.view(+ix: Maybe<&2, N.Far>, +g: N.Prog, +e: U32, +said: Nats(), +ks: S.Cells, +i: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +r: Q.Host, +bs: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +vw: S.View.of(bs, i, N.Prog.two(g), v), +rw: RealAt(g, ks, bs), +fs: Fit(g), +m: Q.Sim(Nat.is_eq(i, 0n), r, N.Prog.two(g), v, u), h: At.goes(ix, g, e, said, ks, i, own, c, es, v)) -> At.goes(Q.Ix(r, ix), g, e, said, ks, i, own, c, es, u):
  match h:
    case Tuple{a1, Tuple{Tuple{a2, Tuple{a3, a4}}, Tuple{+p, Tuple{+a5, Inl{a6}}}}}:
      (Q.link(Nat.is_eq(i, 0n), r, N.Prog.two(g), v, u, 47n, e, m, {==}, {==}, a1), ((Q.link(Nat.is_eq(i, 0n), r, N.Prog.two(g), v, u, 17n, S.Doing(i, own), m, {==}, {==}, a2), (L.place(own, Nat.is_eq(i, 0n), r, N.Prog.two(g), v, u, m, a3), L.ready(Nat.is_eq(i, 0n), r, N.Prog.two(g), v, u, own, es, said, m, a4))), (p, (a5, Inl{T.goes(g, ix, i, own, c, es, ks, p, r, v, u, fs, m, real.view(g, ks, i, p, bs, v, vw, rw, a5), a6)}))))
    case Tuple{a1, Tuple{Tuple{a2, Tuple{a3, a4}}, Tuple{+p, Tuple{a5, Inr{Inl{a6}}}}}}:
      (Q.link(Nat.is_eq(i, 0n), r, N.Prog.two(g), v, u, 47n, e, m, {==}, {==}, a1), ((Q.link(Nat.is_eq(i, 0n), r, N.Prog.two(g), v, u, 17n, S.Doing(i, own), m, {==}, {==}, a2), (L.place(own, Nat.is_eq(i, 0n), r, N.Prog.two(g), v, u, m, a3), L.ready(Nat.is_eq(i, 0n), r, N.Prog.two(g), v, u, own, es, said, m, a4))), (p, (a5, Inr{Inl{T.comes(g, ix, i, own, c, es, ks, p, r, v, u, fs, m, a6)}}))))
    case Tuple{a1, Tuple{Tuple{a2, Tuple{a3, a4}}, Tuple{+p, Tuple{a5, Inr{Inr{a6}}}}}}:
      (Q.link(Nat.is_eq(i, 0n), r, N.Prog.two(g), v, u, 47n, e, m, {==}, {==}, a1), ((Q.link(Nat.is_eq(i, 0n), r, N.Prog.two(g), v, u, 17n, S.Doing(i, own), m, {==}, {==}, a2), (L.place(own, Nat.is_eq(i, 0n), r, N.Prog.two(g), v, u, m, a3), L.ready(Nat.is_eq(i, 0n), r, N.Prog.two(g), v, u, own, es, said, m, a4))), (p, (a5, Inr{Inr{T.gathers(g, ix, i, own, c, es, ks, p, r, v, u, fs, m, a6)}}))))

def goes.seen(+ix: Maybe<&2, N.Far>, +g: N.Prog, +e: U32, +said: Nats(), +ks: S.Cells, +i: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +l: Nat, +r: Q.Host, +bs: Mm.Buffers, +v: Mm.Buffers, +cs: Mm.Buffers, +vw: S.View.of(bs, i, N.Prog.two(g), v), +n: Ended(l, r, N.Prog.two(g), bs, cs), +rw: RealAt(g, ks, bs), h: At.goes(ix, g, e, said, ks, i, own, c, es, v), z: Q.Seen(Nat.is_eq(i, l), r, i, N.Prog.two(g), v, cs)) -> Hp.Ex(Mm.Buffers, u => Gc.And(S.View.of(cs, i, N.Prog.two(g), u), At.goes(Q.Ix(r, ix), g, e, said, ks, i, own, c, es, u))):
  match z:
    case (+u, (+uw, +m)):
      (u, (uw, goes.view(ix, g, e, said, ks, i, own, c, es, r, bs, v, u, vw, rw, fit(g, l, r, bs, cs, n), zero(i, l, r, N.Prog.two(g), bs, cs, v, u, n, m), h)))

def goes(+ix: Maybe<&2, N.Far>, +g: N.Prog, +e: U32, +said: Nats(), +ks: S.Cells, +l: Nat, +r: Q.Host, +bs: Mm.Buffers, +cs: Mm.Buffers, u: S.Task, +n: Ended(l, r, N.Prog.two(g), bs, cs), +rw: RealAt(g, ks, bs), +ord: N.Spaces.few(N.Cells.lanes(ks)), h: N.Task.goes.far(ix, g, e, said, ks, bs, u)) -> N.Task.goes.far(Q.Ix(r, ix), g, e, said, ks, cs, u):
  match u h:
    case S.Task{+own, S.Hand.runs{+i}, S.Point.call{+c}, +es} Tuple{a, Tuple{+v, Tuple{+vw, +x}}}:
      (a, goes.seen(ix, g, e, said, ks, i, own, c, es, l, r, bs, v, cs, vw, n, rw, x, seen(l, r, N.Prog.two(g), bs, cs, n, i, v, goes.lane(ix, g, e, said, ks, i, own, c, es, v, ord, x), vw)))
    case S.Task{_, S.Hand.runs{_}, S.Point.waits{_, _, _, _}, _} h:
      h
    case S.Task{_, S.Hand.leaves{_}, _, _} h:
      h
    case S.Task{_, S.Hand.left{}, _, _} h:
      h
    case S.Task{_, S.Hand.parks{}, _, _} h:
      h

def At.leaves(+g: N.Prog, +c: U32, +e: U32, +said: Nats(), +ks: S.Cells, +l: Nat, +own: Maybe<&2, S.Own>, +id: Nat, +o: S.Offer, +q: Nc.Beside, +fs: S.Frames(), +es: L.Entries(), +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(S.Link.is(v, N.Prog.two(g), G.At.epoch(), e), N.Ready.of(v, N.Prog.two(g), own, es, said)), Gc.And(Gc.And(N.Left.at(ks, v, c, S.Task{own, S.Hand.leaves{l}, S.Point.waits{id, o, q, fs}, es}), S.Note.is(v, id, U32.add(6, N.Other(c)), 0)),
    Hp.Ex(S.Space, s => Gc.And({S.Spaces.of(N.Cells.lanes(ks), l) == Some{s} : Maybe<&2, S.Space>}, N.Lane.leaves(g, l, own, es, q, fs, id, ks, s, v)))))

def leaves.lane(+g: N.Prog, +c: U32, +e: U32, +said: Nats(), +ks: S.Cells, +l: Nat, +own: Maybe<&2, S.Own>, +id: Nat, +o: S.Offer, +q: Nc.Beside, +fs: S.Frames(), +es: L.Entries(), +v: Mm.Buffers, +ord: N.Spaces.few(N.Cells.lanes(ks)), h: At.leaves(g, c, e, said, ks, l, own, id, o, q, fs, es, v)) -> {Nat.is_lt(l, 64n) == True{} : Bool}:
  match h:
    case (_, (_, (+p, (+a, _)))):
      low(N.Cells.lanes(ks), l, p, ord, a)

def leaves.seen(+g: N.Prog, +c: U32, +e: U32, +said: Nats(), +ks: S.Cells, +i: Nat, +own: Maybe<&2, S.Own>, +id: Nat, +o: S.Offer, +q: Nc.Beside, +fs: S.Frames(), +es: L.Entries(), +l: Nat, +r: Q.Host, +bs: Mm.Buffers, +v: Mm.Buffers, +cs: Mm.Buffers, +x0: S.View.of(bs, i, N.Prog.two(g), v), +n: Ended(l, r, N.Prog.two(g), bs, cs), +rw: RealAt(g, ks, bs), h: At.leaves(g, c, e, said, ks, i, own, id, o, q, fs, es, v), z: Q.Seen(Nat.is_eq(i, l), r, i, N.Prog.two(g), v, cs)) ->
  Hp.Ex(Mm.Buffers, u => Gc.And(S.View.of(cs, i, N.Prog.two(g), u), At.leaves(g, c, e, said, ks, i, own, id, o, q, fs, es, u))):
  match h z:
    case Tuple{Tuple{a1, a2}, Tuple{Tuple{a3, a4}, Tuple{+p, Tuple{+a5, a6}}}} Tuple{+u, Tuple{+vw, +m}}:
      +two = {N.Prog.two(g) : Nat}
      +b = Nat.is_eq(i, l)
      +x = Q.memory(b, r, two, v, u, m)
      (u, (vw, ((Q.link(b, r, two, v, u, 47n, e, m, {==}, {==}, a1), L.ready(b, r, two, v, u, own, es, said, m, a2)), ((L.left.at(ks, v, u, c, S.Task{own, S.Hand.leaves{i}, S.Point.waits{id, o, q, fs}, es}, x, a3), L.note(v, u, id, U32.add(6, N.Other(c)), 0, x, a4)),
        (p, (a5, T.leaves(g, i, own, es, q, fs, id, ks, p, r, v, u, fit(g, l, r, bs, cs, n), zero(i, l, r, two, bs, cs, v, u, n, m), real.view(g, ks, i, p, bs, v, x0, rw, a5), a6)))))))

def leaves(+g: N.Prog, +c: U32, +e: U32, +said: Nats(), +ks: S.Cells, +l: Nat, +r: Q.Host, +bs: Mm.Buffers, +cs: Mm.Buffers, u: S.Task, +n: Ended(l, r, N.Prog.two(g), bs, cs), +rw: RealAt(g, ks, bs), +ord: N.Spaces.few(N.Cells.lanes(ks)), h: N.Task.leaves(g, c, e, said, ks, bs, u)) -> N.Task.leaves(g, c, e, said, ks, cs, u):
  match u h:
    case S.Task{+own, S.Hand.leaves{+i}, S.Point.waits{+id, +o, +q, +fs}, +es} Tuple{a, Tuple{a1, Tuple{+v, Tuple{+vw, +x}}}}:
      (a, (a1, leaves.seen(g, c, e, said, ks, i, own, id, o, q, fs, es, l, r, bs, v, cs, vw, n, rw, x, seen(l, r, N.Prog.two(g), bs, cs, n, i, v, leaves.lane(g, c, e, said, ks, i, own, id, o, q, fs, es, v, ord, x), vw))))
    case S.Task{_, S.Hand.leaves{_}, S.Point.call{_}, _} h:
      h
    case S.Task{_, S.Hand.runs{_}, _, _} h:
      h
    case S.Task{_, S.Hand.left{}, _, _} h:
      h
    case S.Task{_, S.Hand.parks{}, _, _} h:
      h

def left(+c: U32, +ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, u: S.Task, +e: L.Memory.same(bs, cs), h: N.Task.left(c, ks, bs, u)) -> N.Task.left(c, ks, cs, u):
  match u h:
    case S.Task{+own, S.Hand.left{}, S.Point.waits{+id, +o, +q, +fs}, +es} Tuple{a, Tuple{a1, a2}}:
      (a, (a1, L.left.at(ks, bs, cs, c, S.Task{own, S.Hand.left{}, S.Point.waits{id, o, q, fs}, es}, e, a2)))
    case S.Task{_, S.Hand.left{}, S.Point.call{_}, _} h:
      h
    case S.Task{_, S.Hand.runs{_}, _, _} h:
      h
    case S.Task{_, S.Hand.leaves{_}, _, _} h:
      h
    case S.Task{_, S.Hand.parks{}, _, _} h:
      h

def parks.seen(+g: N.Prog, +said: Nats(), +ks: S.Cells, +id: Nat, +q: Nc.Beside, +fs: S.Frames(), +es: L.Entries(), +r: Q.Host, +v: Mm.Buffers, +cs: Mm.Buffers, +rl: N.Cells.real(N.Prog.layout(g), v, ks), h: Hp.Ex(S.Space, s => Gc.And({S.Spaces.of(N.Cells.lanes(ks), 0n) == Some{s} : Maybe<&2, S.Space>}, N.Root.parks(g, es, q, fs, id, said, ks, s, v))), z: Q.Seen(True{}, r, 0n, N.Prog.two(g), v, cs)) ->
  Hp.Ex(Mm.Buffers, u => Gc.And(S.View.of(cs, 0n, N.Prog.two(g), u), Hp.Ex(S.Space, s => Gc.And({S.Spaces.of(N.Cells.lanes(ks), 0n) == Some{s} : Maybe<&2, S.Space>}, N.Root.parks(g, es, q, fs, id, said, ks, s, u))))):
  match h z:
    case Tuple{+p, Tuple{a, c}} Tuple{+u, Tuple{vw, +m}}:
      (u, (vw, (p, (a, T.parks(g, es, q, fs, id, said, ks, p, r, v, u, m, rl, c)))))

def parks(+g: N.Prog, +said: Nats(), +ks: S.Cells, +l: Nat, +r: Q.Host, +bs: Mm.Buffers, +cs: Mm.Buffers, u: S.Task, +n: Ended(l, r, N.Prog.two(g), bs, cs), +rw: RealAt(g, ks, bs), h: N.Task.parks(g, said, ks, bs, u)) -> N.Task.parks(g, said, ks, cs, u):
  match u h:
    case S.Task{None{}, S.Hand.parks{}, S.Point.waits{+id, _, +q, +fs}, +es} Tuple{a, Tuple{a1, Tuple{+v, Tuple{+vw, x}}}}:
      (a, (a1, parks.seen(g, said, ks, id, q, fs, es, r, v, cs, real.cells(g, ks, bs, v, vw, rw), x, seen.zero(l, r, N.Prog.two(g), v, bs, cs, n, seen(l, r, N.Prog.two(g), bs, cs, n, 0n, v, {==}, vw)))))
    case S.Task{None{}, S.Hand.parks{}, S.Point.call{_}, _} h:
      h
    case S.Task{None{}, S.Hand.runs{_}, _, _} h:
      h
    case S.Task{None{}, S.Hand.leaves{_}, _, _} h:
      h
    case S.Task{None{}, S.Hand.left{}, _, _} h:
      h
    case S.Task{Some{_}, _, _, _} h:
      h

def task(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Q.Host, +said: Nats(), +ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, +u: S.Task, +n: Ended(l, r, N.Prog.two(g), bs, cs), +rw: RealAt(g, ks, bs), +hw: Gc.Le(w, 64n), +ord: N.Spaces.few(N.Cells.lanes(ks)), h: N.Task.now.far(ix, N.Turn{g, q, s, Me.Bit(Q.Bank(r)), e, w}, o, said, ks, bs, u)) -> N.Task.now.far(Q.Ix(r, ix), N.Turn{g, q, s, Me.Bit(Q.Bank(r)), e, w}, o, said, ks, cs, u):
  match h:
    case Inl{a}:
      Inl{goes(ix, g, e, said, ks, l, r, bs, cs, u, n, rw, ord, a)}
    case Inr{Inl{a}}:
      Inr{Inl{due(g, q, s, e, w, o, l, r, ks, bs, cs, u, n, hw, a)}}
    case Inr{Inr{Inl{a}}}:
      Inr{Inr{Inl{leaves(g, Me.Bit(Q.Bank(r)), e, said, ks, l, r, bs, cs, u, n, rw, ord, a)}}}
    case Inr{Inr{Inr{Inl{a}}}}:
      Inr{Inr{Inr{Inl{leaves(g, N.Other(Me.Bit(Q.Bank(r))), e, said, ks, l, r, bs, cs, u, n, rw, ord, a)}}}}
    case Inr{Inr{Inr{Inr{Inl{Tuple{a, c}}}}}}:
      Inr{Inr{Inr{Inr{Inl{(left(Me.Bit(Q.Bank(r)), ks, bs, cs, u, memory(l, r, N.Prog.two(g), bs, cs, n), a), left(N.Other(Me.Bit(Q.Bank(r))), ks, bs, cs, u, memory(l, r, N.Prog.two(g), bs, cs, n), c))}}}}}
    case Inr{Inr{Inr{Inr{Inr{a}}}}}:
      Inr{Inr{Inr{Inr{Inr{parks(g, said, ks, l, r, bs, cs, u, n, rw, a)}}}}}

def tasks(ts: Tasks(), +ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Q.Host, +said: Nats(), +ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: Ended(l, r, N.Prog.two(g), bs, cs), +rw: RealAt(g, ks, bs), +hw: Gc.Le(w, 64n), +ord: N.Spaces.few(N.Cells.lanes(ks)), h: N.Tasks.now.far(ix, ts, N.Turn{g, q, s, Me.Bit(Q.Bank(r)), e, w}, o, said, ks, bs)) ->
  N.Tasks.now.far(Q.Ix(r, ix), ts, N.Turn{g, q, s, Me.Bit(Q.Bank(r)), e, w}, o, said, ks, cs):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{+u, rest} Tuple{a, more}:
      (task(ix, g, q, s, e, w, o, l, r, said, ks, bs, cs, u, n, rw, hw, ord, a), tasks(rest, ix, g, q, s, e, w, o, l, r, said, ks, bs, cs, n, rw, hw, ord, more))

# No two lanes owe the same offer
# -------------------------------

def alike(+b: Bool, +r: Q.Host, +two: Nat, +m: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +p: Nat, +hp: Gc.Le(1n+p, 128n), +nl: {b && Q.Is.loose(Sl.Slice.links(two), Nat.add(Sl.Slice.links(two), p)) == False{} : Bool}, +vw: S.View.of(bs, m, two, v), +uw: S.View.of(cs, m, two, u), +h: Q.Sim(b, r, two, v, u)) -> {Bt.Slot(cs, two, m, p) == Bt.Slot(bs, two, m, p) : En.Mu()}:
  +q = Nat.add(Sl.Slice.links(two), p)
  Equal.trans(En.Mu(), Bt.Slot(cs, two, m, p), Me.Read(u, 0, Gr.U(q)), Bt.Slot(bs, two, m, p), En.slot.of(cs, two, m, u, p, hp, uw),
    Equal.trans(En.Mu(), Me.Read(u, 0, Gr.U(q)), Me.Read(v, 0, Gr.U(q)), Bt.Slot(bs, two, m, p), Q.same(b, r, two, v, u, q, K.le.lt(q, Sl.Slice.size(two), Is.in.slice(two, p, hp)), nl, h), Equal.sym(En.Mu(), Bt.Slot(bs, two, m, p), Me.Read(v, 0, Gr.U(q)), En.slot.of(bs, two, m, v, p, hp, vw))))

def loose(b: Bool, +two: Nat, +q: Nat, +e: {Q.Is.link(q) == False{} : Bool}) -> {b && Q.Is.loose(Sl.Slice.links(two), Nat.add(Sl.Slice.links(two), q)) == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      e

def sole.lane(+b: Bool, +r: Q.Host, +two: Nat, +e: U32, +m: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +vw: S.View.of(bs, m, two, v), h: Q.Seen(b, r, m, two, v, cs)) -> Es.Lane(bs, cs, two, e, e, m):
  match h:
    case Tuple{+u, Tuple{+uw, +i}}:
      Eo.kept(bs, cs, two, e, m, alike(b, r, two, m, v, u, bs, cs, 47n, {==}, loose(b, two, 47n, {==}), vw, uw, i), alike(b, r, two, m, v, u, bs, cs, 104n, {==}, loose(b, two, 104n, {==}), vw, uw, i))

def sole.first(+b: Bool, +r: Q.Host, +two: Nat, +e: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +h: Q.Sim(b, r, two, bs, cs)) -> Es.Lane(bs, cs, two, e, e, 0n):
  Eo.kept(bs, cs, two, e, 0n, Q.same(b, r, two, bs, cs, Nat.add(Sl.Slice.links(two), 47n), K.le.lt(Nat.add(Sl.Slice.links(two), 47n), Sl.Slice.size(two), Is.in.slice(two, 47n, {==})), loose(b, two, 47n, {==}), h),
    Q.same(b, r, two, bs, cs, Nat.add(Sl.Slice.links(two), 104n), K.le.lt(Nat.add(Sl.Slice.links(two), 104n), Sl.Slice.size(two), Is.in.slice(two, 104n, {==})), loose(b, two, 104n, {==}), h))

def sole.less(j: Nat, +t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +l: Nat, +r: Q.Host, +bs: Mm.Buffers, +cs: Mm.Buffers, +ts: Tasks(), +said: Nats(), +ks: S.Cells, +p: U32, +k: U32, +c: U32, +n: Ended(l, r, N.Prog.two(g), bs, cs), +hj: Gc.Le(1n+j, 64n), +f: Es.Lane(bs, cs, N.Prog.two(g), e, e, 0n), h: N.Lanes.now(j, t, g, e, o, ts, said, ks, bs, p, k, c)) -> Es.Less(1n+j, bs, cs, N.Prog.two(g), e, e):
  match j hj h:
    case 0n _ _:
      (f, Unit{})
    case 1n++i +hj Tuple{Tuple{+v, Tuple{Tuple{+vw, _}, _}}, more}:
      (sole.lane(Nat.is_eq(1n+i, l), r, N.Prog.two(g), e, 1n+i, v, bs, cs, vw, seen(l, r, N.Prog.two(g), bs, cs, n, 1n+i, v, K.le.lt(1n+i, 64n, hj), vw)),
        sole.less(i, t, g, e, o, l, r, bs, cs, ts, said, ks, p, k, c, n, K.le.trans(1n+i, 2n+i, 64n, K.le.succ(1n+i, 1n+i, K.le.refl(1n+i)), hj), f, more))

# WHAT THE TASKS, THE VALUES AND THE OTHER LANES HAVE STAYS. l: the lane that ended is one of the first o
def others(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Q.Host, +a: S.All, +us: Tasks(), +ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, +p: U32, +k: U32, +c: U32, +n: Ended(l, r, N.Prog.two(g), bs, cs), +hw: Gc.Le(w, 64n), +ho: Gc.Le(1n+l, o),
  h: N.Others.now.far(ix, N.Turn{g, q, s, Me.Bit(Q.Bank(r)), e, w}, o, a, us, ks, bs, p, k, c)) -> N.Others.now.far(Q.Ix(r, ix), N.Turn{g, q, s, Me.Bit(Q.Bank(r)), e, w}, o, a, us, ks, cs, p, k, c):
  match h:
    case (((a1, (+a2, a0)), ((a3, +w3), a4)), (a5, (a6, (((a7, nt), (a8, (a9, af))), ((b1, b3), +b2))))):
      +two = {N.Prog.two(g) : Nat}
      +x = memory(l, r, two, bs, cs, n)
      +vs = {S.Said.ids(N.All.said(a)) : Nats()}
      +ts = {N.All.tasks(a) : Tasks()}
      (((a1, (real(N.Prog.layout(g), ks, bs, cs, x, a2), told(N.Prog.nums(g), N.Prog.marks(g), bs, cs, ks, x, a0))), ((a3, w3), a4)), (tasks(us, ix, g, q, s, e, w, o, l, r, vs, ks, bs, cs, n, (whole(l, r, two, bs, cs, n), a2), hw, w3, a5), (saids(N.All.said(a), g, q, s, e, w, o, l, r, ks, bs, cs, n, a6),
        (((L.quiets(S.Tasks.wants(ts), vs, bs, cs, x, a7), nt), (opens(N.Tasks.open(ts), g, q, s, e, w, o, l, r, List.append(&2, Nat, S.Tasks.owns(ts), vs), bs, cs, n, hw, ho, a8), (L.flags(List.append(&2, Nat, S.Tasks.owns(ts), N.Tasks.open(ts)), N.Tasks.lefts(ts), bs, cs, x, a9), fresh(List.append(&2, Nat, S.Tasks.owns(ts), N.Tasks.open(ts)), g, q, s, e, w, o, l, r, S.Tasks.owns(ts), bs, cs, n, hw, ho, af)))),
          ((echo(g, q, s, e, w, o, l, r, Nat.is_eq(0n, l), bs, cs, bs, cs, N.Cells.notes(ks), ts, vs, n, hw, ho, first(l, r, two, bs, cs, n), b1), Es.stays(64n, bs, cs, two, e, e, sole.less(63n, N.Turn{g, q, s, Me.Bit(Q.Bank(r)), e, w}, g, e, o, l, r, bs, cs, ts, vs, ks, p, k, c, n, {==}, sole.first(Nat.is_eq(0n, l), r, two, e, bs, cs, first(l, r, two, bs, cs, n)), b2), b3)), lanes(63n, g, q, s, e, w, o, l, r, bs, cs, ts, vs, ks, p, k, c, n, hw, ho, {==}, b2))))))
