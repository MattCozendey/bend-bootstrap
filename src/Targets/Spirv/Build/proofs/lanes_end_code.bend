# The last code of a lane, whole
# ==============================
#
# From the words that a lane saved (Save.code of ./lanes_lane.bend) the last code of the shader has a meaning, and Left says what the slices have then: the board (./lanes_end_report.bend), the bank, and for the first lane
# what it says to the others and to the host. Everything is said of yb, the words that the lane saved, and of z, those that it leaves.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/dry.bend as Dr
import ../../Machine/proofs/first_start.bend as Fi
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/names.bend as Na
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/places.bend as P
import ../../Machine/proofs/rooms.bend as Ro
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/sizes.bend as Sz
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/width.bend as Wd
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_main.bend as M
import ./lanes_lane.bend as Lane
import ./lanes_links.bend as Ln
import ./lanes_end_step.bend as St
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/nat.bend as Nt
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Machine/proofs/report_text.bend as Y
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/together_step.bend as Ts
import ./lanes_still.bend as Q
import ./lanes_end_facts.bend as Ef
import ./lanes_end_words.bend as Ew
import ./lanes_end_report.bend as Er
import ./lanes_end_skip.bend as Es
import ./lanes_end_there.bend as Et
import ./lanes_end_own.bend as Eo
import ./lanes_end_move.bend as Em
import ./lanes_end_run.bend as Ru
import ./lanes_end_told.bend as Tl
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/owner_text.bend as Tx
import ../../Machine/proofs/owner.bend as Ow
import ../../Machine/proofs/banks_text.bend as Bn
import ../../Machine/proofs/assign.bend as A
import ./lanes_owner.bend as Ob
import ../../../../Shared/proofs/numop.bend as No
import ./lanes_end_first.bend as Fw
import ./lanes_still_lane.bend as L0
import ./lanes_still_state.bend as As
import ./lanes_end_near.bend as Ne
import ../../Machine/proofs/banks_steps_text.bend as X
import ./lanes_bridge.bend as Br
import ./lanes_now.bend as N
import ./lanes_end_vars.bend as Va
import ./lanes_end_banks.bend as Ba
import ./lanes_end_count.bend as Co

def Vs() -> Data:
  List<&2, U32>

def Areas(+two: Nat) -> Ar.Areas():
  Ln.Areas(Ln.Halves(two))

# After the words of the first lane
# ---------------------------------

def own.zero(b: Bool) -> {Q.Has(Fw.Own.xs(b), 0n) == False{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def same.link(+q: Nat, +two: Nat, +b: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +hq: Gc.Le(1n+q, 128n), +nl: {Q.Has(Fw.Own.xs(b), q) == False{} : Bool}, +m: Fw.Mine(Sl.Slice.size(two), 0n, two, b, bs, cs)) -> Em.Same(0n, two, Nat.add(Sl.Slice.links(two), q), bs, cs):
  +z = {Sl.Slice.links(two) : Nat}
  +n = {Nat.add(z, q) : Nat}
  Fw.mine.same(n, 0n, two, b, bs, cs, (%Equal.sym(Nat, Nat.sub(n, z), q, K.sub.add(z, q)) : {Q.Is.host(n) || Q.Has(Fw.Own.xs(b), _) == False{} : Bool}; %Equal.sym(Bool, Q.Has(Fw.Own.xs(b), q), False{}, nl) : {Q.Is.host(n) || _ == False{} : Bool}; {==}),
    Fw.mine.at(Sl.Slice.size(two), n, 0n, two, b, bs, cs, K.le.lt(n, Sl.Slice.size(two), Sl.link.word(two, q, hq)), m))

# The words of the board
# ----------------------

# the five words of the board in the bank c hold the same
def Five(k: Nat, +l: Nat, +two: Nat, +c: Bool, +cs: Mm.Buffers, +z: Mm.Buffers) -> Data:
  match k:
    case 0n:
      Unit
    case 1n++j:
      Gc.And(Em.Same(l, two, Nat.add(Sl.Slice.links(two), Bt.Place(c, j)), cs, z), Five(j, l, two, c, cs, z))

def low(c: Bool, +j: Nat, +h: Gc.Le(1n+j, 5n)) -> Gc.Le(1n+Bt.Place(c, j), 128n):
  match c:
    case True{}:
      K.le.trans(1n+Nat.add(114n, j), 119n, 128n, h, {==})
    case False{}:
      K.le.trans(1n+Nat.add(109n, j), 114n, 128n, h, {==})

def away(b: Bool, +j: Nat, +h: Gc.Le(1n+j, 5n)) -> {Q.Has(Fw.Own.xs(b), Bt.Place(Bool.not(b), j)) == False{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def five.first(k: Nat, +two: Nat, +b: Bool, +cs: Mm.Buffers, +z: Mm.Buffers, +hk: Gc.Le(k, 5n), +m: Fw.Mine(Sl.Slice.size(two), 0n, two, b, cs, z)) -> Five(k, 0n, two, Bool.not(b), cs, z):
  match k:
    case 0n:
      Unit{}
    case 1n++j:
      (same.link(Bt.Place(Bool.not(b), j), two, b, cs, z, low(Bool.not(b), j, hk), away(b, j, hk), m), five.first(j, two, b, cs, z, K.le.trans(j, 1n+j, 5n, K.le.succ(j, j, K.le.refl(j)), hk), m))

def five.other(k: Nat, +l: Nat, +two: Nat, +c: Bool, +cs: Mm.Buffers, +z: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +hk: Gc.Le(k, 5n), +m: Ew.But(l, Nil{}, two, cs, z)) -> Five(k, l, two, c, cs, z):
  match k:
    case 0n:
      Unit{}
    case 1n++j:
      (Em.same(l, Nil{}, two, cs, z, Nat.add(Sl.Slice.links(two), Bt.Place(c, j)), hl, Sl.link.word(two, Bt.Place(c, j), low(c, j, hk)), {==}, m), five.other(j, l, two, c, cs, z, hl, K.le.trans(j, 1n+j, 5n, K.le.succ(j, j, K.le.refl(j)), hk), m))

# the words that Owner.end reads, as the lane saved them
def Clear.far(ps: C.Cells(), +b: Bool) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{C.Cell{f, +i, _}, rest}:
      (Nat.is_le(1n+U32.to_nat(i), 128n) && (Bool.not(f) || Bool.not(Q.Has(Ne.Two(b), U32.to_nat(i))))) && Clear.far(rest, b)

def clear.far(w: Fw.Words, b: Bool) -> S.Yes(Clear.far(Fw.Cells(w), b)):
  match w b:
    case Fw.Words{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} True{}:
      {==}
    case Fw.Words{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} False{}:
      {==}

def far.one(f: Bool, +i: U32, +x: U32, +two: Nat, +b: Bool, +yb: Mm.Buffers, +cs: Mm.Buffers, +c: S.Yes(Nat.is_le(1n+U32.to_nat(i), 128n) && (Bool.not(f) || Bool.not(Q.Has(Ne.Two(b), U32.to_nat(i))))), +m: Ew.But(0n, Ne.Two(b), two, cs, yb), h: C.Holds(f, i, x, 0, Fw.Links(two), cs)) -> C.Holds(f, i, x, 0, Fw.Links(two), yb):
  match f h:
    case True{} Tuple{a, d}:
      +p = U32.to_nat(i)
      +n = {Nat.add(Sl.Slice.links(two), p) : Nat}
      +nx = Bool.not(Q.Has(Ne.Two(b), p))
      +hp = {K.and.l(Nat.is_le(1n+p, 128n), nx, c) : Gc.Le(1n+p, 128n)}
      +e = {Em.same(0n, Ne.Two(b), two, cs, yb, n, {==}, Sl.link.word(two, p, hp), Em.sub.link(two, p, Ne.Two(b), K.not.t(Q.Has(Ne.Two(b), p), K.and.r(Nat.is_le(1n+p, 128n), nx, c))), m) : Em.Same(0n, two, n, cs, yb)}
      +ad = {Equal.trans(U32, C.Addr(True{}, 0, Fw.Links(two), i), Gr.U(n), Em.At.word(0n, two, n), Fw.number(two, True{}, i), Equal.sym(U32, U32.add(0, Gr.U(n)), Gr.U(n), Gr.zero.l(Gr.U(n)))) : {C.Addr(True{}, 0, Fw.Links(two), i) == Em.At.word(0n, two, n) : U32}}
      ((%Equal.sym(U32, C.Addr(True{}, 0, Fw.Links(two), i), Em.At.word(0n, two, n), ad) : {Me.Read(yb, 0, _) == Some{x} : Maybe<&2, U32>}; Equal.trans(Maybe<&2, U32>, Me.Read(yb, 0, Em.At.word(0n, two, n)), Me.Read(cs, 0, Em.At.word(0n, two, n)), Some{x}, e, (%ad : {Me.Read(cs, 0, _) == Some{x} : Maybe<&2, U32>}; a))), d)
    case False{} Tuple{a, d}:
      +p = U32.to_nat(i)
      +hp = {K.and.l(Nat.is_le(1n+p, 128n), True{}, c) : Gc.Le(1n+p, 128n)}
      +e = {Em.same(0n, Ne.Two(b), two, cs, yb, p, {==}, K.le.trans(1n+p, 128n, Sl.Slice.size(two), hp, {==}), (%Equal.sym(Nat, Nat.sub(p, Sl.Slice.links(two)), 0n, Em.sub.word(two, p, K.le.trans(p, 1n+p, 128n, K.le.succ(p, p, K.le.refl(p)), hp))) : {Q.Has(Ne.Two(b), _) == False{} : Bool}; Ne.two.zero(b)), m) : Em.Same(0n, two, p, cs, yb)}
      (Equal.trans(Maybe<&2, U32>, Me.Read(yb, 0, U32.add(0, i)), Me.Read(cs, 0, U32.add(0, i)), Some{x}, (%Ar.as.nat(i) : {Me.Read(yb, 0, U32.add(0, _)) == Me.Read(cs, 0, U32.add(0, _)) : Maybe<&2, U32>}; e), a), d)

def far(ps: C.Cells(), +two: Nat, +b: Bool, +yb: Mm.Buffers, +cs: Mm.Buffers, +c: S.Yes(Clear.far(ps, b)), +m: Ew.But(0n, Ne.Two(b), two, cs, yb), h: C.All(ps, 0, Fw.Links(two), cs)) -> C.All(ps, 0, Fw.Links(two), yb):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{C.Cell{+f, +i, +x}, +rest} Tuple{a, more}:
      +ok = Nat.is_le(1n+U32.to_nat(i), 128n) && (Bool.not(f) || Bool.not(Q.Has(Ne.Two(b), U32.to_nat(i))))
      (far.one(f, i, x, two, b, yb, cs, K.and.l(ok, Clear.far(rest, b), c), m, a), far(rest, two, b, yb, cs, K.and.r(ok, Clear.far(rest, b), c), m, more))
