# What a lane that decides sees in the other buffers, and in the slice of the first lane
# ======================================================================================
#
# As ./lanes_enter_back.bend, for the links, the memory, and the words of the first lane: from the buffers after Kept.code to those before it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as D0
import ../../../../Shared/proofs/u32.bend as Ut
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../tuning.bend as Tune
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/operand.bend as O
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Lr
import ./lanes_apart.bend as Ap
import ./lanes_holds.bend as H
import ../../../../Shared/proofs/order_inc.bend as Oi
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/refs.bend as Rf
import ./lanes_enter.bend as E
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ../../Link/proofs/frames.bend as Fm
import ../../Link/proofs/writes.bend as Wr
import ../../Link/proofs/turn.bend as Tu
import ./lanes_words.bend as Lw
import ./lanes_watch.bend as Wa
import ./lanes_jumps.bend as J
import ./lanes_show.bend as Shw
import ./lanes_clean_code.bend as Cc
import ./lanes_fresh_code.bend as Fc
import ./lanes_begin.bend as Be
import ./lanes_again.bend as Ag
import ./lanes_topped.bend as Td2
import ./lanes_make_numbers.bend as Mn
import ./lanes_enter_control.bend as Ec1
import ./lanes_enter_places.bend as Pl
import ./lanes_enter_begin.bend as Eb
import ./lanes_enter_again.bend as Ea
import ./lanes_enter_first.bend as Ef
import ./lanes_enter_counted.bend as Ec
import ./lanes_enter_memory.bend as Em
import ./lanes_enter_pass.bend as Ep
import ./lanes_enter_begins.bend as Eb0
import ./lanes_enter_numbers.bend as En
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../Machine/impl.bend as Ma
import ./lanes_steps.bend as T
import ./lanes_clean.bend as Cl
import ./lanes_pieces.bend as P
import ./lanes_atop.bend as At
import ./lanes_note_law.bend as Nl
import ./lanes_enter_top.bend as Et
import ./lanes_enter_law.bend as Lx
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_then.bend as T1
import ../../Machine/proofs/decides_text.bend as Y
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/work_over_text.bend as Ov
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/enter_ends.bend as Ee
import ./lanes_areas.bend as Ar
import ./lanes_enter_drops.bend as Dr
import ./lanes_left_law.bend as Ll
import ./lanes_decide_enter.bend as De
import ./lanes_enter_join.bend as Ej
import ./lanes_enter_kept.bend as Ek
import ./lanes_enter_outcome.bend as Oc
import ./lanes_enter_quiet.bend as Qu
import ./lanes_enter_ready.bend as Rd
import ./lanes_enter_starts.bend as Es
import ./lanes_enter_twice.bend as Tw
import ./lanes_links.bend as Ln
import ./lanes_takes_on.bend as To
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_due_places.bend as Dp
import ./lanes_enter_whole.bend as Ew
import ./lanes_enter_step.bend as Es2
import ./lanes_first.bend as Fi
import ./lanes_gather.bend as Ga
import ./lanes_sees.bend as Se
import ../../Machine/proofs/park_words.bend as Pw
import ../../Machine/proofs/slice.bend as Sc
import ../../Shader/impl.bend as Sh
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/run.bend as R
import ./lanes_lane.bend as La
import ./lanes_kept_back.bend as Kb
import ./lanes_enter_back.bend as Ba
import ./lanes_enter_had.bend as Eh
import ./lanes_enter_state.bend as Es3
import ./lanes_main.bend as M
import ../../Model/proofs/up.bend as Up
import ./lanes_enter_table.bend as Eta

def Xs() -> Data:
  List<&2, U32>

# The links of the lane
# ---------------------

# the link i, which is none of the six. q: its number, written out
def link(+l: Nat, +two: Nat, +nn: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +u: Mm.Buffers, +bk: Ba.Back(l, two, nn, vs, bs, v, ws, cs, u), +i: Nat, +q: U32, +x: U32, +hi: Gc.Le(1n+i, 128n), +e: {Gr.U(i) == q : U32}, +fr: Kb.Free(q), h: S.Link.is(u, two, q, x)) -> S.Link.is(v, two, q, x):
  +j = Nat.add(Sl.Slice.links(two), i)
  +sa = K.p2.fst(Kb.Saves(l, two, nn, vs, bs, v, ws, cs), S.View.of(cs, l, two, u), bk)
  +vu = K.p2.snd(Kb.Saves(l, two, nn, vs, bs, v, ws, cs), S.View.of(cs, l, two, u), bk)
  +ej = {(%e : {Gr.U(j) == J.Link.word(two, _) : U32}; Gr.nat(Sl.Slice.links(two), i)) : {Gr.U(j) == J.Link.word(two, q) : U32}}
  %ej : {Me.Read(v, 0, _) == Some{x} : Maybe<&2, U32>}
  Kb.own(l, two, nn, vs, bs, v, ws, cs, u, j, x, sa, vu, K.le.lt(j, Sl.Slice.size(two), Fi.link.lt(i, two, hi)), (%Equal.sym(U32, Gr.U(j), J.Link.word(two, q), ej) : {St.Not(Kb.Six(two, vs), 0, _) == True{} : Bool}; Kb.free.not(two, vs, q, fr)), (%Equal.sym(U32, Gr.U(j), J.Link.word(two, q), ej) : {Me.Read(u, 0, _) == Some{x} : Maybe<&2, U32>}; h))

# The first lane
# --------------

# a word of the first slice, for a lane from 1 on
def first.far(+l: Nat, +two: Nat, +p: Nat, +f: Kb.Fits(two), +h1: Gc.Le(1n, l), +hl: Gc.Le(1n+l, 64n), +hp: Gc.Le(1n+p, Sl.Slice.size(two))) -> {Sc.Slice.has(Ln.Start(l, two), Sl.Slice.size(two), Gr.U(p)) == False{} : Bool}:
  +z = Sl.Slice.size(two)
  +a = Nat.mul(l, z)
  +zz = {K.le.trans(z, Nat.mul(1n, z), a, (%Equal.sym(Nat, Nat.mul(1n, z), z, K.add.zero(z)) : Gc.Le(z, _); K.le.refl(z)), Fi.le.times(1n, l, z, h1)) : Gc.Le(z, a)}
  Kb.outside(a, z, p, Kb.top(0n, p, two, f, {==}, hp), Kb.whole.fits(l, two, f, hl), Inl{K.le.trans(1n+p, z, a, hp, zz)})

# LEMMA: the link i of the first lane
def first(+l: Nat, +two: Nat, +nn: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +sa: Kb.Saves(l, two, nn, vs, bs, v, ws, cs), +i: Nat, +q: U32, +x: U32, +f: Kb.Fits(two), +h1: Gc.Le(1n, l), +hl: Gc.Le(1n+l, 64n), +hi: Gc.Le(1n+i, 128n), +e: {Gr.U(i) == q : U32}, h: S.Link.is(cs, two, q, x)) -> S.Link.is(bs, two, q, x):
  +j = Nat.add(Sl.Slice.links(two), i)
  +ej = {(%e : {Gr.U(j) == J.Link.word(two, _) : U32}; Gr.nat(Sl.Slice.links(two), i)) : {Gr.U(j) == J.Link.word(two, q) : U32}}
  Kb.far(l, two, nn, vs, bs, v, ws, cs, J.Link.word(two, q), x, sa, (%ej : {Sc.Slice.has(Ln.Start(l, two), Sl.Slice.size(two), _) == False{} : Bool}; first.far(l, two, j, f, h1, hl, Fi.link.lt(i, two, hi))), h)

# in the words of the code
def said.word(+two: Nat, +i: U32, +b: Bool) -> {J.Link.word(two, U32.add(i, Me.Bit(b))) == Y.Said(Ln.Halves(two), i, b) : U32}:
  Equal.cong(Nat, U32, z => U32.add(Gr.U(z), U32.add(i, Me.Bit(b))), Sl.Slice.links(two), Nat.double(Ln.Halves(two)), Equal.sym(Nat, Nat.double(Ln.Halves(two)), Sl.Slice.links(two), Ln.halves(two)))

def said(+bs: Mm.Buffers, +two: Nat, +i: U32, +b: Bool, +x: U32, h: S.Link.is(bs, two, U32.add(i, Me.Bit(b)), x)) -> {Me.Read(bs, 0, Y.Said(Ln.Halves(two), i, b)) == Some{x} : Maybe<&2, U32>}:
  %said.word(two, i, b) : {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>}
  h

# The memory
# ----------

def sym(+u: Mm.Buffers, +v: Mm.Buffers, +b: U32, e: Sc.Buffer.same(u, v, b)) -> Sc.Buffer.same(v, u, b):
  Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, b), Mm.Buffers.at(v, b), e)

# what the lane sees is one of the buffers itself
def seen(+bs: Mm.Buffers, +l: Nat, +two: Nat, +v: Mm.Buffers, vw: S.View.of(bs, l, two, v)) -> Sc.Buffer.same(v, bs, 1):
  (_, (_, (a, _))) = vw
  a

def kept(+l: Nat, +two: Nat, +nn: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +sa: Kb.Saves(l, two, nn, vs, bs, v, ws, cs)) -> Sc.Buffer.same(cs, bs, 1):
  +z = {Kb.shared(l, two, nn, vs, bs, v, ws, cs, sa) : Sc.Shared.same(cs, bs)}
  K.p2.fst(Sc.Buffer.same(cs, bs, 1), K.P2(Sc.Buffer.same(cs, bs, 2), Sc.Buffer.same(cs, bs, 3)), z)

# LEMMA: the state says the memory for v
def memory(+l: Nat, +two: Nat, +nn: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +sa: Kb.Saves(l, two, nn, vs, bs, v, ws, cs), +vw: S.View.of(bs, l, two, v)) -> Sc.Buffer.same(cs, v, 1):
  Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(cs, 1), Mm.Buffers.at(bs, 1), Mm.Buffers.at(v, 1), kept(l, two, nn, vs, bs, v, ws, cs, sa), sym(v, bs, 1, seen(bs, l, two, v, vw)))

def memory.view(+l: Nat, +two: Nat, +nn: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +u: Mm.Buffers, +bk: Ba.Back(l, two, nn, vs, bs, v, ws, cs, u), +vw: S.View.of(bs, l, two, v)) -> Sc.Buffer.same(u, v, 1):
  +sa = K.p2.fst(Kb.Saves(l, two, nn, vs, bs, v, ws, cs), S.View.of(cs, l, two, u), bk)
  +vu = K.p2.snd(Kb.Saves(l, two, nn, vs, bs, v, ws, cs), S.View.of(cs, l, two, u), bk)
  Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, 1), Mm.Buffers.at(cs, 1), Mm.Buffers.at(v, 1), seen(cs, l, two, u, vu), memory(l, two, nn, vs, bs, v, ws, cs, sa, vw))

def counts(+l: Nat, +two: Nat, +nn: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +u: Mm.Buffers, +bk: Ba.Back(l, two, nn, vs, bs, v, ws, cs, u), +vw: S.View.of(bs, l, two, v), +n: Lr.Nums, +s: S.Space, +a: Nat, +x: Nat, h: Eh.Counts(n, u, s, a, x)) -> Eh.Counts(n, v, s, a, x):
  (h0, h1) = h
  +e = {memory.view(l, two, nn, vs, bs, v, ws, cs, u, bk, vw) : Sc.Buffer.same(u, v, 1)}
  (Se.has.same(n, Nt.Wd.num{a}, u, v, Nat.sub(S.Space.watch(s, 0n), 1n), e, h0), Se.has.same(n, Nt.Wd.num{x}, u, v, S.Space.watch(s, 958n), e, h1))

# whole pages
def pages.of(+bs: Mm.Buffers, h: M.Whole(bs, 1)) -> Hp.Ex(Nat, q => Gc.And(Dp.Small(q), Wa.Pages(bs, q))):
  (+n, (+s, (+lt, +e))) = h
  +dd = U32.div(n, 16384)
  (U32.to_nat(dd), (Q.lt.nat(dd, 65536, lt), Equal.trans(Maybe<&2, U32>, W.Size(bs, 1), Some{n}, Some{U32.mul(U32.from_nat(U32.to_nat(dd)), 16384)}, s,
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, n, U32.mul(U32.from_nat(U32.to_nat(dd)), 16384), (%Equal.sym(U32, U32.from_nat(U32.to_nat(dd)), dd, Na.from.to(dd)) : {n == U32.mul(_, 16384) : U32}; Equal.sym(U32, U32.mul(dd, 16384), n, e))))))

# The room of the lane
# --------------------

def idle.space(+l: Nat, +two: Nat, +nn: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +u: Mm.Buffers, +bk: Ba.Back(l, two, nn, vs, bs, v, ws, cs, u), +vw: S.View.of(bs, l, two, v), +n: Lr.Nums, s: S.Space, h: N.Space.idle(n, u, s)) -> N.Space.idle(n, v, s):
  match s h:
    case S.Space{+start, +lim, +base, +old, Gc.Regs{_, _, _, _, _, _, +end, +next}, _} g:
      Ba.idle(l, two, nn, vs, bs, v, ws, cs, u, bk, n, start, lim, base, old, end, next, g)

def before(+l: Nat, +two: Nat, +nn: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +u: Mm.Buffers, +bk: Ba.Back(l, two, nn, vs, bs, v, ws, cs, u), +e: U32, h: Eta.Before(u, two, e)) -> Eta.Before(v, two, e):
  (+x, (+l0, +lt)) = h
  (x, (link(l, two, nn, vs, bs, v, ws, cs, u, bk, 86n, G.At.made(), x, {==}, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), l0), lt))
