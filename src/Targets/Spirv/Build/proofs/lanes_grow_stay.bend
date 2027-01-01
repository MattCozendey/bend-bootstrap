# The first lane, when the host changed nothing that its walk sees
# ================================================================
#
# The question was none, or the answer came before (Reply.stay): the memory has the pages that it had, and the count was written already. So the lane u = Up(x, t, v) has the words of v, but for the words 0, 2 and 4 of control.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Code/impl.bend as Cd
import ./lanes_state.bend as S
import ./lanes_clean_code.bend as Cc
import ./lanes_pieces.bend as P
import ./lanes_sees.bend as Se
import ./lanes_now.bend as N
import ./lanes_grow.bend as Q
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/numop.bend as Qn
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../Model/impl.bend as Sv
import ./lanes_host.bend as H
import ./lanes_boots_host.bend as Bh
import ./lanes_own_view.bend as O
import ./lanes_own_notes.bend as On
import ./lanes_grow_lane.bend as L
import ./lanes_grow_ghost.bend as Gh
import ./lanes_grow_break.bend as B
import ./lanes_grow_walk.bend as Wk
import ../../Model/proofs/up.bend as Up
import ./lanes_apart.bend as Ap
import ./lanes_rest_half.bend as Rh
import ./lanes_lists.bend as Ll
import ./lanes_left_watch.bend as Lf
import ./lanes_follow_hat.bend as Fh
import ../../../../Shared/proofs/numop.bend as No
import ./lanes_grow_held.bend as Hd
import ./lanes_grow_bond.bend as Bo
import ../../../../Shared/proofs/u32.bend as Uu

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def Mu() -> Data:
  Maybe<&2, U32>

def Act(+a: U32, +k: U32) -> H.Act:
  H.Act.more{a, k}

def Stay(+x: H.Act, +two: Nat, +v: Mm.Buffers) -> Data:
  Q.Facts(Q.Reply.stay{}, x, two, v)

# The words of control
# --------------------

def one.word.if(q: Bool, +t: Nat, +k: U32, +v: Mm.Buffers, +j: U32, +e: {U32.is_eq(j, 34) == q : Bool}, +hj: H.Far(j), +f: H.Fine(v, Act(1, k)), +c: S.Control.is(v, 34, k), +h: H.Has(v, 34)) -> {Me.Read(Gh.Up(Act(1, k), t, v), 0, j) == Me.Read(v, 0, j) : Mu()}:
  match q e:
    case True{} +e:
      %Equal.sym(U32, j, 34, Qn.eq.of(j, 34, e)) : {Me.Read(Gh.Up(Act(1, k), t, v), 0, _) == Me.Read(v, 0, _) : Mu()}
      Equal.trans(Mu(), Me.Read(Gh.Up(Act(1, k), t, v), 0, 34), Some{k}, Me.Read(v, 0, 34), H.put.there(H.To(v, Act(1, k), t), 34, k, B.to.has(1, k, t, v, 34, f, h)), Equal.sym(Mu(), Me.Read(v, 0, 34), Some{k}, c))
    case False{} +e:
      Equal.trans(Mu(), Me.Read(Gh.Up(Act(1, k), t, v), 0, j), Me.Read(H.To(v, Act(1, k), t), 0, j), Me.Read(v, 0, j), H.put.other(H.To(v, Act(1, k), t), 34, k, j, e), H.to.word(v, Act(1, k), t, j, hj, f))

# LEMMA
def word(x: H.Act, +t: Nat, +two: Nat, +v: Mm.Buffers, +j: U32, +hj: H.Far(j), f: H.Fine(v, x), h: Stay(x, two, v)) -> {Me.Read(Gh.Up(x, t, v), 0, j) == Me.Read(v, 0, j) : Mu()}:
  match x f h:
    case H.Act.idle{} _ _:
      H.to.word(v, H.Act.idle{}, t, j, hj, Unit{})
    case H.Act.more{+a, +k} +f Tuple{+e, Tuple{_, Tuple{_, Tuple{_, +c}}}}:
      %Equal.sym(U32, a, 1, e) : {Me.Read(Gh.Up(Act(_, k), t, v), 0, j) == Me.Read(v, 0, j) : Mu()}
      one.word.if(U32.is_eq(j, 34), t, k, v, j, {==}, hj, (%e : H.Fine(v, Act(_, k)); f), c, H.has(v, 34, k, c))

# The memory
# ----------

def size.of(+k: U32, +t: Nat, +v: Mm.Buffers, +f: H.Fine(v, Act(1, k)), +h4: H.Has(v, 4), +s: {W.Size(v, 1) == Some{U32.mul(k, 16384)} : Mu()}) -> {W.Size(Gh.Up(Act(1, k), t, v), 1) == W.Size(v, 1) : Mu()}:
  Equal.trans(Mu(), W.Size(Gh.Up(Act(1, k), t, v), 1), W.Size(H.To(v, Act(1, k), t), 1), W.Size(v, 1), Equal.cong(MB(), Mu(), m => W.Size.of(m), Mm.Buffers.at(Gh.Up(Act(1, k), t, v), 1), Mm.Buffers.at(H.To(v, Act(1, k), t), 1), Q.say.at(Act(1, k), H.To(v, Act(1, k), t), 1, {==})),
    Equal.trans(Mu(), W.Size(H.To(v, Act(1, k), t), 1), Some{U32.mul(k, 16384)}, W.Size(v, 1), Bo.said.one(k, v, t, h4, H.said(v, 1, k, t, f, h4)), Equal.sym(Mu(), W.Size(v, 1), Some{U32.mul(k, 16384)}, s)))

# LEMMA: it is as long as before
def size(x: H.Act, +t: Nat, +two: Nat, +v: Mm.Buffers, f: H.Fine(v, x), h: Stay(x, two, v)) -> {W.Size(Gh.Up(x, t, v), 1) == W.Size(v, 1) : Mu()}:
  match x f h:
    case H.Act.idle{} _ _:
      Equal.cong(MB(), Mu(), m => W.Size.of(m), Mm.Buffers.at(H.To(v, H.Act.idle{}, t), 1), Mm.Buffers.at(v, 1), H.to.at(v, H.Act.idle{}, t, 1, {==}))
    case H.Act.more{+a, +k} +f Tuple{+e, Tuple{_, Tuple{_, Tuple{+s, +c}}}}:
      %Equal.sym(U32, a, 1, e) : {W.Size(Gh.Up(Act(_, k), t, v), 1) == W.Size(v, 1) : Mu()}
      size.of(k, t, v, (%e : H.Fine(v, Act(_, k)); f), B.has.le(v, 4n, 34n, {==}, {==}, {==}, H.has(v, 34, k, c)), s)

# LEMMA: the arrays
def arrays(x: H.Act, +t: Nat, +two: Nat, +v: Mm.Buffers, h: Stay(x, two, v)) -> {Mm.Buffers.at(Gh.Up(x, t, v), 2) == Mm.Buffers.at(v, 2) : MB()}:
  match x h:
    case H.Act.idle{} _:
      H.to.at(v, H.Act.idle{}, t, 2, {==})
    case H.Act.more{+a, +k} Tuple{+e, _}:
      %Equal.sym(U32, a, 1, e) : {Mm.Buffers.at(Gh.Up(Act(_, k), t, v), 2) == Mm.Buffers.at(v, 2) : MB()}
      Equal.trans(MB(), Mm.Buffers.at(Gh.Up(Act(1, k), t, v), 2), Mm.Buffers.at(H.Done(v, Act(1, k)), 2), Mm.Buffers.at(v, 2), Bo.one.up(Act(1, k), t, v, 2, {==}),
        Equal.trans(MB(), Mm.Buffers.at(H.Done(v, Act(1, k)), 2), Mm.Buffers.at(H.Grown(v, 1, k), 2), Mm.Buffers.at(v, 2), H.put.at(H.Grown(v, 1, k), 4, k, 2, {==}), H.grown.other(v, 1, k, 2, {==})))

# Each word of the memory
# -----------------------

# the same words, and the same end
def Flat(+n: U32, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And({W.Size(u, 1) == Some{n} : Mu()}, Hd.Same(n, v, u))

def flat.if(q: Bool, +i: U32, +n: U32, +v: Mm.Buffers, +u: Mm.Buffers, +e: {U32.is_lt(i, n) == q : Bool}, h: Flat(n, v, u)) -> {Me.Read(v, 1, i) == Me.Read(u, 1, i) : Mu()}:
  match q e h:
    case True{} +e Tuple{_, +w}:
      %Uu.back(i) : {Me.Read(v, 1, _) == Me.Read(u, 1, _) : Mu()}
      %Equal.sym(U32, U32.from_nat(U32.to_nat(i)), Gr.U(U32.to_nat(i)), Nu.u32.from(U32.to_nat(i))) : {Me.Read(v, 1, _) == Me.Read(u, 1, _) : Mu()}
      Hd.word(n, v, u, U32.to_nat(i), K.lt.le(U32.to_nat(i), U32.to_nat(n), (%Na.lt.to(i, n) : S.Yes(_); e)), w)
    case False{} +e Tuple{+su, Tuple{+sv, _}}:
      +l = {K.lt.not(U32.to_nat(i), U32.to_nat(n), (%Na.lt.to(i, n) : {_ == False{} : Bool}; e)) : S.Yes(Nat.is_le(U32.to_nat(n), U32.to_nat(i)))}
      Equal.trans(Mu(), Me.Read(v, 1, i), None{}, Me.Read(u, 1, i), Wk.none.of(Mm.Buffers.at(v, 1), n, i, l, sv), Equal.sym(Mu(), Me.Read(u, 1, i), None{}, Wk.none.of(Mm.Buffers.at(u, 1), n, i, l, su)))

def flat(+i: U32, +n: U32, +v: Mm.Buffers, +u: Mm.Buffers, +h: Flat(n, v, u)) -> {Me.Read(v, 1, i) == Me.Read(u, 1, i) : Mu()}:
  flat.if(U32.is_lt(i, n), i, n, v, u, {==}, h)

def words(c: Nat, +i: Nat, +n: U32, +v: Mm.Buffers, +u: Mm.Buffers, +h: Flat(n, v, u)) -> S.Words.both(c, v, 1, i, u, 1, i):
  match c:
    case 0n:
      Unit{}
    case 1n++p:
      (flat(Gr.U(Nat.add(i, p)), n, v, u, h), words(p, i, n, v, u, h))

def spots(ks: List<&2, Gc.Spot>, +n: U32, +v: Mm.Buffers, +u: Mm.Buffers, +h: Flat(n, v, u)) -> Se.Spots.both(ks, v, u):
  match ks:
    case Nil{}:
      Unit{}
    case Con{Gc.Spot{+a, +k}, rest}:
      (words(Nat.double(k), Nat.double(a), n, v, u, h), spots(rest, n, v, u, h))

def flat.of(+v: Mm.Buffers, +u: Mm.Buffers, +e: {W.Size(u, 1) == W.Size(v, 1) : Mu()}, h: Q.Grows(v, u, 1)) -> Hp.Ex(U32, n => Flat(n, v, u)):
  match h:
    case Tuple{Tuple{+n, Tuple{+s, +w}}, _}:
      (n, (Equal.trans(Mu(), W.Size(u, 1), W.Size(v, 1), Some{n}, e, s), (s, w)))
