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
import ./lanes_grow_step.bend as Sp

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

# What the lane sees
# ------------------

def Still(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And(Hp.Ex(U32, n => Flat(n, v, u)), Gc.And(Gc.And(Sc.Buffer.same(v, u, 2), Sc.Buffer.same(v, u, 3)), S.Words.both(Nat.sub(Sl.Slice.links(two), 16n), v, 0, 16n, u, 0, 16n)))

def high(n: Nat, +x: H.Act, +t: Nat, +two: Nat, +v: Mm.Buffers, +fn: S.Yes(Nu.fits(Nm.n32(), Nat.add(16n, n))), +f: H.Fine(v, x), +h: Stay(x, two, v)) -> S.Words.both(n, v, 0, 16n, Gh.Up(x, t, v), 0, 16n):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      +fp = {Nu.fits.le(Nm.n32(), Nat.add(16n, p), Nat.add(16n, 1n+p), K.le.mono(16n, p, 1n+p, K.le.succ(p, p, K.le.refl(p))), fn) : S.Yes(Nu.fits(Nm.n32(), Nat.add(16n, p)))}
      (Equal.sym(Mu(), Me.Read(Gh.Up(x, t, v), 0, Gr.U(Nat.add(16n, p))), Me.Read(v, 0, Gr.U(Nat.add(16n, p))), word(x, t, two, v, Gr.U(Nat.add(16n, p)), Sp.far(Nat.add(16n, p), fp, K.le.add(16n, p)), f, h)), high(p, x, t, two, v, fp, f, h))

def still.of(+x: H.Act, +t: Nat, +two: Nat, +v: Mm.Buffers, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +f: H.Fine(v, x), +h: Stay(x, two, v), sh: Q.Shared.same(Gh.Up(x, t, v), v)) -> Still(two, v, Gh.Up(x, t, v)):
  match sh:
    case Tuple{+g, Tuple{_, +e3}}:
      (flat.of(v, Gh.Up(x, t, v), size(x, t, two, v, f, h), g), ((Equal.sym(MB(), Mm.Buffers.at(Gh.Up(x, t, v), 2), Mm.Buffers.at(v, 2), arrays(x, t, two, v, h)), L.back(v, Gh.Up(x, t, v), 3, e3)), high(Nat.sub(Sl.Slice.links(two), 16n), x, t, two, v, Sp.links.fit(two, fs), f, h)))

# the answer changed nothing
def Is.stay(r: Q.Host) -> Data:
  match r:
    case Q.Host{_, _, _, Q.Reply.stay{}}:
      Unit
    case _:
      Empty

def still.to(r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, k: Is.stay(r), +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), e: {u == Q.To(r, v) : Mm.Buffers}, h: Q.Base(r, two, v), sh: Q.Shared.same(u, v)) -> Still(two, v, u):
  match r k e h:
    case Q.Host{_, +x, +t, Q.Reply.stay{}} _ +e Tuple{+f, Tuple{_, +y}}:
      %Equal.sym(Mm.Buffers, u, Gh.Up(x, t, v), e) : Still(two, v, _)
      still.of(x, t, two, v, fs, f, y, (%e : Q.Shared.same(_, v); sh))
    case Q.Host{_, _, _, Q.Reply.said{}} k _ _:
      Empty.absurd(Still(two, v, u), k)
    case Q.Host{_, _, _, Q.Reply.more{}} k _ _:
      Empty.absurd(Still(two, v, u), k)

# LEMMA
def still(+r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, k: Is.stay(r), +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), s: Q.Sim(True{}, r, two, v, u)) -> Still(two, v, u):
  match s:
    case Tuple{_, Tuple{Tuple{e, b}, sh}}:
      still.to(r, two, v, u, k, fs, e, b, sh)

def control.trans(n: Nat, +t: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, a: S.Words.both(n, t, 0, 16n, v, 0, 16n), b: S.Words.both(n, v, 0, 16n, u, 0, 16n)) -> S.Words.both(n, t, 0, 16n, u, 0, 16n):
  match n a b:
    case 0n _ _:
      Unit{}
    case 1n++p Tuple{x, xs} Tuple{y, ys}:
      (Equal.trans(Mu(), Me.Read(t, 0, Gr.U(Nat.add(16n, p))), Me.Read(v, 0, Gr.U(Nat.add(16n, p))), Me.Read(u, 0, Gr.U(Nat.add(16n, p))), x, y), control.trans(p, t, v, u, xs, ys))

def size.flat(+n: U32, +k: U32, +v: Mm.Buffers, +u: Mm.Buffers, +s: {W.Size(v, 1) == Some{k} : Mu()}, h: Flat(n, v, u)) -> {W.Size(u, 1) == Some{k} : Mu()}:
  match h:
    case Tuple{+su, Tuple{+sv, _}}:
      Equal.trans(Mu(), W.Size(u, 1), Some{n}, Some{k}, su, Equal.trans(Mu(), Some{n}, W.Size(v, 1), Some{k}, Equal.sym(Mu(), W.Size(v, 1), Some{n}, sv), s))

def rest.of(+n: U32, +p: S.Space, +t: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +h: Flat(n, v, u), +e2: Sc.Buffer.same(v, u, 2), a: Se.Rest.both(0n, p, t, v)) -> Se.Rest.both(0n, p, t, u):
  match p a:
    case S.Space{_, _, _, +old, _, _} Tuple{w, Tuple{+c, Tuple{+k, Tuple{s1, Tuple{+s2, +ws}}}}}:
      (Hd.both.trans(4n, 0n, t, v, u, w, words(4n, 0n, n, v, u, h)), (Equal.trans(MB(), Mm.Buffers.at(t, 2), Mm.Buffers.at(v, 2), Mm.Buffers.at(u, 2), c, e2), (k, (s1, (size.flat(n, k, v, u, s2, h), Hd.both.trans(Nat.sub(U32.to_nat(k), Nat.double(old)), Nat.double(old), t, v, u, ws, words(Nat.sub(U32.to_nat(k), Nat.double(old)), Nat.double(old), n, v, u, h)))))))

def held.of(+y: Rt.Layout, +ks: List<&2, Gc.Spot>, +cs: S.Cells, +p: S.Space, +m: List<&2, Nt.Wd>, +r: Q.Host, +two: Nat, +t: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +s: Q.Sim(True{}, r, two, v, u), q: Still(two, v, u), h: Se.Lane.held(0n, y, ks, cs, p, m, t, v, two)) -> Se.Lane.held(0n, y, ks, cs, p, m, t, u, two):
  match q h:
    case Tuple{Tuple{+n, +f}, Tuple{Tuple{+e2, +e3}, +w}} Tuple{Tuple{a, c}, Tuple{b1, Tuple{b2, Tuple{b4, Tuple{+b3, z}}}}}:
      ((a, Hd.cap(0n, True{}, r, two, p, v, u, s, c)), (Hd.spots.trans(Con{Se.Bottom(), ks}, t, v, u, b1, spots(Con{Se.Bottom(), ks}, n, v, u, f)), (Hd.spots.trans(S.Space.spans(y, p), t, v, u, b2, spots(S.Space.spans(y, p), n, v, u, f)), (rest.of(n, p, t, v, u, f, e2, b4),
        (Equal.trans(MB(), Mm.Buffers.at(t, 3), Mm.Buffers.at(v, 3), Mm.Buffers.at(u, 3), b3, e3), control.trans(Nat.sub(Sl.Slice.links(two), 16n), t, v, u, z, w))))))

# LEMMA
def held(+y: Rt.Layout, +ks: List<&2, Gc.Spot>, +cs: S.Cells, +p: S.Space, +m: List<&2, Nt.Wd>, +r: Q.Host, +two: Nat, +t: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, k: Is.stay(r), +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +s: Q.Sim(True{}, r, two, v, u), h: Se.Lane.held(0n, y, ks, cs, p, m, t, v, two)) -> Se.Lane.held(0n, y, ks, cs, p, m, t, u, two):
  held.of(y, ks, cs, p, m, r, two, t, v, u, s, still(r, two, v, u, k, fs, s), h)

def loads.of(+m: List<&2, Nt.Wd>, +two: Nat, +t: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, q: Still(two, v, u), h: N.Loads.same(m, t, v, two)) -> N.Loads.same(m, t, u, two):
  match q h:
    case Tuple{Tuple{+n, +f}, Tuple{Tuple{+e2, +e3}, +w}} Tuple{a, Tuple{+b, Tuple{+c, d}}}:
      +k = {Nat.double(List.length(&2, Nt.Wd, m)) : Nat}
      (Hd.both.trans(k, 0n, t, v, u, a, words(k, 0n, n, v, u, f)), (Equal.trans(MB(), Mm.Buffers.at(t, 2), Mm.Buffers.at(v, 2), Mm.Buffers.at(u, 2), b, e2), (Equal.trans(MB(), Mm.Buffers.at(t, 3), Mm.Buffers.at(v, 3), Mm.Buffers.at(u, 3), c, e3), control.trans(Nat.sub(Sl.Slice.links(two), 16n), t, v, u, d, w))))

# LEMMA: on the way back
def loads.same(+m: List<&2, Nt.Wd>, +r: Q.Host, +two: Nat, +t: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, k: Is.stay(r), +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +s: Q.Sim(True{}, r, two, v, u), h: N.Loads.same(m, t, v, two)) -> N.Loads.same(m, t, u, two):
  loads.of(m, two, t, v, u, still(r, two, v, u, k, fs, s), h)
