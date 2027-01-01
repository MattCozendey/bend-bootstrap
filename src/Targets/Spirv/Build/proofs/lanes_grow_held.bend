# What a lane sees when its memory only got longer
# ================================================
#
# The places of a lane, the shown cells and the notes are inside the memory that there was (N.Cells.real). So a memory that has all that it had, and more behind it, has the same words there. Kept says it; held is Se.Lane.held for
# a lane that is not the first one, and held.first for the first one when its memory is as long as before.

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
import ../../../../Shared/proofs/nat.bend as Na
import ./lanes_grow_walk.bend as Wk

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def Mu() -> Data:
  Maybe<&2, U32>

def Spots() -> Data:
  List<&2, Gc.Spot>

# The memory that there was
# -------------------------

def Same(+n: U32, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And({W.Size(v, 1) == Some{n} : Mu()}, S.Words.both(U32.to_nat(n), v, 1, 0n, u, 1, 0n))

def same(+v: Mm.Buffers, +u: Mm.Buffers, h: Q.Grows(v, u, 1)) -> Hp.Ex(U32, n => Same(n, v, u)):
  match h:
    case Tuple{x, _}:
      x

def word(+n: U32, +v: Mm.Buffers, +u: Mm.Buffers, +p: Nat, +lt: Gc.Le(1n+p, U32.to_nat(n)), h: Same(n, v, u)) -> {Me.Read(v, 1, Gr.U(p)) == Me.Read(u, 1, Gr.U(p)) : Mu()}:
  match h:
    case Tuple{_, w}:
      Bh.both.at(U32.to_nat(n), p, v, 1, 0n, u, K.le.lt(p, U32.to_nat(n), lt), w)

def words(c: Nat, +i: Nat, +n: U32, +v: Mm.Buffers, +u: Mm.Buffers, +h: Same(n, v, u), +le: Gc.Le(Nat.add(i, c), U32.to_nat(n))) -> S.Words.both(c, v, 1, i, u, 1, i):
  match c:
    case 0n:
      Unit{}
    case 1n++p:
      +l = {(%K.add.succ(i, p) : Gc.Le(_, U32.to_nat(n)); le) : Gc.Le(1n+Nat.add(i, p), U32.to_nat(n))}
      (word(n, v, u, Nat.add(i, p), l, h), words(p, i, n, v, u, h, K.le.trans(Nat.add(i, p), 1n+Nat.add(i, p), U32.to_nat(n), K.le.succ(Nat.add(i, p), Nat.add(i, p), K.le.refl(Nat.add(i, p))), l)))

def spot.le(+a: Nat, +k: Nat, +n: U32, +le: Gc.Le(Nat.add(k, a), U32.to_nat(U32.shrn(n, 1n)))) -> Gc.Le(Nat.add(Nat.double(a), Nat.double(k)), U32.to_nat(n)):
  +h = {U32.to_nat(U32.shrn(n, 1n)) : Nat}
  %L.double.add(a, k) : Gc.Le(_, U32.to_nat(n))
  %K.add.comm(k, a) : Gc.Le(Nat.double(_), U32.to_nat(n))
  K.le.trans(Nat.double(Nat.add(k, a)), Nat.double(h), U32.to_nat(n), K.double.le(Nat.add(k, a), h, le), Rh.shr.le(n))

def spots(ks: Spots(), +n: U32, +v: Mm.Buffers, +u: Mm.Buffers, +h: Same(n, v, u), w: Ap.Within(ks, 0n, U32.to_nat(U32.shrn(n, 1n)))) -> Se.Spots.both(ks, v, u):
  match ks w:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +k}, rest} Tuple{Tuple{_, +le}, more}:
      (words(Nat.double(k), Nat.double(a), n, v, u, h, spot.le(a, k, n, le)), spots(rest, n, v, u, h, more))

# The places of a lane
# --------------------

# what the lane looks at in the memory
def Kept(+y: Rt.Layout, +ks: Spots(), +p: S.Space, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And(Se.Spots.both(Con{Se.Bottom(), ks}, v, u), Se.Spots.both(S.Space.spans(y, p), v, u))

def both.trans(n: Nat, +i: Nat, +t: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, a: S.Words.both(n, t, 1, i, v, 1, i), b: S.Words.both(n, v, 1, i, u, 1, i)) -> S.Words.both(n, t, 1, i, u, 1, i):
  match n a b:
    case 0n _ _:
      Unit{}
    case 1n++p Tuple{x, xs} Tuple{y, ys}:
      (Equal.trans(Mu(), Me.Read(t, 1, Gr.U(Nat.add(i, p))), Me.Read(v, 1, Gr.U(Nat.add(i, p))), Me.Read(u, 1, Gr.U(Nat.add(i, p))), x, y), both.trans(p, i, t, v, u, xs, ys))

def spots.trans(ks: Spots(), +t: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, a: Se.Spots.both(ks, t, v), b: Se.Spots.both(ks, v, u)) -> Se.Spots.both(ks, t, u):
  match ks a b:
    case Nil{} _ _:
      Unit{}
    case Con{Gc.Spot{+a0, +k}, rest} Tuple{x, xs} Tuple{y, ys}:
      (both.trans(Nat.double(k), Nat.double(a0), t, v, u, x, y), spots.trans(rest, t, v, u, xs, ys))

def pos(n: Nat, h: {Nat.is_eq(n, 0n) == False{} : Bool}) -> Gc.Le(1n, n):
  match n h:
    case 0n h:
      K.ft(Gc.Le(1n, 0n), h)
    case 1n++p _:
      K.le.of_zero(p)

def one.page(+p: U32, +lt: S.Yes(U32.is_lt(p, 65536)), +ne: {U32.is_eq(p, 0) == False{} : Bool}) -> Gc.Le(8n, U32.to_nat(U32.mul(p, 16384))):
  +l1 = {(%Equal.sym(Bool, U32.is_le(1, p), Nat.is_le(1n, U32.to_nat(p)), Na.le.to(1, p)) : S.Yes(_); pos(U32.to_nat(p), (%Na.eq.to(p, 0) : {_ == False{} : Bool}; ne))) : S.Yes(U32.is_le(1, p))}
  K.le.trans(8n, U32.to_nat(16384), U32.to_nat(U32.mul(p, 16384)), {==}, (%Na.le.to(16384, U32.mul(p, 16384)) : S.Yes(_); Fh.pages.le(1, p, {==}, lt, l1)))

def page.if(q: Bool, +p: U32, +v: Mm.Buffers, +i: U32, +x: U32, +lt: S.Yes(U32.is_lt(p, 65536)), +e: {U32.is_eq(p, 0) == q : Bool}, +s: {W.Size(v, 1) == Some{U32.mul(p, 16384)} : Mu()}, +r: {Me.Read(v, 1, i) == Some{x} : Mu()}) -> Gc.Le(8n, U32.to_nat(U32.mul(p, 16384))):
  match q e:
    case False{} +e:
      one.page(p, lt, e)
    case True{} +e:
      K.none.some(U32, Gc.Le(8n, U32.to_nat(U32.mul(p, 16384))), x, Equal.trans(Mu(), None{}, Me.Read(v, 1, i), Some{x},
        Equal.sym(Mu(), Me.Read(v, 1, i), None{}, Wk.none.of(Mm.Buffers.at(v, 1), 0, i, K.le.of_zero(U32.to_nat(i)), (%No.eq.of(p, 0, e) : {W.Size(v, 1) == Some{U32.mul(_, 16384)} : Mu()}; s))), r))

# a memory with a word has a page
def bottom(+n: U32, +v: Mm.Buffers, +i: U32, +x: U32, +s: {W.Size(v, 1) == Some{n} : Mu()}, +r: {Me.Read(v, 1, i) == Some{x} : Mu()}, h: H.Whole(v, 1)) -> Gc.Le(8n, U32.to_nat(n)):
  match h:
    case Tuple{+m, Tuple{+sm, Tuple{+lt, +e}}}:
      +q = {K.some.inj(U32, m, n, Equal.trans(Mu(), Some{m}, W.Size(v, 1), Some{n}, Equal.sym(Mu(), W.Size(v, 1), Some{m}, sm), s)) : {m == n : U32}}
      %q : Gc.Le(8n, U32.to_nat(_))
      %e : Gc.Le(8n, U32.to_nat(_))
      page.if(U32.is_eq(U32.div(m, 16384), 0), U32.div(m, 16384), v, i, x, lt, {==}, (%Equal.sym(U32, U32.mul(U32.div(m, 16384), 16384), m, e) : {W.Size(v, 1) == Some{_} : Mu()}; sm), r)

# From the state
# --------------

def same.n(+n: U32, +v: Mm.Buffers, +u: Mm.Buffers, +s: {W.Size(v, 1) == Some{n} : Mu()}, h: Hp.Ex(U32, k => Same(k, v, u))) -> Same(n, v, u):
  match h:
    case Tuple{+k, Tuple{+e, +w}}:
      (s, (%K.some.inj(U32, k, n, Equal.trans(Mu(), Some{k}, W.Size(v, 1), Some{n}, Equal.sym(Mu(), W.Size(v, 1), Some{k}, e), s)) : S.Words.both(U32.to_nat(_), v, 1, 0n, u, 1, 0n); w))

def shown.more(+ks: Spots(), +shown: Spots(), +rest: Spots(), +e: Nat, m: Hp.Spots.more(ks, shown), h: Ap.Within(List.append(&2, Gc.Spot, shown, rest), 0n, e)) -> Ap.Within(ks, 0n, e):
  match m:
    case Tuple{+js, +eq}:
      K.p2.snd(Ap.Within(js, 0n, e), Ap.Within(ks, 0n, e), Ll.within.app(js, ks, 0n, e, (%eq : Ap.Within(_, 0n, e); K.p2.fst(Ap.Within(shown, 0n, e), Ap.Within(rest, 0n, e), Ll.within.app(shown, rest, 0n, e, h)))))

# the ends of the places that the state has
def Ends(+y: Rt.Layout, cs: S.Cells, +n: U32) -> Data:
  match cs:
    case S.Cells{_, +shown, +notes, +ss}:
      Ap.Within(List.append(&2, Gc.Spot, shown, List.append(&2, Gc.Spot, notes, S.Spaces.spans(ss, y))), 0n, U32.to_nat(U32.shrn(n, 1n)))

def ends(+y: Rt.Layout, +v: Mm.Buffers, cs: S.Cells, h: N.Cells.real(y, v, cs)) -> Hp.Ex(U32, n => Gc.And({W.Size(v, 1) == Some{n} : Mu()}, Ends(y, cs, n))):
  match cs h:
    case S.Cells{_, _, _, _} Tuple{_, x}:
      x

def ends.shown(+y: Rt.Layout, cs: S.Cells, +n: U32, +ks: Spots(), m: Hp.Spots.more(ks, Se.Cells.shown(cs)), h: Ends(y, cs, n)) -> Ap.Within(ks, 0n, U32.to_nat(U32.shrn(n, 1n))):
  match cs m h:
    case S.Cells{_, +shown, +notes, +ss} m h:
      shown.more(ks, shown, List.append(&2, Gc.Spot, notes, S.Spaces.spans(ss, y)), U32.to_nat(U32.shrn(n, 1n)), m, h)

def ends.rest(+y: Rt.Layout, cs: S.Cells, +n: U32, h: Ends(y, cs, n)) -> Gc.And(Ap.Within(N.Cells.notes(cs), 0n, U32.to_nat(U32.shrn(n, 1n))), Ap.Within(S.Spaces.spans(N.Cells.lanes(cs), y), 0n, U32.to_nat(U32.shrn(n, 1n)))):
  match cs h:
    case S.Cells{_, +shown, +notes, +ss} h:
      +e = {U32.to_nat(U32.shrn(n, 1n)) : Nat}
      +r = {List.append(&2, Gc.Spot, notes, S.Spaces.spans(ss, y)) : Spots()}
      Ll.within.app(notes, S.Spaces.spans(ss, y), 0n, e, K.p2.snd(Ap.Within(shown, 0n, e), Ap.Within(r, 0n, e), Ll.within.app(shown, r, 0n, e, h)))

def kept.of(+y: Rt.Layout, +cs: S.Cells, +ks: Spots(), +l: Nat, +p: S.Space, +v: Mm.Buffers, +u: Mm.Buffers, +i: U32, +x: U32, +g: Q.Grows(v, u, 1), +hw: H.Whole(v, 1), +m: Hp.Spots.more(ks, Se.Cells.shown(cs)), +of: Ap.Of(N.Cells.lanes(cs), l, p), +r: {Me.Read(v, 1, i) == Some{x} : Mu()}, h: Hp.Ex(U32, n => Gc.And({W.Size(v, 1) == Some{n} : Mu()}, Ends(y, cs, n)))) -> Kept(y, ks, p, v, u):
  match h:
    case Tuple{+n, Tuple{+s, +e}}:
      +w = {same.n(n, v, u, s, same(v, u, g)) : Same(n, v, u)}
      ((words(4n, 4n, n, v, u, w, bottom(n, v, i, x, s, r, hw)), spots(ks, n, v, u, w, ends.shown(y, cs, n, ks, m, e))),
        spots(S.Space.spans(y, p), n, v, u, w, Lf.within.of(N.Cells.lanes(cs), y, l, p, U32.to_nat(U32.shrn(n, 1n)), of, K.p2.snd(Ap.Within(N.Cells.notes(cs), 0n, U32.to_nat(U32.shrn(n, 1n))), Ap.Within(S.Spaces.spans(N.Cells.lanes(cs), y), 0n, U32.to_nat(U32.shrn(n, 1n))), ends.rest(y, cs, n, e)))))

# LEMMA
def kept(+y: Rt.Layout, +cs: S.Cells, +ks: Spots(), +l: Nat, +p: S.Space, +v: Mm.Buffers, +u: Mm.Buffers, +i: U32, +x: U32, +g: Q.Grows(v, u, 1), +hw: H.Whole(v, 1), +m: Hp.Spots.more(ks, Se.Cells.shown(cs)), +of: Ap.Of(N.Cells.lanes(cs), l, p), +r: {Me.Read(v, 1, i) == Some{x} : Mu()}, +h: N.Cells.real(y, v, cs)) -> Kept(y, ks, p, v, u):
  kept.of(y, cs, ks, l, p, v, u, i, x, g, hw, m, of, r, ends(y, v, cs, h))

# The word of a collection
# ------------------------

def cap(l: Nat, +b: Bool, +r: Q.Host, +two: Nat, +p: S.Space, +v: Mm.Buffers, +u: Mm.Buffers, +s: Q.Sim(b, r, two, v, u), h: Se.Cap.now(l, p, v, two)) -> Se.Cap.now(l, p, u, two):
  match l h:
    case 0n Tuple{+m, Tuple{a, c}}:
      (m, (Q.link(b, r, two, v, u, 49n, m, s, {==}, {==}, a), Q.read(v, u, Se.Cap.at(p), U32.from_nat(Se.Cap.of(m)), Q.memory(b, r, two, v, u, s), c)))
    case 1n+_ c:
      Q.read(v, u, Se.Cap.at(p), 0, Q.memory(b, r, two, v, u, s), c)

def cap.some(l: Nat, +two: Nat, +p: S.Space, +v: Mm.Buffers, h: Se.Cap.now(l, p, v, two)) -> Hp.Ex(U32, x => {Me.Read(v, 1, Se.Cap.at(p)) == Some{x} : Mu()}):
  match l h:
    case 0n Tuple{+m, Tuple{_, c}}:
      (U32.from_nat(Se.Cap.of(m)), c)
    case 1n+_ c:
      (0, c)

# A lane that is not the first one
# --------------------------------

def kept.cap(+y: Rt.Layout, +cs: S.Cells, +ks: Spots(), +l: Nat, +p: S.Space, +v: Mm.Buffers, +u: Mm.Buffers, +g: Q.Grows(v, u, 1), +hw: H.Whole(v, 1), +m: Hp.Spots.more(ks, Se.Cells.shown(cs)), +of: Ap.Of(N.Cells.lanes(cs), l, p), +h: N.Cells.real(y, v, cs), c: Hp.Ex(U32, x => {Me.Read(v, 1, Se.Cap.at(p)) == Some{x} : Mu()})) -> Kept(y, ks, p, v, u):
  match c:
    case Tuple{+x, +r}:
      kept(y, cs, ks, l, p, v, u, Se.Cap.at(p), x, g, hw, m, of, r, h)

def held.of(+j: Nat, +y: Rt.Layout, +ks: Spots(), +cs: S.Cells, +p: S.Space, +m: List<&2, Nt.Wd>, +r: Q.Host, +two: Nat, +t: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +s: Q.Sim(False{}, r, two, v, u), k: Kept(y, ks, p, v, u), sh: Q.Shared.same(u, v), h: Se.Lane.held(1n+j, y, ks, cs, p, m, t, v, two)) -> Se.Lane.held(1n+j, y, ks, cs, p, m, t, u, two):
  match k sh h:
    case Tuple{k1, k2} Tuple{_, Tuple{_, +e3}} Tuple{Tuple{a, c}, Tuple{b1, Tuple{b2, Tuple{_, Tuple{+b3, z}}}}}:
      ((a, cap(1n+j, False{}, r, two, p, v, u, s, c)), (spots.trans(Con{Se.Bottom(), ks}, t, v, u, b1, k1), (spots.trans(S.Space.spans(y, p), t, v, u, b2, k2), (Unit{}, (L.buffer(t, v, u, 3, e3, b3), L.machine(Nat.sub(Sl.Slice.links(two), 16n), r, two, t, v, u, s, L.rest(two), z))))))

def more.in(+l: Nat, +y: Rt.Layout, +ks: Spots(), +cs: S.Cells, +p: S.Space, +m: List<&2, Nt.Wd>, +two: Nat, +t: Mm.Buffers, +v: Mm.Buffers, h: Se.Lane.held(l, y, ks, cs, p, m, t, v, two)) -> Gc.And(Hp.Spots.more(ks, Se.Cells.shown(cs)), Hp.Ex(U32, x => {Me.Read(v, 1, Se.Cap.at(p)) == Some{x} : Mu()})):
  match h:
    case Tuple{Tuple{Tuple{a, _}, c}, _}:
      (a, cap.some(l, two, p, v, c))

# what the state says of the places, and that the memory is whole
def Real(+y: Rt.Layout, +cs: S.Cells, +l: Nat, +p: S.Space, +v: Mm.Buffers) -> Data:
  Gc.And(H.Whole(v, 1), Gc.And(Ap.Of(N.Cells.lanes(cs), l, p), N.Cells.real(y, v, cs)))

def kept.real(+y: Rt.Layout, +cs: S.Cells, +ks: Spots(), +l: Nat, +p: S.Space, +v: Mm.Buffers, +u: Mm.Buffers, +g: Q.Grows(v, u, 1), z: Real(y, cs, l, p, v), q: Gc.And(Hp.Spots.more(ks, Se.Cells.shown(cs)), Hp.Ex(U32, x => {Me.Read(v, 1, Se.Cap.at(p)) == Some{x} : Mu()}))) -> Kept(y, ks, p, v, u):
  match z q:
    case Tuple{+hw, Tuple{+of, +h}} Tuple{+m, +c}:
      kept.cap(y, cs, ks, l, p, v, u, g, hw, m, of, h, c)

# LEMMA
def held(+j: Nat, +y: Rt.Layout, +ks: Spots(), +cs: S.Cells, +p: S.Space, +m: List<&2, Nt.Wd>, +r: Q.Host, +two: Nat, +t: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +s: Q.Sim(False{}, r, two, v, u), +z: Real(y, cs, 1n+j, p, v), +h: Se.Lane.held(1n+j, y, ks, cs, p, m, t, v, two)) -> Se.Lane.held(1n+j, y, ks, cs, p, m, t, u, two):
  held.of(j, y, ks, cs, p, m, r, two, t, v, u, s, kept.real(y, cs, ks, 1n+j, p, v, u, Q.memory(False{}, r, two, v, u, s), z, more.in(1n+j, y, ks, cs, p, m, two, t, v, h)), Q.shared(False{}, r, two, v, u, s), h)
