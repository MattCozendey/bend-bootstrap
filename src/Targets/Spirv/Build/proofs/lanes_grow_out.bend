# The first lane after an answer, with its walk
# =============================================
#
# Out: the walk stands at g now, and t2 is g with the notes of the lane. The clauses on w, t and v of N.Lane.goes are again those on g, t2 and u, and the walk may go from w to g. ./lanes_grow_step.bend proves it on the words; here it is
# said with the places of the lane.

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
import ./lanes_grow_stay.bend as St

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def Mu() -> Data:
  Maybe<&2, U32>

def Spots() -> Data:
  List<&2, Gc.Spot>

# the first word of the old space
def Old(p: S.Space) -> Nat:
  match p:
    case S.Space{_, _, _, old, _, _}:
      Nat.double(old)

def Out.at(+ps: O.Ps(), +y: Rt.Layout, +ks: Spots(), +p: S.Space, +two: Nat, +w: Mm.Buffers, +u: Mm.Buffers, +la: Bool, +next: Bool, +g: Mm.Buffers, +t2: Mm.Buffers) -> Data:
  Gc.And(Sp.Ahead(two, w, g, la, next), Gc.And(Gc.And(N.Status.first(two, g, u), N.Unread(next, g, u)), Gc.And({O.Puts(ps, g) == Some{t2} : O.Ms()}, Gc.And(Se.Lane.view(0n, y, ks, p, t2, u, two), N.Scan.same(t2, u, two)))))

def Out(+ps: O.Ps(), +y: Rt.Layout, +ks: Spots(), +p: S.Space, +two: Nat, +w: Mm.Buffers, +u: Mm.Buffers, +la: Bool, +next: Bool) -> Data:
  Hp.Ex(Mm.Buffers, g => Hp.Ex(Mm.Buffers, t2 => Out.at(ps, y, ks, p, two, w, u, la, next, g, t2)))

# From the clauses of the lane, and back
# --------------------------------------

def bond(+ps: O.Ps(), +y: Rt.Layout, +ks: Spots(), p: S.Space, +two: Nat, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, o: Gh.Ones(ps), e: {O.Puts(ps, w) == Some{t} : O.Ms()}, h: Se.Lane.view(0n, y, ks, p, t, v, two), sc: N.Scan.same(t, v, two)) -> Bo.Bond(ps, Old(p), two, w, t, v):
  match p h:
    case S.Space{_, _, _, +old, _, _} Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{a, r}}, Tuple{b, z}}}}:
      ((o, e), ((a, r), ((b, z), sc)))

def rest(p: S.Space, +t2: Mm.Buffers, +u: Mm.Buffers, a: S.Words.both(4n, t2, 1, 0n, u, 1, 0n), b: Sc.Buffer.same(t2, u, 2), c: Hp.Ex(U32, n => Gc.And({W.Size(t2, 1) == Some{n} : Mu()}, Gc.And({W.Size(u, 1) == Some{n} : Mu()}, S.Words.both(Nat.sub(U32.to_nat(n), Old(p)), t2, 1, Old(p), u, 1, Old(p)))))) -> Se.Rest.both(0n, p, t2, u):
  match p c:
    case S.Space{_, _, _, _, _, _} c:
      (a, (b, c))

def four(+y: Rt.Layout, +ks: Spots(), p: S.Space, +two: Nat, +t: Mm.Buffers, +v: Mm.Buffers, h: Se.Lane.view(0n, y, ks, p, t, v, two)) -> S.Words.both(4n, t, 1, 0n, v, 1, 0n):
  match p h:
    case S.Space{_, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{Tuple{x, _}, _}}}:
      x

def view(+ps: O.Ps(), +y: Rt.Layout, +ks: Spots(), +p: S.Space, +two: Nat, +x: H.Act, +tt: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +t: Mm.Buffers, +v: Mm.Buffers, +t2: Mm.Buffers, +gr: Q.Grows(v, Gh.Up(x, tt, v), 1), +m: Wk.Mem(ps, x, tt, w, d, e, Gh.Up(x, tt, v), t, t2), +f: S.Words.both(4n, t, 1, 0n, v, 1, 0n), b: Bo.Bond(ps, Old(p), two, Gh.Ghost(x, tt, w, d, e), t2, Gh.Up(x, tt, v)), h: Se.Lane.view(0n, y, ks, p, t, v, two)) -> Gc.And(Se.Lane.view(0n, y, ks, p, t2, Gh.Up(x, tt, v), two), N.Scan.same(t2, Gh.Up(x, tt, v), two)):
  match b h:
    case Tuple{_, Tuple{Tuple{b2, r}, Tuple{Tuple{b3, z}, sc}}} Tuple{a1, Tuple{a2, _}}:
      +u = {Gh.Up(x, tt, v) : Mm.Buffers}
      ((Wk.spots(Con{Se.Bottom(), ks}, ps, x, tt, w, d, e, v, u, t, t2, m, gr, a1), (Wk.spots(S.Space.spans(y, p), ps, x, tt, w, d, e, v, u, t, t2, m, gr, a2), (rest(p, t2, u, Wk.words(4n, 0n, ps, x, tt, w, d, e, v, u, t, t2, m, gr, f), b2, r), (b3, z)))), sc)

def out.join(+ps: O.Ps(), +y: Rt.Layout, +ks: Spots(), +p: S.Space, +two: Nat, +w: Mm.Buffers, +u: Mm.Buffers, +la: Bool, +next: Bool, +g: Mm.Buffers, +t2: Mm.Buffers, a: Sp.Ahead(two, w, g, la, next), s: Gc.And(N.Status.first(two, g, u), N.Unread(next, g, u)), q: {O.Puts(ps, g) == Some{t2} : O.Ms()}, v: Gc.And(Se.Lane.view(0n, y, ks, p, t2, u, two), N.Scan.same(t2, u, two))) -> Out(ps, y, ks, p, two, w, u, la, next):
  (g, (t2, (a, (s, (q, v)))))

def puts(+ps: O.Ps(), +old: Nat, +two: Nat, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, b: Bo.Bond(ps, old, two, w, t, v)) -> {O.Puts(ps, w) == Some{t} : O.Ms()}:
  match b:
    case Tuple{Tuple{_, e}, _}:
      e

def out.of(+ps: O.Ps(), +y: Rt.Layout, +ks: Spots(), +p: S.Space, +two: Nat, +x: H.Act, +tt: Nat, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +la: Bool, +next: Bool, +gr: Q.Grows(v, Gh.Up(x, tt, v), 1), +h: Se.Lane.view(0n, y, ks, p, t, v, two), c: Sp.Went(ps, Old(p), two, x, tt, w, t, v, la, next)) -> Out(ps, y, ks, p, two, w, Gh.Up(x, tt, v), la, next):
  match c:
    case Tuple{+d, Tuple{+e, Tuple{+t2, Tuple{a, Tuple{s, Tuple{+m, +b}}}}}}:
      out.join(ps, y, ks, p, two, w, Gh.Up(x, tt, v), la, next, Gh.Ghost(x, tt, w, d, e), t2, a, s, puts(ps, Old(p), two, Gh.Ghost(x, tt, w, d, e), t2, Gh.Up(x, tt, v), b), view(ps, y, ks, p, two, x, tt, w, d, e, t, v, t2, gr, m, four(y, ks, p, two, t, v, h), b, h))

# Both questions
# --------------

# what is known of the walk before the answer
def In(+ps: O.Ps(), +y: Rt.Layout, +ks: Spots(), +p: S.Space, +two: Nat, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +la: Bool) -> Data:
  Gc.And(Gc.And(S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), Gc.And(N.Status.first(two, w, v), N.Unread(la, w, v))), Gc.And(Gc.And(Gh.Ones(ps), {O.Puts(ps, w) == Some{t} : O.Ms()}), Gc.And(Se.Lane.view(0n, y, ks, p, t, v, two), N.Scan.same(t, v, two))))

def said.at(+ps: O.Ps(), +old: Nat, +two: Nat, +a: U32, +k: U32, +tt: Nat, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +la: Bool, +pa: H.Place(a), +v0: S.Control.is(v, 0, 4), +v5: S.Control.is(v, 5, 0), +s5: Bo.Same5(w, v), +gr: Q.Grows(v, Gh.Up(H.Act.more{a, k}, tt, v), 1), +z: Sp.Here(ps, old, two, k, w, t, v), +f: H.Fine(v, H.Act.more{a, k}), +v3: S.Control.is(v, 3, a), +as: S.Link.is(v, two, G.At.asks(), a), +m: N.Pages.more(v, a, k),
  c: Hp.Ex(Mm.Buffer, d => Hp.Ex(Mm.Buffer, e => Bo.Two(w, Gh.Up(H.Act.more{a, k}, tt, v), d, e)))) -> Sp.Went(ps, old, two, H.Act.more{a, k}, tt, w, t, v, la, True{}):
  match c:
    case Tuple{+d, Tuple{+e, +q}}:
      Sp.said.of(a, ps, old, two, k, tt, w, d, e, v, t, la, pa, v0, v5, s5, gr, z, ((f, q), ((v3, as), m)))

def more.at(+ps: O.Ps(), +old: Nat, +two: Nat, +k: U32, +tt: Nat, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +gr: Q.Grows(v, Gh.Up(H.Act.more{1, k}, tt, v), 1), +z: Sp.Here(ps, old, two, k, w, t, v), +f: H.Fine(v, H.Act.more{1, k}), +as: S.Link.is(v, two, G.At.asks(), 0), +w0: S.Control.is(w, 0, 0), +pg: Hp.Ex(U32, p => Gc.And(N.Pages.are(v, 1, p), S.Yes(U32.is_lt(p, k)))), c: Hp.Ex(Mm.Buffer, d => Hp.Ex(Mm.Buffer, e => Bo.Two(w, Gh.Up(H.Act.more{1, k}, tt, v), d, e)))) -> Sp.Went(ps, old, two, H.Act.more{1, k}, tt, w, t, v, False{}, False{}):
  match c:
    case Tuple{+d, Tuple{+e, +q}}:
      Sp.more.of(ps, old, two, k, tt, w, d, e, v, t, f, as, w0, gr, z, q, pg)

def place(+a: U32, +k: U32, +v: Mm.Buffers, f: H.Fine(v, H.Act.more{a, k})) -> H.Place(a):
  match f:
    case Tuple{x, _}:
      x

# LEMMA: the program asked
def said(+ps: O.Ps(), +y: Rt.Layout, +ks: Spots(), +p: S.Space, +two: Nat, +a: U32, +k: U32, +tt: Nat, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +la: Bool, +gr: Q.Grows(v, Gh.Up(H.Act.more{a, k}, tt, v), 1), +f: H.Fine(v, H.Act.more{a, k}), hw: Gc.And(H.Whole(v, 1), H.Whole(v, 2)), q: Q.Facts(Q.Reply.said{}, H.Act.more{a, k}, two, v), h: In(ps, y, ks, p, two, w, t, v, la)) -> Out(ps, y, ks, p, two, w, Gh.Up(H.Act.more{a, k}, tt, v), la, True{}):
  match hw q h:
    case Tuple{+h1, +h2} Tuple{+v0, Tuple{+v3, Tuple{+v5, Tuple{+as, Tuple{+lk, +m}}}}} Tuple{Tuple{+fs, Tuple{+st, _}}, Tuple{Tuple{+o, +e}, Tuple{+vw, +sc}}}:
      +b = {bond(ps, y, ks, p, two, w, t, v, o, e, vw, sc) : Bo.Bond(ps, Old(p), two, w, t, v)}
      +pa = {place(a, k, v, f) : H.Place(a)}
      out.of(ps, y, ks, p, two, H.Act.more{a, k}, tt, w, t, v, la, True{}, gr, vw, said.at(ps, Old(p), two, a, k, tt, w, t, v, la, pa, v0, v5, Bo.status.said(two, w, v, a, pa, v0, as, st), gr, ((fs, b), (lk, (h1, h2))), f, v3, as, m, Bo.memories(ps, Old(p), two, w, t, v, Gh.Up(H.Act.more{a, k}, tt, v), b, h1, gr)))

# LEMMA: the lane asked for itself
def more.one(+ps: O.Ps(), +y: Rt.Layout, +ks: Spots(), +p: S.Space, +two: Nat, +k: U32, +tt: Nat, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +la: Bool, +gr: Q.Grows(v, Gh.Up(H.Act.more{1, k}, tt, v), 1), +f: H.Fine(v, H.Act.more{1, k}), +v0: S.Control.is(v, 0, 4), +as: S.Link.is(v, two, G.At.asks(), 0), +lk: S.Yes(U32.is_lt(k, 65536)), +pg: Hp.Ex(U32, p => Gc.And(N.Pages.are(v, 1, p), S.Yes(U32.is_lt(p, k)))), hw: Gc.And(H.Whole(v, 1), H.Whole(v, 2)), h: In(ps, y, ks, p, two, w, t, v, la)) -> Out(ps, y, ks, p, two, w, Gh.Up(H.Act.more{1, k}, tt, v), la, la):
  match hw h:
    case Tuple{+h1, +h2} Tuple{Tuple{+fs, Tuple{+st, +un}}, Tuple{Tuple{+o, +e}, Tuple{+vw, +sc}}}:
      +b = {bond(ps, y, ks, p, two, w, t, v, o, e, vw, sc) : Bo.Bond(ps, Old(p), two, w, t, v)}
      +w0 = {Bo.status.more(two, w, v, v0, as, st) : S.Control.is(w, 0, 0)}
      %Equal.sym(Bool, la, False{}, Bo.unread.more(la, w, v, v0, w0, un)) : Out(ps, y, ks, p, two, w, Gh.Up(H.Act.more{1, k}, tt, v), _, _)
      out.of(ps, y, ks, p, two, H.Act.more{1, k}, tt, w, t, v, False{}, False{}, gr, vw, more.at(ps, Old(p), two, k, tt, w, t, v, gr, ((fs, b), (lk, (h1, h2))), f, as, w0, pg, Bo.memories(ps, Old(p), two, w, t, v, Gh.Up(H.Act.more{1, k}, tt, v), b, h1, gr)))

def more(+ps: O.Ps(), +y: Rt.Layout, +ks: Spots(), +p: S.Space, +two: Nat, +a: U32, +k: U32, +tt: Nat, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +la: Bool, +gr: Q.Grows(v, Gh.Up(H.Act.more{a, k}, tt, v), 1), +f: H.Fine(v, H.Act.more{a, k}), +hw: Gc.And(H.Whole(v, 1), H.Whole(v, 2)), q: Q.Facts(Q.Reply.more{}, H.Act.more{a, k}, two, v), +h: In(ps, y, ks, p, two, w, t, v, la)) -> Out(ps, y, ks, p, two, w, Gh.Up(H.Act.more{a, k}, tt, v), la, la):
  match q:
    case Tuple{+e, Tuple{+v0, Tuple{_, Tuple{_, Tuple{+as, Tuple{+lk, Tuple{_, +pg}}}}}}}:
      %Equal.sym(U32, a, 1, e) : Out(ps, y, ks, p, two, w, Gh.Up(H.Act.more{_, k}, tt, v), la, la)
      more.one(ps, y, ks, p, two, k, tt, w, t, v, la, (%e : Q.Grows(v, Gh.Up(H.Act.more{_, k}, tt, v), 1); gr), (%e : H.Fine(v, H.Act.more{_, k}); f), v0, as, lk, pg, hw, h)
