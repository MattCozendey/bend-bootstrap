# What the lane saves behind a jump
# =================================
#
# For a jump that keeps the entries. v2: its slice as the plain machine has it behind the turn, w: as the lane has it at the end of the pass, with the variables qs, and it saves Out. Behind is what the lane knows then. LEMMA saved: so Out is a slice as
# ./lanes_behind_next.bend asks for it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Model/shared/memory.bend as Mm
import ../../Link/proofs/rel.bend as Lr
import ../../Machine/proofs/writes.bend as W
import ../../Shader/proofs/meaning.bend as Mr
import ./lanes_apart.bend as Ap
import ./lanes_block.bend as Bl
import ./lanes_due_places.bend as Dp
import ./lanes_ground.bend as Gr
import ./lanes_holds.bend as H
import ./lanes_lane_call.bend as Lc
import ./lanes_meets.bend as Me
import ./lanes_next_cells.bend as Ce
import ./lanes_next_joined.bend as Jo
import ./lanes_next_memory.bend as Nm
import ./lanes_next_notes.bend as No
import ./lanes_next_on.bend as On
import ./lanes_next_opens.bend as Nx
import ./lanes_next_room.bend as Rm
import ./lanes_next_space.bend as Sp
import ./lanes_next_start.bend as St
import ./lanes_next_view.bend as Vw
import ./lanes_next_walk.bend as Wk
import ./lanes_next_watch.bend as Nh
import ./lanes_next_watched.bend as Nw
import ./lanes_next_way.bend as Wy
import ./lanes_now.bend as N
import ./lanes_pieces.bend as P
import ./lanes_sees.bend as Se
import ./lanes_stands_watch.bend as Sw
import ./lanes_room.bend as Ro
import ./lanes_state.bend as S
import ./lanes_turns.bend as Tu
import ./lanes_walk_turn.bend as Wt
import ./lanes_watch.bend as Wa
import ./lanes_words.bend as Lw
import ./lanes_next_means.bend as Me2
import ./lanes_next_over.bend as Ov
import ./lanes_next_moved.bend as Mv
import ./lanes_next_done.bend as Dn
import ./lanes_meets.bend as Mt
import ./lanes_here_thin.bend as Ht
import ./lanes_here_flat.bend as Hf
import ./lanes_call_now.bend as Cn
import ./lanes_behind_still.bend as Sl
import ./lanes_behind_open.bend as Bo
import ./lanes_grow.bend as Go
import ./lanes_own_view.bend as Oo
import ../../../../Shared/proofs/u32_group.bend as Gu
import ../../Machine/group.bend as G
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_saves_on.bend as So
import ./lanes_save_sees.bend as Sv
import ./lanes_start_saved.bend as Ns
import ./lanes_save_counts.bend as Sc
import ./lanes_inside_clause.bend as Cl
import ./lanes_behind_next.bend as Bn
import ./lanes_next_call.bend as Nc
import ./lanes_place_state.bend as Ps
import ./lanes_main.bend as M

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

# The memory that the save leaves
# -------------------------------

def same.then(+u: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +b: U32, +h: Sl.Same(u, v, b), +g: Sl.Same(v, w, b)) -> Sl.Same(u, w, b):
  Equal.trans(Mb(), Mm.Buffers.at(w, b), Mm.Buffers.at(v, b), Mm.Buffers.at(u, b), g, h)

def final.then(+two: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, h: Bn.Final(two, u, v), g: Bn.Final(two, v, w)) -> Bn.Final(two, u, w):
  match h g:
    case Tuple{Tuple{+a1, Tuple{+a2, +a3}}, Tuple{+ac, Tuple{+as, +a0}}} Tuple{Tuple{+b1, Tuple{+b2, +b3}}, Tuple{+bc, Tuple{+bs, +b0}}}:
      ((same.then(u, v, w, 1, a1, b1), (same.then(u, v, w, 2, a2, b2), same.then(u, v, w, 3, a3, b3))), (Bn.then(Nat.sub(Wt.Links(two), 16n), u, 0, 16n, v, w, ac, bc), (Bn.then(4n, u, 0, Nat.add(Wt.Links(two), 96n), v, w, as, bs), Equal.trans(Mu(), Mr.Read(w, 0, 0), Mr.Read(v, 0, 0), Mr.Read(u, 0, 0), b0, a0))))

def final.sees(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, h: Nc.Sees(two, v, w)) -> Bn.Final(two, v, w):
  ((+a, (+b, +c)), (+co, (+sc, +f))) = h
  ((Equal.sym(Mb(), Mm.Buffers.at(v, 1), Mm.Buffers.at(w, 1), a), (Equal.sym(Mb(), Mm.Buffers.at(v, 2), Mm.Buffers.at(w, 2), b), Equal.sym(Mb(), Mm.Buffers.at(v, 3), Mm.Buffers.at(w, 3), c))), (co, (sc, f)))

def final(+two: Nat, +v2: Mm.Buffers, +qs: Vs(), +w: Mm.Buffers, +sz: So.Sized(two, w), h: Bn.Final(two, v2, w)) -> Bn.Final(two, v2, So.Out(two, qs, w)):
  final.then(two, v2, w, So.Out(two, qs, w), h, final.sees(two, w, So.Out(two, qs, w), Ns.sees(two, qs, w, sz)))

# What the lane knows
# -------------------

def Link.same(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +q: Nat) -> Data:
  {S.Link(w, two, Gu.U(q)) == S.Link(v, two, Gu.U(q)) : Mu()}

# the words of the task that the jump leaves. vs, v: before the turn
def Kept(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +qs: Vs(), +w: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Link.same(two, v, w, 47n), Link.same(two, v, w, 17n)), Gc.And(Gc.And(Link.same(two, v, w, 119n), Link.same(two, v, w, 104n)), Gc.And(Link.same(two, v, w, 49n), {T.D(qs, G.Ready()) == T.D(vs, G.Ready()) : U32})))

# the entries that it has. c: how many they are, with the frames that it noted
def Has(+two: Nat, +own: Maybe<&2, S.Own>, +es: Dn.Es(), +c: Nat, +qs: Vs(), +w: Mm.Buffers) -> Data:
  Hp.Ex(Nat, k => Gc.And(Gc.And(S.Vars.has(qs, G.Ent(), Gu.U(c)), J.Counted(own, es, c, k, qs)), Gc.And(S.Own.at(own, w, two), S.Offers.at(es, w, two, Sc.At(S.Own.count(own))))))

def Behind(+two: Nat, +own: Maybe<&2, S.Own>, +es: Dn.Es(), +c: Nat, +z: S.Cpu, +v2: Mm.Buffers, +vs: Vs(), +v: Mm.Buffers, +qs: Vs(), +w: Mm.Buffers) -> Data:
  Gc.And(Gc.And(So.Sized(two, w), Bn.Final(two, v2, w)), Gc.And(Gc.And(S.Vars.cpu(qs, z), S.Placed(z)), Gc.And(Kept(two, vs, v, qs, w), Has(two, own, es, c, qs, w))))

# The words of the task
# ---------------------

def link(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +qs: Vs(), +w: Mm.Buffers, +q: Nat, +x: U32, +s: So.Sized(two, v), +sw: So.Sized(two, w), +l: Gc.Le(1n+q, 128n), +o: Sv.Other(Gu.U(q)), +e: Link.same(two, v, w, q), h: S.Link.is(So.Out(two, vs, v), two, Gu.U(q), x)) -> S.Link.is(So.Out(two, qs, w), two, Gu.U(q), x):
  Ns.on(two, qs, w, Gu.U(q), x, Ns.stays(two, qs, w, q, sw, l, o), Equal.trans(Mu(), S.Link(w, two, Gu.U(q)), S.Link(v, two, Gu.U(q)), Some{x}, e, Ns.off(two, vs, v, Gu.U(q), x, Ns.stays(two, vs, v, q, s, l, o), h)))

def place(o: Maybe<&2, S.Own>, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +qs: Vs(), +w: Mm.Buffers, +s: So.Sized(two, v), +sw: So.Sized(two, w), +e1: Link.same(two, v, w, 119n), +e2: Link.same(two, v, w, 104n), h: N.Own.place(o, So.Out(two, vs, v), two)) -> N.Own.place(o, So.Out(two, qs, w), two):
  match o h:
    case None{} a:
      link(two, vs, v, qs, w, 119n, 0, s, sw, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), e1, a)
    case Some{_} a:
      link(two, vs, v, qs, w, 104n, 0, s, sw, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), e2, a)

def ready(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +qs: Vs(), +w: Mm.Buffers, +own: Maybe<&2, S.Own>, +es: Dn.Es(), +said: List<&2, Nat>, +s: So.Sized(two, v), +sw: So.Sized(two, w), +e: {T.D(qs, G.Ready()) == T.D(vs, G.Ready()) : U32}, h: N.Ready.of(So.Out(two, vs, v), two, own, es, said)) -> N.Ready.of(So.Out(two, qs, w), two, own, es, said):
  (+rs, (+a, b)) = h
  +r = {K.some.inj(U32, rs, T.D(vs, G.Ready()), Equal.trans(Mu(), Some{rs}, S.Link(So.Out(two, vs, v), two, G.At.ready()), Some{T.D(vs, G.Ready())}, Equal.sym(Mu(), S.Link(So.Out(two, vs, v), two, G.At.ready()), Some{rs}, a), Ns.six.ready(two, vs, v, Ns.written(two, vs, v, s)))) : {rs == T.D(vs, G.Ready()) : U32}}
  (rs, ((%Equal.sym(U32, rs, T.D(vs, G.Ready()), r) : S.Link.is(So.Out(two, qs, w), two, G.At.ready(), _); (%e : S.Link.is(So.Out(two, qs, w), two, G.At.ready(), _); Ns.six.ready(two, qs, w, Ns.written(two, qs, w, sw)))), b))

def slice(+g: N.Prog, +ep: U32, +said: List<&2, Nat>, +ds: Mm.Buffers, +l: Nat, +own: Maybe<&2, S.Own>, +es: Dn.Es(), +vs: Vs(), +v: Mm.Buffers, +qs: Vs(), +w: Mm.Buffers, +s: So.Sized(N.Prog.two(g), v), +sw: So.Sized(N.Prog.two(g), w), vw: S.View.of(ds, l, N.Prog.two(g), So.Out(N.Prog.two(g), qs, w)), k: Kept(N.Prog.two(g), vs, v, qs, w), h: Cl.Told(g, ep, said, l, own, es, So.Out(N.Prog.two(g), vs, v))) ->
  Nx.Slice(g, ep, said, ds, l, own, es, So.Out(N.Prog.two(g), qs, w)):
  ((+a, +b), ((+c, +d), (_, +e))) = k
  (h1, (h2, (h3, h4))) = h
  +two = N.Prog.two(g)
  (vw, (link(two, vs, v, qs, w, 47n, ep, s, sw, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), a, h1), (link(two, vs, v, qs, w, 17n, S.Doing(l, own), s, sw, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), b, h2), (place(own, two, vs, v, qs, w, s, sw, c, d, h3), ready(two, vs, v, qs, w, own, es, said, s, sw, e, h4)))))

# LEMMA. the offers of the task have a place each (Ids), and they are eight or fewer
def counts(+two: Nat, +own: Maybe<&2, S.Own>, +es: Dn.Es(), +olds: Dn.Notes(), +ys: N.Halfs(), +qs: Vs(), +w: Mm.Buffers, +sw: So.Sized(two, w), +h8: Gc.Le(J.Offered(own, es), 8n), +cm: Gc.Le(Nat.add(N.Task.count(own, es, olds), No.Halfs.len(ys)), 24n), +ids: Sc.Ids(es), h: Has(two, own, es, Nat.add(N.Task.count(own, es, olds), No.Halfs.len(ys)), qs, w)) ->
  St.Counts(own, es, olds, ys, So.Out(two, qs, w), two):
  match h:
    case Tuple{+k, Tuple{Tuple{+he, +cd}, Tuple{+ow, +of}}}:
      +c = Nat.add(N.Task.count(own, es, olds), No.Halfs.len(ys))
      (Sc.counts(own, es, c, k, two, qs, w, sw, h8, cm, he, ids, of, cd), ((%Ns.known(qs, G.Ent(), Gu.U(c), he) : S.Link.is(So.Out(two, qs, w), two, 20, _); Ns.six.ent(two, qs, w, Ns.written(two, qs, w, sw))), (Ns.own.at(own, two, qs, w, sw, ow), Ns.offers(es, S.Own.count(own), two, qs, w, sw, h8, of))))

def mode(l: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +qs: Vs(), +w: Mm.Buffers, +s: So.Sized(two, v), +sw: So.Sized(two, w), +e: Link.same(two, v, w, 49n)) -> Se.Mode.goes(l, So.Out(two, vs, v), So.Out(two, qs, w), two):
  match l:
    case 0n:
      +m => h => link(two, vs, v, qs, w, 49n, m, s, sw, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), e, h)
    case 1n+_:
      Unit{}

def space.cap(l: Nat, +s: S.Space, +s2: S.Space, +v: Mm.Buffers, +two: Nat, +e: {Se.Cap.at(s2) == Se.Cap.at(s) : U32}, h: Se.Cap.now(l, s, v, two)) -> Se.Cap.now(l, s2, v, two):
  match l h:
    case 0n Tuple{+m, Tuple{+a, +b}}:
      (m, (a, (%Equal.sym(U32, Se.Cap.at(s2), Se.Cap.at(s), e) : {Mr.Read(v, 1, _) == Some{U32.from_nat(Se.Cap.of(m))} : Mu()}; b)))
    case 1n+_ h:
      %Equal.sym(U32, Se.Cap.at(s2), Se.Cap.at(s), e) : {Mr.Read(v, 1, _) == Some{0} : Mu()}
      h

def cap(+l: Nat, +s: S.Space, +s2: S.Space, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +qs: Vs(), +w: Mm.Buffers, +sz: So.Sized(two, v), +sw: So.Sized(two, w), +e: Sl.Same(v, w, 1), +a: {Se.Cap.at(s2) == Se.Cap.at(s) : U32}, +m: Link.same(two, v, w, 49n), h: Se.Cap.now(l, s, So.Out(two, vs, v), two)) -> Se.Cap.now(l, s2, So.Out(two, qs, w), two):
  +a1 = {Ns.sees.one(two, v, So.Out(two, vs, v), Ns.sees(two, vs, v, sz)) : {Mm.Buffers.at(v, 1) == Mm.Buffers.at(So.Out(two, vs, v), 1) : Mb()}}
  +a2 = {Ns.sees.one(two, w, So.Out(two, qs, w), Ns.sees(two, qs, w, sw)) : {Mm.Buffers.at(w, 1) == Mm.Buffers.at(So.Out(two, qs, w), 1) : Mb()}}
  space.cap(l, s, s2, So.Out(two, qs, w), two, a, Se.cap.same(l, s, So.Out(two, vs, v), So.Out(two, qs, w), two,
    Equal.trans(Mb(), Mm.Buffers.at(So.Out(two, vs, v), 1), Mm.Buffers.at(v, 1), Mm.Buffers.at(So.Out(two, qs, w), 1), Equal.sym(Mb(), Mm.Buffers.at(v, 1), Mm.Buffers.at(So.Out(two, vs, v), 1), a1), Equal.trans(Mb(), Mm.Buffers.at(v, 1), Mm.Buffers.at(w, 1), Mm.Buffers.at(So.Out(two, qs, w), 1), Equal.sym(Mb(), Mm.Buffers.at(w, 1), Mm.Buffers.at(v, 1), e), a2)),
    mode(l, two, vs, v, qs, w, sz, sw, m), h))

def cap.at(s: S.Space, s2: S.Space, h: Tu.Space.like(s, s2)) -> {Se.Cap.at(s2) == Se.Cap.at(s) : U32}:
  match s s2 h:
    case S.Space{_, _, +b, _, _, _} S.Space{_, _, +b2, _, _, _} Tuple{_, Tuple{_, Tuple{+e, _}}}:
      Equal.cong(Nat, U32, n => Gu.U(Nat.add(Nat.double(Nat.sub(n, S.Watch.words())), 1918n)), b2, b, e)

# The places of the offers
# ------------------------

def spot(cs: S.Cells, +id: Nat, +f: Fl.Frame, +fs: S.Frames(), h: S.Record.at(cs, id, f, fs)) -> Gc.Spots.has(N.Cells.notes(cs), id, S.Record.words()):
  match cs h:
    case S.Cells{_, _, _, _} Tuple{a, _}:
      a

def ids(es: Dn.Es(), +y: Rt.Layout, +cs: S.Cells, +yb: Mm.Buffers, +re: N.Cells.real(y, yb, cs), +wh: M.Whole(yb, 1), h: S.Records.at(es, cs)) -> Sc.Ids(es):
  match es h:
    case Nil{} _:
      Unit{}
    case Con{S.Entry.closed{_, _}, +rest} h:
      ids(rest, y, cs, yb, re, wh, h)
    case Con{S.Entry{+id, +o, _, +fs}, +rest} Tuple{+a, b}:
      (Ps.place.some(y, cs, yb, id, S.Record.words(), re, spot(cs, id, S.Offer.frame(o), fs, a), wh), ids(rest, y, cs, yb, re, wh, b))

# Together
# --------

# what the state says of the lane before the turn
def Before(+g: N.Prog, +ep: U32, +said: List<&2, Nat>, +l: Nat, +own: Maybe<&2, S.Own>, +es: Dn.Es(), +s: S.Space, +vs: Vs(), +v: Mm.Buffers) -> Data:
  Gc.And(So.Sized(N.Prog.two(g), v), Gc.And(Cl.Told(g, ep, said, l, own, es, So.Out(N.Prog.two(g), vs, v)), Se.Cap.now(l, s, So.Out(N.Prog.two(g), vs, v), N.Prog.two(g))))

def kept.mode(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +qs: Vs(), +w: Mm.Buffers, h: Kept(two, vs, v, qs, w)) -> Link.same(two, v, w, 49n):
  (_, (_, (a, _))) = h
  a

# LEMMA
def saved(+g: N.Prog, +ep: U32, +said: List<&2, Nat>, +l: Nat, +own: Maybe<&2, S.Own>, +es: Dn.Es(), +olds: Dn.Notes(), +ys: N.Halfs(), +s: S.Space, +s2: S.Space, +cs2: S.Cells, +z: S.Cpu, +v2: Mm.Buffers, +vs: Vs(), +v: Mm.Buffers, +qs: Vs(), +w: Mm.Buffers, +ds: Mm.Buffers, b: Before(g, ep, said, l, own, es, s, vs, v), h: Behind(N.Prog.two(g), own, es, Nat.add(N.Task.count(own, es, olds), No.Halfs.len(ys)), z, v2, vs, v, qs, w),
  vw: S.View.of(ds, l, N.Prog.two(g), So.Out(N.Prog.two(g), qs, w)), +e: Sl.Same(v, w, 1), +lk: Tu.Space.like(s, s2), +h8: Gc.Le(J.Offered(own, es), 8n), +cm: Gc.Le(Nat.add(N.Task.count(own, es, olds), No.Halfs.len(ys)), 24n), +id: Sc.Ids(es), +rc: S.Records.at(es, cs2)) ->
  Gc.And(Bn.Final(N.Prog.two(g), v2, So.Out(N.Prog.two(g), qs, w)), Bn.Saved(g, ep, said, ds, l, own, es, olds, ys, z, s2, cs2, So.Out(N.Prog.two(g), qs, w))):
  (+sz, (told, +ca)) = b
  ((+sw, fi), (cz, (+ke, ha))) = h
  +two = N.Prog.two(g)
  (final(two, v2, qs, w, sw, fi), ((rc, slice(g, ep, said, ds, l, own, es, vs, v, qs, w, sz, sw, vw, ke, told)), (Ns.machine.on(z, two, qs, w, sw, cz), (counts(two, own, es, olds, ys, qs, w, sw, h8, cm, id, ha), cap(l, s, s2, two, vs, v, qs, w, sz, sw, e, cap.at(s, s2, lk), kept.mode(two, vs, v, qs, w, ke), ca)))))
