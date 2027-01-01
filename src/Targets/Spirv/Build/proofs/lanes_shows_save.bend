# lanes: the save after Top
# =========================
#
# A lane that showed runs Top and then saves. Top writes the memory only, so what the save leaves in control is as without Top (LEMMA same0). LAW start: so the task goes on, in the memory that Top wrote. This is Task.now of ./lanes_next_call.bend. Here the buffers after Show are u, those after Top w, and v is what the lane saved; v0 would be saved without Top.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Gk
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ssp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/stores.bend as St
import ../../Link/proofs/rel.bend as Lr
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_words.bend as Lw
import ./lanes_watch.bend as Wa
import ./lanes_holds.bend as H
import ./lanes_topped_cap.bend as Tc
import ./lanes_sees.bend as Se
import ./lanes_records_links.bend as Rl
import ./lanes_save_sees.bend as Sv
import ./lanes_shows_task.bend as Ta
import ./lanes_next_call.bend as Nc
import ./lanes_shows_base.bend as Sb

# The same writes to control
# --------------------------

def step(+u: Mm.Buffers, +w: Mm.Buffers, +i: U32, +x: U32, +u2: Mm.Buffers, +w2: Mm.Buffers, e: Wa.Same0(u, w), a: W.Changed(u, 0, i, x, u2), b: W.Changed(w, 0, i, x, w2)) -> Wa.Same0(u2, w2):
  (+d, (+e1, (_, +f1))) = a
  (+c, (+e2, (_, +f2))) = b
  +dc = K.some.inj(Mm.Buffer, c, d, Equal.trans(Maybe<&2, Mm.Buffer>, Some{c}, Mm.Buffers.at(w, 0), Some{d}, Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(w, 0), Some{c}, e2), Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(w, 0), Mm.Buffers.at(u, 0), Some{d}, e, e1)))
  %f1 : {Mm.Buffers.at(w2, 0) == Mm.Buffers.at(_, 0) : Maybe<&2, Mm.Buffer>}
  %f2 : {Mm.Buffers.at(_, 0) == Mm.Buffers.at(W.Written(u, 0, i, x, d), 0) : Maybe<&2, Mm.Buffer>}
  %Equal.sym(Mm.Buffer, c, d, dc) : {Mm.Buffers.at(W.Written(w, 0, i, x, _), 0) == Mm.Buffers.at(W.Written(u, 0, i, x, d), 0) : Maybe<&2, Mm.Buffer>}
  Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(W.Written(w, 0, i, x, d), 0), Some{Mm.Buffer.with_word(d, i, Me.Word.of(x))}, Mm.Buffers.at(W.Written(u, 0, i, x, d), 0), W.with.same(w, 0, Mm.Buffer.with_word(d, i, Me.Word.of(x))),
    Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(W.Written(u, 0, i, x, d), 0), Some{Mm.Buffer.with_word(d, i, Me.Word.of(x))}, W.with.same(u, 0, Mm.Buffer.with_word(d, i, Me.Word.of(x)))))

# LEMMA
def same0(cs: St.Stores(), +u: Mm.Buffers, +w: Mm.Buffers, +e: Wa.Same0(u, w), t: St.There(cs, u), r: St.There(cs, w), +z: {Sv.Zero(cs) == True{} : Bool}) -> Wa.Same0(St.After(cs, u), St.After(cs, w)):
  match cs t r:
    case Nil{} _ _:
      e
    case Con{St.Store{+b, +i, +x}, +rest} Tuple{+p, +more} Tuple{+q, +mare}:
      +b0 = Q.eq.of(b, 0, K.and.l(U32.is_eq(b, 0), Sv.Zero(rest), z))
      +u1 = St.After(rest, u)
      +w1 = St.After(rest, w)
      %Equal.sym(U32, b, 0, b0) : Wa.Same0(St.After(Con{St.Store{_, i, x}, rest}, u), St.After(Con{St.Store{_, i, x}, rest}, w))
      step(u1, w1, i, x, St.After(Con{St.Store{0, i, x}, rest}, u), St.After(Con{St.Store{0, i, x}, rest}, w), same0(rest, u, w, e, more, mare, K.and.r(U32.is_eq(b, 0), Sv.Zero(rest), z)),
        W.changed(u1, 0, i, x, St.After(Con{St.Store{0, i, x}, rest}, u), St.write(rest, u, 0, i, x, more, (%b0 : W.In(u, _, i); p))), W.changed(w1, 0, i, x, St.After(Con{St.Store{0, i, x}, rest}, w), St.write(rest, w, 0, i, x, mare, (%b0 : W.In(w, _, i); q))))

# The clauses of a task that are in control
# -----------------------------------------

def count.if(+u: Mm.Buffers, +v: Mm.Buffers, +e: Wa.Same0(u, v), +two: Nat, +o: Nat, +es: Ta.Entries(), +x: U32, h: Gc.Alt({x == Gr.U(Nat.add(o, List.length(&2, S.Entry, es))) : U32}, Gc.And({Nat.add(o, List.length(&2, S.Entry, es)) == N.Offers.most() : Nat}, Hp.Ex(U32, y => Gc.And(S.Link.is(u, two, 20, y), Gc.And(S.Yes(U32.is_le(8, x)), S.Yes(U32.is_le(x, y)))))))) ->
  Gc.Alt({x == Gr.U(Nat.add(o, List.length(&2, S.Entry, es))) : U32}, Gc.And({Nat.add(o, List.length(&2, S.Entry, es)) == N.Offers.most() : Nat}, Hp.Ex(U32, y => Gc.And(S.Link.is(v, two, 20, y), Gc.And(S.Yes(U32.is_le(8, x)), S.Yes(U32.is_le(x, y))))))):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Tuple{a, Tuple{+y, Tuple{b, c}}}}:
      Inr{(a, (y, (Wa.link0(u, v, e, two, 20, y, b), c)))}

def count(+u: Mm.Buffers, +v: Mm.Buffers, +e: Wa.Same0(u, v), +two: Nat, +o: Nat, +es: Ta.Entries(), h: N.Entries.count(u, two, o, es)) -> N.Entries.count(v, two, o, es):
  (+ds, (+os, (a, (b, (c, (d, (l44, (+x, (l45, r))))))))) = h
  (ds, (os, (a, (b, (c, (d, (Wa.link0(u, v, e, two, 44, Gr.U(Nat.add(o, List.length(&2, S.Entry, ds))), l44), (x, (Wa.link0(u, v, e, two, 45, x, l45), count.if(u, v, e, two, o, es, x, r)))))))))) 

def scan(+u: Mm.Buffers, +v: Mm.Buffers, +e: Wa.Same0(u, v), +two: Nat, h: N.Scan.none(u, two)) -> N.Scan.none(v, two):
  (a, b) = h
  (Wa.link0(u, v, e, two, G.At.follow(), 0, a), Wa.link0(u, v, e, two, G.At.copy(), 0, b))

def join(+u: Mm.Buffers, +v: Mm.Buffers, +e: Wa.Same0(u, v), +two: Nat, +c: Ssp.Call, +own: Bool, +fs: List<&2, S.Frames()>, h: N.Join.now(u, two, c, own, fs)) -> N.Join.now(v, two, c, own, fs):
  match h:
    case Inl{Tuple{a, Tuple{Tuple{+x, Tuple{l20, Tuple{l44, z}}}, n}}}:
      Inl{(Wa.link0(u, v, e, two, 21, 1, a), ((x, (Wa.link0(u, v, e, two, 20, x, l20), (Wa.link0(u, v, e, two, 44, x, l44), z))), n))}
    case Inr{Tuple{a, no}}:
      Inr{(Wa.link0(u, v, e, two, 21, 0, a), no)}

def given(+u: Mm.Buffers, +v: Mm.Buffers, +e: Wa.Same0(u, v), +two: Nat, +es: List<&2, S.Entry>, h: N.Join.given(u, two, es)) -> N.Join.given(v, two, es):
  match h:
    case Inl{x}:
      Inl{Wa.link0(u, v, e, two, 21, 0, x)}
    case Inr{y}:
      Inr{y}

# LEMMA: k is the memory of the buffers u, and k2 that of v
def words(+own: Maybe<&2, S.Own>, +c: Ssp.Call, +w: Nt.Wd, +es: Ta.Entries(), +zs: Ta.Noteds(), +u: Mm.Buffers, +v: Mm.Buffers, +e: Wa.Same0(u, v), +two: Nat, +k: H.Mem(), +k2: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, room: N.Room.now(k2, s, N.Task.count(own, es, zs)),
  watch: N.Watched.at(S.Watched.own(own, S.Call.is_own(own, c), S.Watched.entries(es, S.Watched.noted(zs))), k2, S.Space.lay(s), shown, S.Space.watch(s, 0n), w, List.length(&2, Fl.Frame, S.Call.frames(c))), h: N.Task.words(own, c, w, es, zs, Nil{}, u, two, S.Cells{k, shown, notes, ss}, s)) ->
  N.Task.words(own, c, w, es, zs, Nil{}, v, two, S.Cells{k2, shown, notes, ss}, s):
  (a, (l20, (o, (f, ((j, j2), _))))) = h
  +fs = S.Watched.own(own, S.Call.is_own(own, c), S.Watched.entries(es, S.Watched.noted(zs)))
  (count(u, v, e, two, S.Own.count(own), es, a), (Wa.link0(u, v, e, two, 20, Gr.U(Nat.add(N.Task.count(own, es, zs), 0n)), l20), (Wa.own0(own, u, v, e, two, o), (Wa.offers0(es, u, v, e, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own)))), f), ((join(u, v, e, two, c, S.Call.is_own(own, c), fs, j), given(u, v, e, two, es, j2)), (room, watch))))))

def place(own: Maybe<&2, S.Own>, +u: Mm.Buffers, +v: Mm.Buffers, +e: Wa.Same0(u, v), +two: Nat, h: N.Own.place(own, u, two)) -> N.Own.place(own, v, two):
  match own:
    case None{}:
      Wa.link0(u, v, e, two, G.At.park(), 0, h)
    case Some{_}:
      Wa.link0(u, v, e, two, G.At.echo(), 0, h)

# LAW start. ds: the cells after Top. bs2: the buffers of all lanes, in which the lane has v. ub: the buffers in which the lane came to its call, with the same writes
def buffer1(+two: Nat, +u: Mm.Buffers, +v: Mm.Buffers, h: Nc.Sees(two, u, v)) -> Sc.Buffer.same(u, v, 1):
  match h:
    case Tuple{Tuple{e, _}, _}:
      e

# cx: how many words a collection may keep, as Top wrote it
def start(+bp: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +ep: U32, +said: List<&2, Nat>, +bs2: Mm.Buffers, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ssp.Call, +w: Nt.Wd, +es: Ta.Entries(), +zs: Ta.Noteds(), +k: H.Mem(), +k2: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space,
  +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +ripe: U32, +ent: U32, +jn: U32, +spec: U32, +fc: U32, +ready: U32, +u: Mm.Buffers, +cs: St.Stores(), +ub: Mm.Buffers, +kl: Rl.Links(Sl.Slice.links(two)), +tc: St.There(cs, u), +n0: S.Yes(Wa.None0(cs)),
  +t0: St.There(Sv.Writes(Sl.Slice.links(two), pc, fp, alt, sp, acc, ripe, ent, jn, spec, fc, ready, Nil{}), u), +t1: St.There(Sv.Writes(Sl.Slice.links(two), pc, fp, alt, sp, acc, ripe, ent, jn, spec, fc, ready, Nil{}), St.After(cs, u)), +sc: N.Calls.in(ub, two), +se: Nc.Seen(l, two, ub, St.After(cs, u)),
  +call: N.Call.at(n, ms, top, l, c, w, S.Cpu{pc, fp, alt, sp, acc}, ub, S.Cells{k2, shown, notes, ss}, s), +pla: S.Placed(S.Cpu{pc, fp, alt, sp, acc}), +nf: N.Noted.fine(zs, c, N.Entries.deep(es, S.Own.depth(own))),
  +l47: S.Link.is(St.After(Sv.Writes(Sl.Slice.links(two), pc, fp, alt, sp, acc, ripe, ent, jn, spec, fc, ready, Nil{}), u), two, G.At.epoch(), ep), +l17: S.Link.is(St.After(Sv.Writes(Sl.Slice.links(two), pc, fp, alt, sp, acc, ripe, ent, jn, spec, fc, ready, Nil{}), u), two, 17, S.Doing(l, own)),
  +pl: N.Own.place(own, St.After(Sv.Writes(Sl.Slice.links(two), pc, fp, alt, sp, acc, ripe, ent, jn, spec, fc, ready, Nil{}), u), two), +rd: N.Ready.of(St.After(Sv.Writes(Sl.Slice.links(two), pc, fp, alt, sp, acc, ripe, ent, jn, spec, fc, ready, Nil{}), u), two, own, es, said),
  +view: S.View.of(bs2, l, two, St.After(Sv.Writes(Sl.Slice.links(two), pc, fp, alt, sp, acc, ripe, ent, jn, spec, fc, ready, Nil{}), St.After(cs, u))), +recs: S.Records.at(es, S.Cells{k2, shown, notes, ss}), +of: {S.Spaces.of(ss, l) == Some{s} : Maybe<&2, S.Space>},
  +room: N.Room.now(k2, s, N.Task.count(own, es, zs)), +watch: N.Watched.at(S.Watched.own(own, S.Call.is_own(own, c), S.Watched.entries(es, S.Watched.noted(zs))), k2, S.Space.lay(s), shown, S.Space.watch(s, 0n), w, List.length(&2, Fl.Frame, S.Call.frames(c))),
  +h: N.Task.words(own, c, w, es, zs, Nil{}, St.After(Sv.Writes(Sl.Slice.links(two), pc, fp, alt, sp, acc, ripe, ent, jn, spec, fc, ready, Nil{}), u), two, S.Cells{k, shown, notes, ss}, s),
  +cx: Nat, +rc: {Me.Read(St.After(cs, u), 1, Se.Cap.at(s)) == Some{U32.from_nat(cx)} : Maybe<&2, U32>}, +cm: Tc.Says(l, cx, St.After(Sv.Writes(Sl.Slice.links(two), pc, fp, alt, sp, acc, ripe, ent, jn, spec, fc, ready, Nil{}), u), two)) ->
  Nc.Task.now(N.Prog{bp, n, y, top, two, ms}, ep, said, S.Cells{k2, shown, notes, ss}, bs2, l, own, c, es):
  (+rs, (+lr, +rn)) = rd
  +lk = Sl.Slice.links(two)
  +vs = Sv.Writes(lk, pc, fp, alt, sp, acc, ripe, ent, jn, spec, fc, ready, Nil{})
  +x = St.After(cs, u)
  +v0 = St.After(vs, u)
  +v = St.After(vs, x)
  +e = Wa.same0(cs, u, tc, n0)
  +f = same0(vs, u, x, e, t0, t1, {==})
  +ds = {S.Cells{k2, shown, notes, ss} : S.Cells}
  (recs, (v, (view, (Wa.link0(v0, v, f, two, G.At.epoch(), ep, l47), ((Wa.link0(v0, v, f, two, 17, S.Doing(l, own), l17), (place(own, v0, v, f, two, pl), (rs, (Wa.link0(v0, v, f, two, G.At.ready(), rs, lr), rn)))),
    (s, (of, (zs, (w, (S.Cpu{pc, fp, alt, sp, acc}, (ub, ((sc, ((Sv.cpu(lk, pc, fp, alt, sp, acc, ripe, ent, jn, spec, fc, ready, Nil{}, x, kl, t1), pla), Sb.trans(l, two, ub, x, v, se, Nc.seen(l, two, x, v, Sv.sees(two, pc, fp, alt, sp, acc, ripe, ent, jn, spec, fc, ready, Nil{}, x, kl, Unit{}, t1))))),
      (call, (((Gk.more.refl(shown), Gk.same.refl(Con{Se.Bottom(), shown}, k2)), Tc.goes(l, s, cx, x, v0, v, two, buffer1(two, x, v, Sv.sees(two, pc, fp, alt, sp, acc, ripe, ent, jn, spec, fc, ready, Nil{}, x, kl, Unit{}, t1)), f, rc, cm)), (nf, words(own, c, w, es, zs, v0, v, f, two, k, k2, shown, notes, ss, s, room, watch, h))))))))))))))))
