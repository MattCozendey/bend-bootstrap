# lanes: the task of a lane that showed, in the buffers that it saved
# ===================================================================
#
# N.Task.words of the buffers v after a turn that shows and L.Save.code, from the same of the buffers u, which the lane would have saved before the turn. It joins the records, Show and the save for the words of the slice:
# ./lanes_shows_entries.bend, ./lanes_shows_links.bend, ./lanes_save_sees.bend and ./lanes_shows_task.bend. The two clauses of the memory, room and watch, are of ./lanes_shows_list.bend and ./lanes_shows_watched.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/slice_view.bend as Vw
import ../../Machine/proofs/spots_far.bend as Sf
import ./lanes_state.bend as S
import ./lanes_now.bend as Nw
import ./lanes_steps_known.bend as Kn
import ./lanes_records_links.bend as Rl
import ./lanes_save_plain.bend as Sp
import ./lanes_shows_words.bend as Sw
import ./lanes_shows_arrays.bend as Sa
import ./lanes_steps.bend as Ts
import ./lanes_show_code.bend as Shc
import ./lanes_shows_stay.bend as Sy
import ./lanes_save_sees.bend as Sv
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ssp
import ./lanes_holds.bend as H
import ./lanes_records.bend as Rs
import ./lanes_shows_given.bend as Gv
import ./lanes_shows_task.bend as Ta
import ./lanes_shows_links.bend as Lk
import ./lanes_shows_entries.bend as En

# The links
# ---------

# all that the turn and the save write over c1, the words with the records
def Done(+b: Bool, +q: Bool, +g: Bool, +t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +lk: Nat, +hp: U32, +tp: U32, +st: U32, +lm: U32, +nb: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +ripe: U32, +ent: U32, +join: U32, +spec: U32, +fc: U32, +ready: U32, +c1: St.Stores()) -> St.Stores():
  Sv.Writes(lk, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, Shc.Shown(b, q, g, t, m, b3, b0, Gr.U(lk), hp, tp, st, lm, nb, c1))

def link(+b: Bool, +q: Bool, +g: Bool, +t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +lk: Nat, +hp: U32, +tp: U32, +st: U32, +lm: U32, +nb: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +ripe: U32, +ent: U32, +join: U32, +spec: U32, +fc: U32, +ready: U32, +c1: St.Stores(), +bs: Mm.Buffers, +i: Nat, +k: Rl.Links(lk), +l: Gc.Le(1n+i, 128n), +fr: Lk.Free(i),
  +t0: St.There(Shc.Shown(b, q, g, t, m, b3, b0, Gr.U(lk), hp, tp, st, lm, nb, c1), bs), +t1: St.There(Done(b, q, g, t, m, b3, b0, lk, hp, tp, st, lm, nb, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, c1), bs)) ->
  {Me.Read(St.After(Done(b, q, g, t, m, b3, b0, lk, hp, tp, st, lm, nb, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, c1), bs), 0, U32.add(Gr.U(lk), Gr.U(i))) == St.Get(c1, bs, 0, U32.add(Gr.U(lk), Gr.U(i))) : Maybe<&2, U32>}:
  +x = U32.add(Gr.U(lk), Gr.U(i))
  +c2 = Shc.Shown(b, q, g, t, m, b3, b0, Gr.U(lk), hp, tp, st, lm, nb, c1)
  +w = St.Get(c1, bs, 0, x)
  +o = K.p2.snd(K.P2({U32.is_eq(G.At.full(), Gr.U(i)) == False{} : Bool}, {U32.is_eq(G.At.short(), Gr.U(i)) == False{} : Bool}), Sv.Other(Gr.U(i)), fr)
  Equal.trans(Maybe<&2, U32>, Me.Read(St.After(Done(b, q, g, t, m, b3, b0, lk, hp, tp, st, lm, nb, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, c1), bs), 0, x), Me.Read(St.After(c2, bs), 0, x), w, Sv.link(lk, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, c2, bs, i, k, l, o, t0, t1),
    Equal.trans(Maybe<&2, U32>, Me.Read(St.After(c2, bs), 0, x), St.Get(c2, bs, 0, x), w, St.get(c2, bs, 0, x, t0), Lk.shown(b, q, g, t, m, b3, b0, lk, hp, tp, st, lm, nb, c1, bs, i, k, l, fr)))

def rec.lo(+p: Nat) -> Gc.Le(64n, Rl.Rec(p)):
  K.le.add(64n, Nat.double(p))

def phase.hi(+p: Nat, +l: Gc.Le(1n+p, 8n)) -> Gc.Le(1n+Rl.Phase(p), 80n):
  Li.le([p], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{8n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{8n}}], Li.E.a{Li.E.k{66n}, Li.E.d{Li.E.v{0n}}}, Li.E.k{80n}, (l, (l, Unit{})), {==})

def rec.hi(+p: Nat, +l: Gc.Le(1n+p, 8n)) -> Gc.Le(1n+Rl.Rec(p), 80n):
  K.le.trans(1n+Rl.Rec(p), 1n+Rl.Phase(p), 80n, Li.le([Nat.double(p)], [], Li.E.a{Li.E.k{65n}, Li.E.v{0n}}, Li.E.a{Li.E.k{66n}, Li.E.v{0n}}, Unit{}, {==}), phase.hi(p, l))

def phase.lo(+p: Nat) -> Gc.Le(64n, Rl.Phase(p)):
  K.le.trans(64n, 65n, Rl.Phase(p), {==}, K.le.add(65n, Nat.double(p)))

def phase.at(+lk: Nat, +p: Nat) -> {U32.add(Gr.U(lk), U32.inc(Gr.U(Rl.Rec(p)))) == U32.add(Gr.U(lk), Gr.U(Rl.Phase(p))) : U32}:
  Equal.trans(U32, U32.add(Gr.U(lk), U32.inc(Gr.U(Rl.Rec(p)))), Rl.Link(lk, Rl.Phase(p)), U32.add(Gr.U(lk), Gr.U(Rl.Phase(p))), Rl.there(lk, p), Gr.nat(lk, Rl.Phase(p)))

# LEMMA: the links of the first j entries
def same(j: Nat, +b: Bool, +q: Bool, +g: Bool, +t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +lk: Nat, +hp: U32, +tp: U32, +st: U32, +lm: U32, +nb: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +ripe: U32, +ent: U32, +join: U32, +spec: U32, +fc: U32, +ready: U32, +c1: St.Stores(), +bs: Mm.Buffers, +k: Rl.Links(lk), +l: Gc.Le(j, 8n),
  +t0: St.There(Shc.Shown(b, q, g, t, m, b3, b0, Gr.U(lk), hp, tp, st, lm, nb, c1), bs), +t1: St.There(Done(b, q, g, t, m, b3, b0, lk, hp, tp, st, lm, nb, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, c1), bs)) ->
  Lk.Same(lk, c1, bs, St.After(Done(b, q, g, t, m, b3, b0, lk, hp, tp, st, lm, nb, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, c1), bs), j):
  match j:
    case 0n:
      Unit{}
    case 1n+(+p):
      +v = St.After(Done(b, q, g, t, m, b3, b0, lk, hp, tp, st, lm, nb, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, c1), bs)
      +a = Rl.Rec(p)
      +c = Rl.Phase(p)
      ((link(b, q, g, t, m, b3, b0, lk, hp, tp, st, lm, nb, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, c1, bs, a, k, K.le.trans(1n+a, 80n, 128n, rec.hi(p, l), {==}), Lk.free(a, rec.lo(p), rec.hi(p, l)), t0, t1),
        (%Equal.sym(U32, U32.add(Gr.U(lk), U32.inc(Gr.U(a))), U32.add(Gr.U(lk), Gr.U(c)), phase.at(lk, p)) : {Me.Read(v, 0, _) == St.Get(c1, bs, 0, _) : Maybe<&2, U32>};
          link(b, q, g, t, m, b3, b0, lk, hp, tp, st, lm, nb, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, c1, bs, c, k, K.le.trans(1n+c, 80n, 128n, phase.hi(p, l), {==}), Lk.free(c, phase.lo(p), phase.hi(p, l)), t0, t1))),
        same(p, b, q, g, t, m, b3, b0, lk, hp, tp, st, lm, nb, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, c1, bs, k, K.le.trans(p, 1n+p, 8n, Li.le([p], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Unit{}, {==}), l), t0, t1))

# The own work
# ------------

# the lane has its own work in its links before the turn
def Owns(own: Maybe<&2, S.Own>, +cs: St.Stores(), +bs: Mm.Buffers, +lk: Nat) -> Data:
  match own:
    case None{}:
      Unit
    case Some{S.Own{+id, _, _}}:
      Gc.And(Rl.Said(cs, bs, lk, 64, S.Bytes(id)), Gc.And(Rl.Said(cs, bs, lk, 65, 3), Rl.Said(cs, bs, lk, G.At.own(), S.Bytes(id))))

# j: the first new entry, behind the own work
def own(own: Maybe<&2, S.Own>, +xs: Rl.News(), +j: Nat, +a: Nat, +b: Bool, +q: Bool, +g: Bool, +t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +two: Nat, +hp: U32, +tp: U32, +st: U32, +lm: U32, +nb: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +ripe: U32, +ent: U32, +join: U32, +spec: U32, +fc: U32, +ready: U32, +cs: St.Stores(), +bs: Mm.Buffers,
  +k: Rl.Links(Sl.Slice.links(two)), +l: Gc.Le(Nat.add(j, Rl.Count(Rl.Ones(xs))), 8n), +oj: Gc.Le(S.Own.count(own), j), +t0: St.There(Shc.Shown(b, q, g, t, m, b3, b0, Gr.U(Sl.Slice.links(two)), hp, tp, st, lm, nb, Rs.All(Rl.Ones(xs), Gr.U(Sl.Slice.links(two)), Gr.U(j), a, cs)), bs),
  +t1: St.There(Done(b, q, g, t, m, b3, b0, Sl.Slice.links(two), hp, tp, st, lm, nb, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, Rs.All(Rl.Ones(xs), Gr.U(Sl.Slice.links(two)), Gr.U(j), a, cs)), bs), h: Owns(own, cs, bs, Sl.Slice.links(two))) ->
  S.Own.at(own, St.After(Done(b, q, g, t, m, b3, b0, Sl.Slice.links(two), hp, tp, st, lm, nb, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, Rs.All(Rl.Ones(xs), Gr.U(Sl.Slice.links(two)), Gr.U(j), a, cs)), bs), two):
  match own oj h:
    case None{} _ _:
      Unit{}
    case Some{S.Own{+id, _, _}} +oj Tuple{x, Tuple{y, z}}:
      +lk = Sl.Slice.links(two)
      +es = Rl.Ones(xs)
      +c1 = Rs.All(es, Gr.U(lk), Gr.U(j), a, cs)
      +v = St.After(Done(b, q, g, t, m, b3, b0, lk, hp, tp, st, lm, nb, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, c1), bs)
      +g1 = Lk.two.at(8n, 0n, lk, c1, bs, v, {==}, same(8n, b, q, g, t, m, b3, b0, lk, hp, tp, st, lm, nb, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, c1, bs, k, {==}, t0, t1))
      +w = En.two(es, lk, j, 0n, a, cs, bs, k, l, oj, S.Bytes(id), 3, x, y)
      +p = Lk.pair(lk, c1, bs, v, 0n, S.Bytes(id), 3, g1, K.p2.fst(Rl.Said(c1, bs, lk, 64, S.Bytes(id)), Rl.Said(c1, bs, lk, 65, 3), w), K.p2.snd(Rl.Said(c1, bs, lk, 64, S.Bytes(id)), Rl.Said(c1, bs, lk, 65, 3), w))
      +i = U32.add(Gr.U(lk), G.At.own())
      (K.p2.fst(S.Control.is(v, U32.add(Gr.U(lk), 64), S.Bytes(id)), S.Control.is(v, U32.add(Gr.U(lk), 65), 3), p), (K.p2.snd(S.Control.is(v, U32.add(Gr.U(lk), 64), S.Bytes(id)), S.Control.is(v, U32.add(Gr.U(lk), 65), 3), p),
        Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, i), St.Get(c1, bs, 0, i), Some{S.Bytes(id)}, link(b, q, g, t, m, b3, b0, lk, hp, tp, st, lm, nb, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, c1, bs, 102n, k, {==}, (({==}, {==}), ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))), t0, t1),
          Equal.trans(Maybe<&2, U32>, St.Get(c1, bs, 0, i), St.Get(cs, bs, 0, i), Some{S.Bytes(id)}, (%Gr.nat(lk, 102n) : {St.Get(c1, bs, 0, _) == St.Get(cs, bs, 0, _) : Maybe<&2, U32>}; Rl.kept(es, lk, j, a, cs, bs, 102n, k, l, Inr{({==}, {==})})), z))))

# The words of the task
# ---------------------

def got20(+v: Mm.Buffers, +r: U32, +ripe: U32, +ent: U32, +join: U32, +spec: U32, +fc: U32, +ready: U32, h: Sv.Six.are(v, r, ripe, ent, join, spec, fc, ready)) -> S.Control.is(v, U32.add(r, 20), ent):
  (_, (_, (_, (_, (a, _))))) = h
  a

def got45(+v: Mm.Buffers, +r: U32, +ripe: U32, +ent: U32, +join: U32, +spec: U32, +fc: U32, +ready: U32, h: Sv.Six.are(v, r, ripe, ent, join, spec, fc, ready)) -> S.Control.is(v, U32.add(r, 45), ripe):
  (_, (_, (_, (_, (_, a))))) = h
  a

def got44(+v: Mm.Buffers, +r: U32, +ripe: U32, +ent: U32, +join: U32, +spec: U32, +fc: U32, +ready: U32, h: Sv.Six.are(v, r, ripe, ent, join, spec, fc, ready)) -> S.Control.is(v, U32.add(r, 44), fc):
  (_, (a, _)) = h
  a

def got21(+v: Mm.Buffers, +r: U32, +ripe: U32, +ent: U32, +join: U32, +spec: U32, +fc: U32, +ready: U32, h: Sv.Six.are(v, r, ripe, ent, join, spec, fc, ready)) -> S.Control.is(v, U32.add(r, 21), join):
  (_, (_, (_, (a, _)))) = h
  a

# LAW. u: the buffers that the lane would have saved before the turn, where the words 20 and 45 are ent. All frames that it can offer get entries: j is the number of the first new one. fc: the word 44 after the save, with mk what it counts
def words(+own0: Maybe<&2, S.Own>, +c: Ssp.Call, +w: Nt.Wd, +es: Ta.Entries(), +xs: Rl.News(), +zs: Ta.Noteds(), +a: Nat, +b: Bool, +q: Bool, +g: Bool, +t: Bool, +mb: Bool, +b3: Bool, +b0: Bool, +two: Nat, +hp: U32, +tp: U32, +st: U32, +lm: U32, +nb: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +ent: U32, +join: U32, +spec: U32, +fc: U32, +ready: U32,
  +cs: St.Stores(), +bs: Mm.Buffers, +u: Mm.Buffers, +m: H.Mem(), +mm: H.Mem(), +shown: H.Spots(), +shown2: H.Spots(), +notes: H.Spots(), +notes2: H.Spots(), +ss: List<&2, S.Lane>, +ss2: List<&2, S.Lane>, +s: S.Space, +s2: S.Space, +j: Nat, +ej: {Nat.add(S.Own.count(own0), Ta.Len(es)) == j : Nat},
  +k: Rl.Links(Sl.Slice.links(two)), +l: Gc.Le(Nat.add(j, Rl.Count(Rl.Ones(xs))), 8n), +le: Gc.Le(Nat.add(S.Own.count(own0), Ta.Len(Ta.Es(es, xs, a))), 8n), +fits: Pc.Fits(Nw.Task.count(own0, es, Ta.All(xs, zs))), +f: Ta.Full(Nat.add(S.Own.count(own0), Ta.Len(Ta.Es(es, xs, a))), zs),
  +t0: St.There(Shc.Shown(b, q, g, t, mb, b3, b0, Gr.U(Sl.Slice.links(two)), hp, tp, st, lm, nb, Rs.All(Rl.Ones(xs), Gr.U(Sl.Slice.links(two)), Gr.U(j), a, cs)), bs),
  +t1: St.There(Done(b, q, g, t, mb, b3, b0, Sl.Slice.links(two), hp, tp, st, lm, nb, pc, fp, alt, sp, acc, ent, ent, join, spec, fc, ready, Rs.All(Rl.Ones(xs), Gr.U(Sl.Slice.links(two)), Gr.U(j), a, cs)), bs),
  +ho: Owns(own0, cs, bs, Sl.Slice.links(two)), +he: Rl.Offers(es, cs, bs, Sl.Slice.links(two), Gr.U(Rl.Rec(S.Own.count(own0)))), +u20: S.Link.is(u, two, 20, ent), +u21: S.Link.is(u, two, 21, join), +mk: Ta.Marks(S.Own.count(own0), Ta.Es(es, xs, a), fc),
  jn: S.Link.is(St.After(Done(b, q, g, t, mb, b3, b0, Sl.Slice.links(two), hp, tp, st, lm, nb, pc, fp, alt, sp, acc, ent, ent, join, spec, fc, ready, Rs.All(Rl.Ones(xs), Gr.U(Sl.Slice.links(two)), Gr.U(j), a, cs)), bs), two, 21, join) ->
    Nw.Join.now(St.After(Done(b, q, g, t, mb, b3, b0, Sl.Slice.links(two), hp, tp, st, lm, nb, pc, fp, alt, sp, acc, ent, ent, join, spec, fc, ready, Rs.All(Rl.Ones(xs), Gr.U(Sl.Slice.links(two)), Gr.U(j), a, cs)), bs), two, c, S.Call.is_own(own0, c), S.Watched.own(own0, S.Call.is_own(own0, c), S.Watched.entries(es, S.Watched.noted(Ta.All(xs, zs))))),
  room: Nw.Room.now(mm, s2, Nw.Task.count(own0, es, Ta.All(xs, zs))), watch: Nw.Watched.at(S.Watched.own(own0, S.Call.is_own(own0, c), S.Watched.entries(es, S.Watched.noted(Ta.All(xs, zs)))), mm, S.Space.lay(s2), shown2, S.Space.watch(s2, 0n), w, List.length(&2, Fl.Frame, S.Call.frames(c))),
  +h: Nw.Task.words(own0, c, w, es, Ta.All(xs, zs), Nil{}, u, two, S.Cells{m, shown, notes, ss}, s)) ->
  Nw.Task.words(own0, c, w, Ta.Es(es, xs, a), zs, Nil{}, St.After(Done(b, q, g, t, mb, b3, b0, Sl.Slice.links(two), hp, tp, st, lm, nb, pc, fp, alt, sp, acc, ent, ent, join, spec, fc, ready, Rs.All(Rl.Ones(xs), Gr.U(Sl.Slice.links(two)), Gr.U(j), a, cs)), bs), two, S.Cells{mm, shown2, notes2, ss2}, s2):
  +lk = Sl.Slice.links(two)
  +o = S.Own.count(own0)
  +c1 = Rs.All(Rl.Ones(xs), Gr.U(lk), Gr.U(j), a, cs)
  +c2 = Kn.Over(Sp.Low(pc, fp, alt, sp, acc), Shc.Shown(b, q, g, t, mb, b3, b0, Gr.U(lk), hp, tp, st, lm, nb, c1))
  +v = St.After(Done(b, q, g, t, mb, b3, b0, lk, hp, tp, st, lm, nb, pc, fp, alt, sp, acc, ent, ent, join, spec, fc, ready, c1), bs)
  +sx = Sv.six(Gr.U(lk), ent, ent, join, spec, fc, ready, c2, bs, t1)
  +v20 = got20(v, Gr.U(lk), ent, ent, join, spec, fc, ready, sx)
  +v45 = got45(v, Gr.U(lk), ent, ent, join, spec, fc, ready, sx)
  +e8 = same(8n, b, q, g, t, mb, b3, b0, lk, hp, tp, st, lm, nb, pc, fp, alt, sp, acc, ent, ent, join, spec, fc, ready, c1, bs, k, {==}, t0, t1)
  Ta.words(own0, c, w, es, xs, a, zs, u, v, two, m, mm, shown, shown2, notes, notes2, ss, ss2, s, s2, Equal.trans(Maybe<&2, U32>, S.Link(v, two, 20), Some{ent}, S.Link(u, two, 20), v20, Equal.sym(Maybe<&2, U32>, S.Link(u, two, 20), Some{ent}, u20)), fc, got44(v, Gr.U(lk), ent, ent, join, spec, fc, ready, sx), mk,
    Equal.trans(Maybe<&2, U32>, S.Link(v, two, 45), Some{ent}, S.Link(u, two, 20), v45, Equal.sym(Maybe<&2, U32>, S.Link(u, two, 20), Some{ent}, u20)), le, fits, f,
    own(own0, xs, j, a, b, q, g, t, mb, b3, b0, two, hp, tp, st, lm, nb, pc, fp, alt, sp, acc, ent, ent, join, spec, fc, ready, cs, bs, k, l, (%ej : Gc.Le(o, _); K.le.add(o, Ta.Len(es))), t0, t1, ho),
    Lk.offers(Ta.Es(es, xs, a), o, 8n, two, c1, bs, v, le, e8, En.entries(es, xs, lk, o, j, a, cs, bs, k, ej, l, he)), jn(got21(v, Gr.U(lk), ent, ent, join, spec, fc, ready, sx)), Gv.later(own0, c, w, es, xs, zs, a, u, v, two, S.Cells{m, shown, notes, ss}, s, join, u21, got21(v, Gr.U(lk), ent, ent, join, spec, fc, ready, sx), fits, h), room, watch, h)
