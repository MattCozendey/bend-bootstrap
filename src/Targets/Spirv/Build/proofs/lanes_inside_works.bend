# The lane works on behind a turn that leaves its links
# =====================================================
#
# What a lane has in its variables between two turns (Works of ./lanes_inside_law.bend) stays over a turn that sets other variables and leaves the links of its slice. LEMMA behind: the lane works on, or it has no time left and stops.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/floats/numbers.bend as Fn
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_lane.bend as L
import ./lanes_end_facts.bend as Ef
import ./lanes_known_on.bend as Ko
import ./lanes_knows_on.bend as Kn
import ./lanes_turn_last.bend as Tl
import ./lanes_inside_law.bend as I
import ./lanes_inside_links.bend as Il
import ./lanes_inside_phase.bend as Ph

def Vs() -> Data:
  List<&2, U32>

def Own.vars() -> Vs():
  [G.Stage(), G.Fail(), G.Late.var(), G.Aged(), G.Mode(), G.Ent(), G.Join()]

# what the turn must not set
def Clean(+js: Vs()) -> Data:
  Gc.And(Le.Yes(Ko.Free(Ko.Codes(), js)), Gc.And(Kn.Nos(Kn.Watch.vars(), js), Gc.And(Ph.Clean(js), Kn.Nos(Own.vars(), js))))

# what it leaves
def After(+ws: Vs(), +w: Mm.Buffers) -> Data:
  Gc.And(Gc.And(S.Vars.has(ws, G.Goes(), 0), S.Vars.has(ws, G.Again(), 0)), Gc.And(S.Control.is(w, 0, 0), Gc.Alt(S.Vars.has(ws, Ma.Run(), 1), S.Vars.has(ws, Ma.Run(), 0))))

def learns(+x: Me.St, +y: Me.St, +js: Vs(), +r: Le.Room(C.St.vs(x)), +j: J.Sets(C.St.vs(x), C.St.vs(y), js), n: Kn.Nos(Own.vars(), js), h: L.Learns(x)) -> L.Learns(y):
  match n h:
    case Tuple{_, Tuple{_, Tuple{+n1, _}}} Inl{a}:
      Inl{Kn.var(x, y, js, G.Late.var(), 0, r, j, n1, a)}
    case Tuple{_, Tuple{_, Tuple{+n1, _}}} Inr{Inl{a}}:
      Inr{Inl{Kn.var(x, y, js, G.Late.var(), 1, r, j, n1, a)}}
    case Tuple{_, Tuple{_, Tuple{+n1, Tuple{+n2, Tuple{+n3, Tuple{+n4, Tuple{+n5, _}}}}}}} Inr{Inr{Tuple{Tuple{a, b}, Tuple{c, Tuple{d, e}}}}}:
      Inr{Inr{((Kn.var(x, y, js, G.Late.var(), 2, r, j, n1, a), Kn.var(x, y, js, G.Aged(), 0, r, j, n2, b)), (Kn.var(x, y, js, G.Mode(), G.Mode.new(), r, j, n3, c), (Kn.var(x, y, js, G.Ent(), 0, r, j, n4, d), Kn.var(x, y, js, G.Join(), 0, r, j, n5, e))))}}

def banked(b: Bool, +vs: Vs(), h: S.Vars.has(vs, G.Bank(), Me.Bit(b))) -> Ko.Banked(vs):
  match b:
    case True{}:
      (1n, ({==}, h))
    case False{}:
      (0n, ({==}, h))

def no.fail(+js: Vs(), n: Kn.Nos(Own.vars(), js)) -> {Bt.Numbers.has(js, G.Fail()) == False{} : Bool}:
  (_, (a, _)) = n
  a

def ends(+h: L.Here, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +js: Vs(), +r: Le.Room(vs), +r2: Le.Room(ws), +lw: Tl.Long(Me.St{ws, cs}), +j: J.Sets(vs, ws, js), cl: Clean(js), +hr: S.Vars.has(vs, G.Rel(), Ko.Rel(L.Here.two(h))), +le: Gc.Le(U32.to_nat(T.D(vs, G.Fc())), 8n), +t: Il.Turn(L.Here.l(h), L.Here.two(h), vs, bs, ws, cs, v, w),
  a: After(ws, w), k: L.Knows(h, Me.St{vs, bs})) -> Kn.Ends(h, Me.St{ws, cs}):
  match cl a k:
    case Tuple{_, Tuple{_, Tuple{+cp, +no}}} Tuple{Tuple{z1, z2}, Tuple{+st, _}} Tuple{_, Tuple{_, Tuple{_, Tuple{f, Tuple{_, Tuple{_, Tuple{lr, Tuple{ep, Tuple{+ph, Tuple{so, Tuple{_, al}}}}}}}}}}}:
      +l = L.Here.l(h)
      +two = L.Here.two(h)
      (T.sets.stay(vs, ws, js, G.Fail(), 0, r, no.fail(js, no), j, f), (z1, (z2, (learns(Me.St{vs, bs}, Me.St{ws, cs}, js, r, j, no, lr), (Il.epoch(l, two, vs, bs, ws, cs, v, w, L.Turn.e(L.Here.t(h)), t, ep), (Ph.phase(l, two, vs, bs, ws, cs, v, w, js, r, r2, j, hr, le, t, cp, ph), (so,
        (Il.sound(l, two, vs, bs, ws, cs, v, w, lw, K.p2.fst(Ko.Passed(l, two, vs, bs, ws, cs, v, w), Il.Links(two, v, w), t), st), Il.alone(l, two, vs, bs, ws, cs, v, w, t, al)))))))))

# the machine stops when it has no time left
def stopped(+n: U32, +ws: Vs(), +cs: Mm.Buffers, h: S.Vars.has(ws, Ma.Run(), 0)) -> L.Stopped(n, Me.St{ws, cs}):
  h

def words(+l: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +t: Il.Turn(l, two, vs, bs, ws, cs, v, w), k: Gc.And(Ko.Reads(w, v, 0, 2), Sc.Buffer.same(w, v, 3))) -> Ko.Left(l, two, v, w):
  (a, b) = k
  Il.kept(l, two, v, w, (K.p2.snd(Ko.Passed(l, two, vs, bs, ws, cs, v, w), Il.Links(two, v, w), t), (a, b)))

def works(+h: L.Here, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +js: Vs(), +r: Le.Room(vs), +r2: Le.Room(ws), +j: J.Sets(vs, ws, js), cl: Clean(js), +t: Il.Turn(L.Here.l(h), L.Here.two(h), vs, bs, ws, cs, v, w), +pa: L.Pass(L.Here.n(h), Me.St{vs, bs}, Me.St{ws, cs}), +ru: S.Vars.has(ws, Ma.Run(), 1), +kn: L.Knows(h, Me.St{ws, cs}), k: I.Works(h, Me.St{vs, bs})) -> I.Works(h, Me.St{ws, cs}):
  match cl k:
    case Tuple{_, Tuple{no, Tuple{_, Tuple{+ns, _}}}} Tuple{s, Tuple{_, Tuple{_, Tuple{wa, bu}}}}:
      (T.sets.stay(vs, ws, js, G.Stage(), 0, r, ns, j, s), (ru, (kn, (Kn.watches(L.Here.n(h), Me.St{vs, bs}, Me.St{ws, cs}, js, r, j, no, pa, wa), Il.busy(L.Here.l(h), L.Here.two(h), vs, bs, ws, cs, v, w, t, bu)))))

def on(+h: L.Here, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +js: Vs(), +r: Le.Room(vs), +r2: Le.Room(ws), +j: J.Sets(vs, ws, js), +cl: Clean(js), +t: Il.Turn(L.Here.l(h), L.Here.two(h), vs, bs, ws, cs, v, w), +pa: L.Pass(L.Here.n(h), Me.St{vs, bs}, Me.St{ws, cs}), a: After(ws, w), +kn: L.Knows(h, Me.St{ws, cs}), k: I.Works(h, Me.St{vs, bs})) ->
  Gc.Alt(I.Works(h, Me.St{ws, cs}), L.Stopped(L.Here.n(h), Me.St{ws, cs})):
  match a:
    case Tuple{_, Tuple{_, Inl{+ru}}}:
      Inl{works(h, vs, bs, ws, cs, v, w, js, r, r2, j, cl, t, pa, ru, kn, k)}
    case Tuple{_, Tuple{_, Inr{+ru}}}:
      Inr{stopped(L.Here.n(h), ws, cs, ru)}

def both(+h: L.Here, +y: Me.St, kn: L.Knows(h, y)) -> Gc.And(L.Known(h, y), L.Stays(L.Lo.code(L.Here.l(h)), L.Here.n(h), y)):
  (a, (b, _)) = kn
  (a, b)

def known(+h: L.Here, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +js: Vs(), +r: Le.Room(vs), +r2: Le.Room(ws), +j: J.Sets(vs, ws, js), +f: Fn.Fits(Nat.add(Nat.mul(L.Here.l(h), Ko.Size(L.Here.two(h))), Ko.Size(L.Here.two(h)))), +fr: Le.Yes(Ko.Free(Ko.Codes(), js)), +hr: S.Vars.has(vs, G.Rel(), Ko.Rel(L.Here.two(h))), +hb: Ko.Banked(vs),
  +e: Ko.Left(L.Here.l(h), L.Here.two(h), v, w), +p: Ko.Passed(L.Here.l(h), L.Here.two(h), vs, bs, ws, cs, v, w), k: Gc.And(L.Known(h, Me.St{vs, bs}), L.Stays(L.Lo.code(L.Here.l(h)), L.Here.n(h), Me.St{vs, bs}))) -> Gc.And(L.Known(h, Me.St{ws, cs}), L.Stays(L.Lo.code(L.Here.l(h)), L.Here.n(h), Me.St{ws, cs})):
  (a, b) = k
  Ko.known(h, vs, bs, ws, cs, v, w, js, r, r2, j, f, fr, hr, hb, e, p, a, b)

def knows(+h: L.Here, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +js: Vs(), +r: Le.Room(vs), +r2: Le.Room(ws), +lw: Tl.Long(Me.St{ws, cs}), +j: J.Sets(vs, ws, js), +cl: Clean(js), +f: Fn.Fits(Nat.add(Nat.mul(L.Here.l(h), Ko.Size(L.Here.two(h))), Ko.Size(L.Here.two(h)))), +hr: S.Vars.has(vs, G.Rel(), Ko.Rel(L.Here.two(h))), +hb: Ko.Banked(vs),
  +le: Gc.Le(U32.to_nat(T.D(vs, G.Fc())), 8n), +t: Il.Turn(L.Here.l(h), L.Here.two(h), vs, bs, ws, cs, v, w), kw: Gc.And(Ko.Reads(w, v, 0, 2), Sc.Buffer.same(w, v, 3)), wn: L.Wants(L.Here.l(h), L.Here.two(h), Me.St{ws, cs}), a: After(ws, w), +k: L.Knows(h, Me.St{vs, bs})) -> L.Knows(h, Me.St{ws, cs}):
  Kn.merge(h, Me.St{ws, cs}, known(h, vs, bs, ws, cs, v, w, js, r, r2, j, f, K.p2.fst(Le.Yes(Ko.Free(Ko.Codes(), js)), Gc.And(Kn.Nos(Kn.Watch.vars(), js), Gc.And(Ph.Clean(js), Kn.Nos(Own.vars(), js))), cl), hr, hb, words(L.Here.l(h), L.Here.two(h), vs, bs, ws, cs, v, w, t, kw), K.p2.fst(Ko.Passed(L.Here.l(h), L.Here.two(h), vs, bs, ws, cs, v, w), Il.Links(L.Here.two(h), v, w), t), both(h, Me.St{vs, bs}, k)), wn, ends(h, vs, bs, ws, cs, v, w, js, r, r2, lw, j, cl, hr, le, t, a, k))

def had(+h: L.Here, +x: Me.St, k: I.Works(h, x)) -> L.Knows(h, x):
  (_, (_, (a, _))) = k
  a

# LEMMA. f: the slices fit. hr, hb: what the lane knows of its slice and its bank. le: at most 8 entries are offered
def behind(+h: L.Here, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +js: Vs(), +r: Le.Room(vs), +r2: Le.Room(ws), +lw: Tl.Long(Me.St{ws, cs}), +j: J.Sets(vs, ws, js), +cl: Clean(js), +f: Fn.Fits(Nat.add(Nat.mul(L.Here.l(h), Ko.Size(L.Here.two(h))), Ko.Size(L.Here.two(h)))), +hr: S.Vars.has(vs, G.Rel(), Ko.Rel(L.Here.two(h))), +hb: Ko.Banked(vs),
  +le: Gc.Le(U32.to_nat(T.D(vs, G.Fc())), 8n), +t: Il.Turn(L.Here.l(h), L.Here.two(h), vs, bs, ws, cs, v, w), kw: Gc.And(Ko.Reads(w, v, 0, 2), Sc.Buffer.same(w, v, 3)), wn: L.Wants(L.Here.l(h), L.Here.two(h), Me.St{ws, cs}), +a: After(ws, w), +pa: L.Pass(L.Here.n(h), Me.St{vs, bs}, Me.St{ws, cs}), +k: I.Works(h, Me.St{vs, bs})) -> I.Behind(h, Me.St{ws, cs}):
  +kn = {knows(h, vs, bs, ws, cs, v, w, js, r, r2, lw, j, cl, f, hr, hb, le, t, kw, wn, a, had(h, Me.St{vs, bs}, k)) : L.Knows(h, Me.St{ws, cs})}
  (both(h, Me.St{ws, cs}, kn), on(h, vs, bs, ws, cs, v, w, js, r, r2, j, cl, t, pa, a, kn, k))
