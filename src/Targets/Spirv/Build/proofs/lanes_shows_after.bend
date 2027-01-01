# lanes: a lane that shows goes from its call to its call
# =======================================================
#
# N.Call.at after a turn that shows, from N.Call.at before it, with all numbers. an: the answers to the questions of Show; rm: Roomy, the question before it. Two facts of the space are premises, as the text of the state
# does not say them: a nursery starts before its limit (inn), and a quarter of a nursery behind the limit is in 4 GB (hq). And H.Flat.none, for a helper.

import Base
import ../../../../Shared/proofs/kit.bend as K

import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ssp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/stores.bend as St
import ../../Link/proofs/rel.bend as Lr
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_links.bend as Ln
import ./lanes_words.bend as Lw
import ./lanes_watch.bend as Wa
import ./lanes_holds.bend as H
import ./lanes_make_numbers.bend as Mn
import ./lanes_show_code.bend as Sc
import ./lanes_show_space.bend as Ss
import ./lanes_show_room.bend as Rm
import ./lanes_records.bend as Rs
import ./lanes_records_kept.bend as Rk
import ./lanes_records_links.bend as Rl
import ./lanes_records_all.bend as Ra
import ./lanes_shows_run.bend as Sr
import ./lanes_shows_state.bend as Sm
import ./lanes_shows_call.bend as Ca
import ./lanes_shows_regs.bend as Re
import ./lanes_shows_space.bend as Sp
import ./lanes_shows_words.bend as Sw
import ./lanes_shows_tight.bend as Ti
import ./lanes_shows_join.bend as Jo

# the answers, with the numbers of the space. e: the free memory after the records
def Answers(+b: Bool, +q: Bool, +g: Bool, +t: Bool, +mb: Bool, +b3: Bool, +b0: Bool, +me: U32, +nd: U32, +sh: U32, +e: Nat, +l: Nat, +tp: Nat, +en: Nat, +al: U32, +st: Nat, +lm: Nat, +nb: U32) -> Data:
  Sc.Answers(b, q, g, t, mb, b3, b0, me, nd, sh, S.Bytes(e), S.Bytes(l), S.Bytes(tp), S.Bytes(en), al, S.Bytes(st), S.Bytes(lm), nb)

def in.room(+b: Bool, +q: Bool, +g: Bool, +t: Bool, +mb: Bool, +b3: Bool, +b0: Bool, +me: U32, +nd: U32, +sh: U32, +e: Nat, +l: Nat, +tp: Nat, +en: Nat, +al: U32, +st: Nat, +lm: Nat, +nb: U32, an: Answers(b, q, g, t, mb, b3, b0, me, nd, sh, e, l, tp, en, al, st, lm, nb)) ->
  K.P2({U32.is_eq(S.Bytes(l), S.Bytes(lm)) == b : Bool}, {Sc.Takes(me, Sc.Free(b, S.Bytes(e), S.Bytes(st)), S.Bytes(lm), S.Bytes(Ss.At(b, tp, e)), S.Bytes(en), nd, al, nb) == q : Bool}):
  ((x, (y, _)), _) = an
  (x, (%Ss.bytes.at(b, tp, e) : {Sc.Takes(me, Sc.Free(b, S.Bytes(e), S.Bytes(st)), S.Bytes(lm), _, S.Bytes(en), nd, al, nb) == q : Bool}; y))

# the parts of the call that are of the space
def Parts(+n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +s: S.Space) -> Data:
  K.P2(S.Space.at(n, v, s), N.Highs.zero(v))

def parts(+m: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +l: Nat, +c: Ssp.Call, +w: Nt.Wd, x: S.Cpu, +v: Mm.Buffers, +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, h: N.Call.at(n, ms, top, l, c, w, x, v, S.Cells{m, shown, notes, ss}, s)) -> Parts(n, ms, v, s):
  match x h:
    case S.Cpu{+pc, +fp, +alt, +cp, +acc} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{sp, Tuple{Tuple{_, Tuple{Tuple{hz, _}, _}}, _}}}}}}}}}}}:
      (sp, hz)

# LAW, for the slice of any lane. ar: the pages after the turn; cn: a helper counts none
def shows(+es: Rs.Ones(), +b: Bool, +q: Bool, +g: Bool, +t: Bool, +mb: Bool, +b3: Bool, +b0: Bool, +lk: Nat, +cs: St.Stores(), +bs: Mm.Buffers, +qq: Nat, +ba: Nat, +j: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +two: Nat, +l: Nat, +c: Ssp.Call, +w: Nt.Wd, +x: S.Cpu,
  +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +notes2: H.Spots(), +ss: List<&2, S.Lane>, +ss2: List<&2, S.Lane>, +hp: Nat, +lr: Nat, +old: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +st: Nat, +lm: Nat, +base: Nat, +y: S.Lay, +pu: Nat, +al: U32, +me: U32, +nd: U32, +sh: U32, +np: Nat, +nb: U32,
  +fq: Wa.Fits16(qq), +pg: Wa.Pages(bs, qq), +pl: Sc.Places(bs, Gr.U(lk)), +sl: Rs.Slots(es, 0, Gr.U(lk), bs, hp, Ra.Halves(qq)), +th: St.There(cs, bs), +k: Rl.Links(lk), +by: Sc.Beyond(Gr.U(lk)), +ct: Gc.Le(Rl.Count(es), 8n), +ps: Ra.Pointers(es, n, ms, ba, m),
  +et: {two == Nat.double(top) : Nat}, +ej: {Nat.double(Ln.Halves(two)) == Nat.add(64n, j) : Nat}, +el: Gc.Le(Nat.add(64n, j), lk), +j2: Gc.Le(2n, j), +wide: Gc.Le(Gc.Tree.count(Ssp.Call.trees(c)), top), +a4: Gc.Le(4n, hp), +f: H.Flat.none(m),
  +keeps: H.Keeps(m, y, shown, Ra.All.mem(es, hp, ba, m, m), y, shown), +nu: Rm.Nursery(nb, np), +qu: Ti.Quarter(nb, np),
  +ne: Re.Nears(hp, lr, old, fr, tp, en, st, lm, base), +nr: Mn.Near(Rs.All.end(es, hp)), +a6: Gc.Le(64n, hp), +nl: Mn.Near(lm), +inn: Ti.Inn(b, hp, st, lm), +le: Gc.Le(Rs.All.end(es, hp), Nat.add(48n, hp)),
  +far: Ss.Need(q, Ss.Far(np, Ss.At(b, tp, Rs.All.end(es, hp)))), +h32: S.Control.is(St.After(cs, bs), 32, Gr.U(pu)), +h34: S.Control.is(St.After(cs, bs), 34, al),
  +rm: {Bool.or(Bool.not(Sc.Tight(S.Bytes(lm), Sc.Free(b, S.Bytes(hp), S.Bytes(st)), nb)), Sc.Fits(me, S.Bytes(tp), S.Bytes(en), nd, al, nb)) == True{} : Bool}, +an: Answers(b, q, g, t, mb, b3, b0, me, nd, sh, Rs.All.end(es, hp), lr, tp, en, al, st, lm, nb),
  cn: Ca.Count(l, St.After(Sr.Words(es, b, q, g, t, mb, b3, b0, Gr.U(lk), hp, S.Bytes(tp), S.Bytes(st), S.Bytes(lm), nb, cs), bs), St.After(cs, bs)),
  ar: S.Arrays.at(l, n, St.After(Sr.Words(es, b, q, g, t, mb, b3, b0, Gr.U(lk), hp, S.Bytes(tp), S.Bytes(st), S.Bytes(lm), nb, cs), bs), Ra.All.mem(es, hp, ba, m, m), Ss.Showed(b, q, g, Sp.Tn(b, q, Rs.All.end(es, hp), tp, np), Rs.All.end(es, hp), st, lm, tp, en, base, np, next)),
  lo: N.Helper.low(l, Ss.Showed(b, q, g, Sp.Tn(b, q, Rs.All.end(es, hp), tp, np), Rs.All.end(es, hp), st, lm, tp, en, base, np, next)), +h: N.Call.at(n, ms, top, l, c, w, x, St.After(cs, bs), S.Cells{m, shown, notes, ss}, S.Space{st, lm, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, y})) ->
  N.Call.at(n, ms, top, l, c, w, x, St.After(Sr.Words(es, b, q, g, t, mb, b3, b0, Gr.U(lk), hp, S.Bytes(tp), S.Bytes(st), S.Bytes(lm), nb, cs), bs), S.Cells{Ra.All.mem(es, hp, ba, m, m), H.Show.of(y, shown), notes2, ss2},
    Ss.Showed(b, q, g, Sp.Tn(b, q, Rs.All.end(es, hp), tp, np), Rs.All.end(es, hp), st, lm, tp, en, base, np, next)):
  ((_, (_, (_, (_, +nt)))), (+nn, (+ns, (_, +nbs)))) = ne
  +v = St.After(cs, bs)
  +s = {S.Space{st, lm, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, y} : S.Space}
  +e = Rs.All.end(es, hp)
  +sz = Ra.Halves(qq)
  +pr = parts(m, n, ms, top, l, c, w, x, v, shown, notes, ss, s, h)
  +sa = K.p2.fst(S.Space.at(n, v, s), N.Highs.zero(v), pr)
  +as = in.room(b, q, g, t, mb, b3, b0, me, nd, sh, e, lr, tp, en, al, st, lm, nb, an)
  +t1 = Sr.there(es, Gr.U(lk), 0, hp, cs, bs, sz, Ra.big(bs, qq, fq, pg), Sm.big.fits(bs, sz, Ra.big(bs, qq, fq, pg)), Sr.place16(bs, Gr.U(lk), pl), sl, th)
  +tu = Jo.there(es, b, q, g, t, mb, b3, b0, Gr.U(lk), hp, S.Bytes(tp), S.Bytes(st), S.Bytes(lm), nb, cs, bs, qq, fq, pg, pl, sl, th)
  +hr = Re.regs(n, cs, bs, hp, lr, old, fr, to, tp, full, en, next, st, lm, base, y, Gr.U(pu), al, th, h32, h34, sa)
  Jo.call(es, b, q, g, t, mb, b3, b0, lk, hp, S.Bytes(tp), S.Bytes(st), S.Bytes(lm), nb, cs, bs, qq, ba, j, n, ms, top, two, l, c, w, x, m, shown, notes, notes2, ss, ss2, s,
    Sp.Tn(b, q, e, tp, np), Ss.Start(b, q, e, st, tp), Ss.Lim(b, q, e, tp, lm, np), base, Ss.Top(b, q, e, tp, np), Ss.End(b, q, g, e, tp, en, np), next, fq, pg, pl, sl, th, k, by, ct, ps, et, ej, el, j2, wide, a4, f, keeps, cn,
    Sp.space(es, b, q, g, t, mb, b3, b0, Gr.U(lk), cs, bs, sz, n, hp, lr, tp, en, pu, al, st, lm, base, np, nb, next, nu, K.p2.fst({U32.is_eq(S.Bytes(lr), S.Bytes(lm)) == b : Bool}, {Sc.Takes(me, Sc.Free(b, S.Bytes(e), S.Bytes(st)), S.Bytes(lm), S.Bytes(Ss.At(b, tp, e)), S.Bytes(en), nd, al, nb) == q : Bool}, as), by, pl, sl, t1, far, nr, ns, nl, nt, nn, nbs, hr,
      Re.rest(es, n, Gr.U(lk), cs, bs, sz, hp, lr, old, fr, to, tp, full, en, next, st, lm, base, y, th, t1, sl, Re.highs(n, cs, bs, hp, lr, old, fr, to, tp, full, en, next, st, lm, base, y, th, ne, sa), sa)),
    Ti.tight(b, q, me, hp, e, st, lm, tp, S.Bytes(en), nd, al, nb, np, qu, nl, a6, Rk.end.le(es, hp), le, inn, rm, K.p2.snd({U32.is_eq(S.Bytes(lr), S.Bytes(lm)) == b : Bool}, {Sc.Takes(me, Sc.Free(b, S.Bytes(e), S.Bytes(st)), S.Bytes(lm), S.Bytes(Ss.At(b, tp, e)), S.Bytes(en), nd, al, nb) == q : Bool}, as)),
    Sp.slide(es, b, q, g, t, mb, b3, b0, Gr.U(lk), cs, bs, n, hp, tp, S.Bytes(st), S.Bytes(lm), np, nb, nu, by, tu, far, nr, nt, Equal.trans(Maybe<&2, U32>, Me.Read(St.After(Sr.Words(es, b, q, g, t, mb, b3, b0, Gr.U(lk), hp, S.Bytes(tp), S.Bytes(st), S.Bytes(lm), nb, cs), bs), 0, 57), Me.Read(v, 0, 57), Some{0},
      K.p2.fst(Sw.Same(St.After(Sr.Words(es, b, q, g, t, mb, b3, b0, Gr.U(lk), hp, S.Bytes(tp), S.Bytes(st), S.Bytes(lm), nb, cs), bs), v, 57), Unit, Sw.lows([57], es, b, q, g, t, mb, b3, b0, Gr.U(lk), hp, S.Bytes(tp), S.Bytes(st), S.Bytes(lm), nb, cs, bs, sz, by, sl, th, tu, (((({==}, {==}), ({==}, {==})), {==}), Unit{}))), K.p2.snd(S.Space.at(n, v, s), N.Highs.zero(v), pr))), ar, lo, h)
