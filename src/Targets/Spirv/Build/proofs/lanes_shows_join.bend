# lanes: from the call before a turn that shows to the call after it
# ==================================================================
#
# The join of the files lanes_shows_*.bend, for the buffers. cs: the words that the jump before it wrote; bs: the buffers as the pass found them. What the numbers of the space say comes from ./lanes_show_space.bend,
# ./lanes_shows_tight.bend and ./lanes_shows_pages.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ssp
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/stores.bend as St
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_links.bend as Ln
import ./lanes_words.bend as Lw
import ./lanes_watch.bend as Wa
import ./lanes_holds.bend as H
import ./lanes_show_code.bend as Sc
import ./lanes_show_space.bend as Ss
import ./lanes_records.bend as Rs
import ./lanes_records_links.bend as Rl
import ./lanes_records_all.bend as Ra
import ./lanes_show.bend as Shw
import ./lanes_shows_run.bend as Sr
import ./lanes_shows_state.bend as Sm
import ./lanes_shows_words.bend as Sw
import ./lanes_shows_holds.bend as Sh
import ./lanes_shows_call.bend as Ca

# all words that the turn writes are there
def there(+es: Rs.Ones(), +b: Bool, +q: Bool, +g: Bool, +t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +rel: U32, +a: Nat, +tp: U32, +st: U32, +lm: U32, +nb: U32, +cs: St.Stores(), +bs: Mm.Buffers, +qq: Nat, +fq: Wa.Fits16(qq), +pg: Wa.Pages(bs, qq), +pl: Sc.Places(bs, rel), +sl: Rs.Slots(es, 0, rel, bs, a, Ra.Halves(qq)), +th: St.There(cs, bs)) ->
  St.There(Sr.Words(es, b, q, g, t, m, b3, b0, rel, a, tp, st, lm, nb, cs), bs):
  +bg = Ra.big(bs, qq, fq, pg)
  Ss.shown.there(b, q, g, t, m, b3, b0, rel, S.Bytes(Rs.All.end(es, a)), tp, st, lm, nb, Rs.All(es, rel, 0, a, cs), bs, pl, Sr.there(es, rel, 0, a, cs, bs, Ra.Halves(qq), bg, Sm.big.fits(bs, Ra.Halves(qq), bg), Sr.place16(bs, rel, pl), sl, th))

def memory(+m: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +l: Nat, +c: Ssp.Call, +w: Nt.Wd, x: S.Cpu, +v: Mm.Buffers, +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, h: N.Call.at(n, ms, top, l, c, w, x, v, S.Cells{m, shown, notes, ss}, s)) -> Gc.And(Lw.Words(m, n, ms, v, 1, 0n), Ah.Flats(m, N.Pages.most())):
  match x h:
    case S.Cpu{+pc, +fp, +alt, +cp, +acc} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{wo, Tuple{_, Tuple{_, Tuple{_, Tuple{fl, _}}}}}}}}}}}}}:
      (wo, fl)

# LAW
def call(+es: Rs.Ones(), +b: Bool, +q: Bool, +g: Bool, +t: Bool, +mb: Bool, +b3: Bool, +b0: Bool, +lk: Nat, +a: Nat, +tp: U32, +st: U32, +lm: U32, +nb: U32, +cs: St.Stores(), +bs: Mm.Buffers, +qq: Nat, +ba: Nat, +j: Nat,
  +n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +two: Nat, +l: Nat, +c: Ssp.Call, +w: Nt.Wd, +x: S.Cpu, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +notes2: H.Spots(), +ss: List<&2, S.Lane>, +ss2: List<&2, S.Lane>, +s: S.Space, +t9: Nat, +hp2: Nat, +lm2: Nat, +base: Nat, +tp2: Nat, +en2: Nat, +next: Nt.Wd,
  +fq: Wa.Fits16(qq), +pg: Wa.Pages(bs, qq), +pl: Sc.Places(bs, Gr.U(lk)), +sl: Rs.Slots(es, 0, Gr.U(lk), bs, a, Ra.Halves(qq)), +th: St.There(cs, bs), +k: Rl.Links(lk), +by: Sc.Beyond(Gr.U(lk)), +ct: Gc.Le(Rl.Count(es), 8n), +ps: Ra.Pointers(es, n, ms, ba, m),
  +et: {two == Nat.double(top) : Nat}, +ej: {Nat.double(Ln.Halves(two)) == Nat.add(64n, j) : Nat}, +el: Gc.Le(Nat.add(64n, j), lk), +j2: Gc.Le(2n, j), +wide: Gc.Le(Gc.Tree.count(Ssp.Call.trees(c)), top), +a4: Gc.Le(4n, a), +f: H.Flat.none(m),
  +keeps: H.Keeps(m, S.Space.lay(s), shown, Ra.All.mem(es, a, ba, m, m), S.Space.lay(s), shown),
  cn: Ca.Count(l, St.After(Sr.Words(es, b, q, g, t, mb, b3, b0, Gr.U(lk), a, tp, st, lm, nb, cs), bs), St.After(cs, bs)),
  sp: S.Space.at(n, St.After(Sr.Words(es, b, q, g, t, mb, b3, b0, Gr.U(lk), a, tp, st, lm, nb, cs), bs), Shw.Space.slack(t9, hp2, lm2, base, tp2, en2, next)), ti: Gc.And(Gc.Le(hp2, lm2), Gc.Le(hp2, lm2)),
  sd: Ls.Has(n, Nt.Wd.adr{tp2}, St.After(Sr.Words(es, b, q, g, t, mb, b3, b0, Gr.U(lk), a, tp, st, lm, nb, cs), bs), 0, 28n),
  ar: S.Arrays.at(l, n, St.After(Sr.Words(es, b, q, g, t, mb, b3, b0, Gr.U(lk), a, tp, st, lm, nb, cs), bs), Ra.All.mem(es, a, ba, m, m), Shw.Space.slack(t9, hp2, lm2, base, tp2, en2, next)),
  lo: N.Helper.low(l, Shw.Space.slack(t9, hp2, lm2, base, tp2, en2, next)), +h: N.Call.at(n, ms, top, l, c, w, x, St.After(cs, bs), S.Cells{m, shown, notes, ss}, s)) ->
  N.Call.at(n, ms, top, l, c, w, x, St.After(Sr.Words(es, b, q, g, t, mb, b3, b0, Gr.U(lk), a, tp, st, lm, nb, cs), bs), S.Cells{Ra.All.mem(es, a, ba, m, m), H.Show.of(S.Space.lay(s), shown), notes2, ss2}, Shw.Space.slack(t9, hp2, lm2, base, tp2, en2, next)):
  +v = St.After(cs, bs)
  +u = St.After(Sr.Words(es, b, q, g, t, mb, b3, b0, Gr.U(lk), a, tp, st, lm, nb, cs), bs)
  +mm = Ra.All.mem(es, a, ba, m, m)
  +t1 = there(es, b, q, g, t, mb, b3, b0, Gr.U(lk), a, tp, st, lm, nb, cs, bs, qq, fq, pg, pl, sl, th)
  +old = {memory(m, n, ms, top, l, c, w, x, v, shown, notes, ss, s, h) : Gc.And(Lw.Words(m, n, ms, v, 1, 0n), Ah.Flats(m, N.Pages.most()))}
  Ca.call(n, ms, top, two, l, c, w, x, u, v, m, mm, shown, H.Show.of(S.Space.lay(s), shown), notes, notes2, ss, ss2, s, Shw.Space.slack(t9, hp2, lm2, base, tp2, en2, next), j, et, ej, j2, wide,
    Sw.slots(j, es, b, q, g, t, mb, b3, b0, lk, a, tp, st, lm, nb, cs, bs, k, ct, el, th, t1), Sw.lows(Sw.Regs(), es, b, q, g, t, mb, b3, b0, Gr.U(lk), a, tp, st, lm, nb, cs, bs, Ra.Halves(qq), by, sl, th, t1, Sw.regs.low()), cn,
    ws => ho => Sh.call(es, a, ba, m, S.Space.lay(s), shown, c, ws, a4, f, keeps, ho),
    Sm.words(es, b, q, g, t, mb, b3, b0, Gr.U(lk), a, tp, st, lm, nb, cs, bs, m, n, ms, qq, ba, pl, th, fq, pg, sl, ps, K.p2.fst(Lw.Words(m, n, ms, v, 1, 0n), Ah.Flats(m, N.Pages.most()), old)), sp, ti, ar,
    Sh.flats(m, mm, N.Pages.most(), Sh.flat(es, a, ba, m, a4), K.p2.snd(Lw.Words(m, n, ms, v, 1, 0n), Ah.Flats(m, N.Pages.most()), old)), Sh.flat.none(m, mm, Sh.flat(es, a, ba, m, a4), f), sd, lo, h)
