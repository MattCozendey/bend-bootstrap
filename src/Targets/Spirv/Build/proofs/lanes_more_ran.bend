# The pass with Show, from the state of the lane
# ==============================================
#
# ran: the entries that the lane makes (Is of ./lanes_more_entries.bend), what Show reads and writes (Shown of ./lanes_more_shown.bend), and the run with the order of its stores (Passed of ./lanes_more_passed.bend).

import Base
import ./lanes_shows_asked.bend as Ak
import ./lanes_back_place.bend as Bpl
import ./lanes_flag_quiet.bend as Fq
import ../../Machine/group.bend as G
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/u32_group.bend as Gr
import ./lanes_holds.bend as H
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ./lanes_shows_late.bend as La
import ../../Link/proofs/rel.bend as Lr
import ../../Machine/proofs/lets.bend as Lt
import ./lanes_more_behind.bend as Mbh
import ./lanes_more_calls.bend as Mcs
import ./lanes_more_due.bend as Mdu
import ./lanes_more_entries.bend as Men
import ./lanes_more_late.bend as Mla
import ../../Model/shared/memory.bend as Mm
import ./lanes_make_numbers.bend as Mn
import ./lanes_more_passed.bend as Mpa
import ./lanes_more_places.bend as Mpx
import ./lanes_more_stand.bend as Msd
import ./lanes_more_shown.bend as Msh
import ./lanes_more_slots.bend as Msl
import ./lanes_more_soon.bend as Mso
import ./lanes_more_space.bend as Msp
import ./lanes_more_writes.bend as Mw
import ./lanes_shows_memory.bend as My
import ./lanes_more_zones.bend as Mz
import ./lanes_now.bend as N
import ./lanes_more_news.bend as Ne
import ./lanes_note_law.bend as Nl
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Shared/proofs/num.bend as Nu
import ./lanes_pieces.bend as P
import ./lanes_records_all.bend as Ra
import ./lanes_records_kept.bend as Rk
import ./lanes_records_links.bend as Rl
import ./lanes_records.bend as Rs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ./lanes_state.bend as S
import ./lanes_saved.bend as Saxx
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ssp
import ./lanes_steps.bend as T
import ./lanes_shows_tail.bend as Tax
import ../../Machine/proofs/top_twice.bend as Tw
import ../../Machine/proofs/writes.bend as W
import ./lanes_watch.bend as Wa

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def Es(+ps: Rs.Ones(), +xs: Rl.News(), +qs: Rs.Ones()) -> Rs.Ones():
  My.Es(ps, xs, qs)

def Own(+es: Rs.Ones(), +hp: Nat) -> H.Spots():
  Rk.All.notes(es, hp, Nil{})

def At(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +c: Nat, +y: Rt.Layout, +n: Lr.Nums, +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +q: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +nt: List<&2, S.Noted>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones()) -> Data:
  Gc.And(Men.Is(Msd.Z(y, n, st, ps, m0, shown, notes, ss, m, v, Mcs.Saved(two, v, ws, i, t, p, gg), q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds), Mcs.K0(own, es), nt, T.D(vs, G.Ripe()), c, xs, zs, ps2, qs),
    Gc.And(Gc.And(Msh.Shown(Es(ps2, xs, qs), two, vs, v, hp, Ne.Ba(bb), Gr.U(c)), Mz.All.cells(Es(ps2, xs, qs), hp, Saxx.Spots(Own(Es(ps2, xs, qs), hp)))), Mpa.Passed(l, Es(ps2, xs, qs), two, vs, v, bs, hp, bb, c, ws, p, gg, t, i)))

def Ran(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +c: Nat, +y: Rt.Layout, +n: Lr.Nums, +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +q: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +nt: List<&2, S.Noted>) -> Data:
  Hp.Ex(Rl.News(), xs => Hp.Ex(List<&2, S.Noted>, zs => Hp.Ex(Rs.Ones(), ps2 => Hp.Ex(Rs.Ones(), qs => At(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, c, y, n, st, ps, m0, shown, notes, ss, m, q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, nt, xs, zs, ps2, qs)))))

def is.at(+vs: Vs(), +i: U32, +rv: Lt.Room(vs), +o: Lt.Yes(Lt.Ok(i))) -> Tw.Is(vs, i, T.D(vs, i)):
  Mla.held(vs, vs, i, rv, o, {==})

def eight.le(+es: Rs.Ones(), +ln: {Nat.is_eq(List.length(&2, Rs.One, es), 8n) == True{} : Bool}) -> Gc.Le(List.length(&2, Rs.One, es), 8n):
  %Equal.sym(Nat, List.length(&2, Rs.One, es), 8n, K.eq.nat(List.length(&2, Rs.One, es), 8n, ln)) : Gc.Le(_, 8n)
  {==}

def cells(+es: Rs.Ones(), +hp: Nat, +q: Nat, +fq: Wa.Fits16(q), +ln: {Nat.is_eq(List.length(&2, Rs.One, es), 8n) == True{} : Bool}, +h48: Gc.Le(Nat.add(48n, hp), Mn.T(13n, q))) -> Mz.All.cells(es, hp, Saxx.Spots(Own(es, hp))):
  Wa.fst(Mz.All.cells(es, hp, Saxx.Spots(Own(es, hp))), P.Cover(Nil{}, Own(es, hp)), Mz.cells(es, Own(es, hp), hp, Nil{}, Bpl.bytes(q, Rs.All.end(es, hp), fq, K.le.trans(Rs.All.end(es, hp), Nat.add(48n, hp), Mn.T(13n, q), Msl.eight(es, hp, Msh.most(es, ln)), h48)), Mpx.cover.refl(Own(es, hp))))

def shown.of(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +c: Nat, +bb: Nat, +hp: Nat, +q: Nat, +es: Rs.Ones(), +ak: Ak.Asks(Gr.U(l), vs, bs), +yes: {Ak.Room(two, vs, v) == True{} : Bool}, +f16: Wa.Fits16(q), +pv: Wa.Pages(v, q), +h48: Gc.Le(Nat.add(48n, hp), Mn.T(13n, q)), +e16: {Ak.Reg(v, 16) == S.Bytes(hp) : U32}, +e54: {Ak.Reg(v, 54) == Ne.Ba(bb) : U32}, +he: Tw.Is(vs, G.Ent(), Gr.U(c)),
  +ln: {Nat.is_eq(List.length(&2, Rs.One, es), 8n) == True{} : Bool}, +fo: Rs.Found(es, 0, T.D(vs, G.Ripe()), Gr.U(c), Ne.Ba(bb), Nil{}, v, hp), r: Mcs.Pass(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg)) -> Msh.Shown(es, two, vs, v, hp, Ne.Ba(bb), Gr.U(c)):
  (((_, (+sz, _)), ((+rv, (_, (+hr, _))), _)), _) = r
  +bi = {Ra.big(v, q, f16, pv) : Rs.Big(v, Ra.Halves(q))}
  Msh.shown(es, ln, two, vs, v, hp, Ne.Ba(bb), T.D(vs, G.Ripe()), Gr.U(c), q, sz, rv, hr, bi, K.p2.snd({W.Size(v, 1) == Some{Gr.U(Ra.Halves(q))} : Maybe<&2, U32>}, {Nu.fits(Nm.n30(), Ra.Halves(q)) == True{} : Bool}, bi), h48, e16, is.at(vs, G.Ripe(), rv, {==}), he, e54, fo, yes, Gr.U(l), bs, ak)

def zero(+vs: Vs(), h: Mso.Said(vs)) -> {T.D(vs, G.Spec()) == 0 : U32}:
  (_, (+a, _)) = h
  a

def behind(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +c: Nat, +bb: Nat, +hp: Nat, +q: Nat, +es: Rs.Ones(), +ak: Ak.Asks(Gr.U(l), vs, bs), +f16: Wa.Fits16(q), +pv: Wa.Pages(v, q), +lg: Nl.Long(bb, q), +e54: {Ak.Reg(v, 54) == Ne.Ba(bb) : U32}, +he: Tw.Is(vs, G.Ent(), Gr.U(c)), +lc: Gc.Le(c, 24n), +sh: Msh.Shown(es, two, vs, v, hp, Ne.Ba(bb), Gr.U(c)), r: Mcs.Pass(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg)) -> Mbh.Behind(es, two, vs, v, hp, bb, c):
  (((_, (+sz, _)), ((+rv, (_, (+hr, _))), _)), _) = r
  Mbh.behind(es, two, vs, v, hp, bb, c, q, sz, rv, hr, he, lc, f16, pv, lg, e54, zero(vs, Mso.soon(Gr.U(l), vs, bs, rv, ak)), Wa.snd(Mdu.Goal(es, two, vs, v, hp, Ne.Ba(bb), Gr.U(c)), Msh.Words(es, two, vs, v, hp), sh))

def passed(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +c: Nat, +bb: Nat, +hp: Nat, +es: Rs.Ones(), +zs: Vs(), +la: La.Sets(La.Late.vars(), vs, zs), +ln: {Nat.is_eq(List.length(&2, Rs.One, es), 8n) == True{} : Bool}, +e2: Mw.Two(t, bb), +ce: Mz.All.cells(es, hp, Saxx.Spots(Own(es, hp))), +sh: Msh.Shown(es, two, vs, v, hp, Ne.Ba(bb), Gr.U(c)), +be: Mbh.Behind(es, two, vs, v, hp, bb, c), +r: Mcs.Pass(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg), f: Tax.Goes(Tax.End.code(), zs, ws, gg, Gr.U(i))) -> Mpa.Passed(l, es, two, vs, v, bs, hp, bb, c, ws, p, gg, t, i):
  (((+se, (+sz, +sm)), ((+rv, _), ((+lo, _), (+s0, _)))), (_, ((+tpu, (+wi, _)), (+qt, _)))) = r
  Mpa.passed(l, es, two, vs, v, bs, hp, bb, c, ws, zs, p, gg, t, i, se, sm, sz, rv, qt, s0, lo, wi, tpu, la, eight.le(es, ln), e2, Own(es, hp), ce, sh, be, f)

def room(+y: Rt.Layout, +l: Nat, +ss: List<&2, S.Lane>, +shown: H.Spots(), +q: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), h: Msp.Out(y, q, l, ss, shown, start, lim, bb, old, hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next, new, olds)) -> Gc.Le(Nat.add(48n, hp), Mn.T(13n, q)):
  match h:
    case Tuple{_, Tuple{Tuple{_, Tuple{Tuple{+h48, _}, _}}, _}}:
      h48

def end(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +c: Nat, +y: Rt.Layout, +n: Lr.Nums, +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +q: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +nt: List<&2, S.Noted>, +fs: Vs(), +la: La.Sets(La.Late.vars(), vs, fs), +ak: Ak.Asks(Gr.U(l), vs, bs), +f16: Wa.Fits16(q), +pv: Wa.Pages(v, q), +lg: Nl.Long(bb, q), +e2: Mw.Two(t, bb), +e54: {Ak.Reg(v, 54) == Ne.Ba(bb) : U32}, +he: Tw.Is(vs, G.Ent(), Gr.U(c)), +lc: Gc.Le(c, 24n), +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +is0: Men.Is(Msd.Z(y, n, st, ps, m0, shown, notes, ss, m, v, Mcs.Saved(two, v, ws, i, t, p, gg), q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds), Mcs.K0(own, es), nt, T.D(vs, G.Ripe()), c, xs, zs, ps2, qs), +ln: {Nat.is_eq(List.length(&2, Rs.One, Es(ps2, xs, qs)), 8n) == True{} : Bool}, +ce: Mz.All.cells(Es(ps2, xs, qs), hp, Saxx.Spots(Own(Es(ps2, xs, qs), hp))), +sh: Msh.Shown(Es(ps2, xs, qs), two, vs, v, hp, Ne.Ba(bb), Gr.U(c)), +r: Mcs.Pass(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg), f: Tax.Goes(Tax.End.code(), fs, ws, gg, Gr.U(i))) -> Ran(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, c, y, n, st, ps, m0, shown, notes, ss, m, q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, nt):
  (xs, (zs, (ps2, (qs, (is0, ((sh, ce), passed(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, c, bb, hp, Es(ps2, xs, qs), fs, la, ln, e2, ce, sh, behind(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, c, bb, hp, q, Es(ps2, xs, qs), ak, f16, pv, lg, e54, he, lc, sh, r), r, f)))))))

def enters(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +c: Nat, +y: Rt.Layout, +n: Lr.Nums, +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +q: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +nt: List<&2, S.Noted>, +fs: Vs(), +la: La.Sets(La.Late.vars(), vs, fs), +ak: Ak.Asks(Gr.U(l), vs, bs), +yes: {Ak.Room(two, vs, v) == True{} : Bool}, +f16: Wa.Fits16(q), +pv: Wa.Pages(v, q), +lg: Nl.Long(bb, q), +e2: Mw.Two(t, bb), +e16: {Ak.Reg(v, 16) == S.Bytes(hp) : U32}, +e54: {Ak.Reg(v, 54) == Ne.Ba(bb) : U32}, +he: Tw.Is(vs, G.Ent(), Gr.U(c)), +lc: Gc.Le(c, 24n), +h48: Gc.Le(Nat.add(48n, hp), Mn.T(13n, q)), +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +is0: Men.Is(Msd.Z(y, n, st, ps, m0, shown, notes, ss, m, v, Mcs.Saved(two, v, ws, i, t, p, gg), q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds), Mcs.K0(own, es), nt, T.D(vs, G.Ripe()), c, xs, zs, ps2, qs), +is1: Men.Is(Msd.Z(y, n, st, ps, m0, shown, notes, ss, m, v, Mcs.Saved(two, v, ws, i, t, p, gg), q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds), Mcs.K0(own, es), nt, T.D(vs, G.Ripe()), c, xs, zs, ps2, qs), +r: Mcs.Pass(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg), f: Tax.Goes(Tax.End.code(), fs, ws, gg, Gr.U(i))) -> Ran(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, c, y, n, st, ps, m0, shown, notes, ss, m, q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, nt):
  (_, ((+ln, _), (+fo, _))) = is1
  end(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, c, y, n, st, ps, m0, shown, notes, ss, m, q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, nt, fs, la, ak, f16, pv, lg, e2, e54, he, lc, xs, zs, ps2, qs, is0, ln, cells(Es(ps2, xs, qs), hp, q, f16, ln, h48), shown.of(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, c, bb, hp, q, Es(ps2, xs, qs), ak, yes, f16, pv, h48, e16, e54, he, ln, fo, r), r, f)

def entries(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +c: Nat, +y: Rt.Layout, +n: Lr.Nums, +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +q: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +nt: List<&2, S.Noted>, +fs: Vs(), +la: La.Sets(La.Late.vars(), vs, fs), +ak: Ak.Asks(Gr.U(l), vs, bs), +yes: {Ak.Room(two, vs, v) == True{} : Bool}, +f16: Wa.Fits16(q), +pv: Wa.Pages(v, q), +lg: Nl.Long(bb, q), +e2: Mw.Two(t, bb), +e16: {Ak.Reg(v, 16) == S.Bytes(hp) : U32}, +e54: {Ak.Reg(v, 54) == Ne.Ba(bb) : U32}, +he: Tw.Is(vs, G.Ent(), Gr.U(c)), +lc: Gc.Le(c, 24n), +h48: Gc.Le(Nat.add(48n, hp), Mn.T(13n, q)), +h: Men.Entries(Msd.Z(y, n, st, ps, m0, shown, notes, ss, m, v, Mcs.Saved(two, v, ws, i, t, p, gg), q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds), Mcs.K0(own, es), nt, T.D(vs, G.Ripe()), c), +r: Mcs.Pass(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg), f: Tax.Goes(Tax.End.code(), fs, ws, gg, Gr.U(i))) -> Ran(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, c, y, n, st, ps, m0, shown, notes, ss, m, q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, nt):
  match h:
    case Tuple{+xs, Tuple{+zs, Tuple{+ps2, Tuple{+qs, +is0}}}}:
      enters(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, c, y, n, st, ps, m0, shown, notes, ss, m, q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, nt, fs, la, ak, yes, f16, pv, lg, e2, e16, e54, he, lc, h48, xs, zs, ps2, qs, is0, is0, r, f)

# LEMMA
def ran(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +c: Nat, +y: Rt.Layout, +n: Lr.Nums, +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +q: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +nt: List<&2, S.Noted>, +fs: Vs(), +la: La.Sets(La.Late.vars(), vs, fs), +ak: Ak.Asks(Gr.U(l), vs, bs), +yes: {Ak.Room(two, vs, v) == True{} : Bool}, +f16: Wa.Fits16(q), +he: Tw.Is(vs, G.Ent(), Gr.U(c)), +lc: Gc.Le(c, 24n), +h: Mcs.Calls(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, c, y, n, st, ps, m0, shown, notes, ss, m, q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, nt), +r: Mcs.Pass(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg), f: Tax.Goes(Tax.End.code(), fs, ws, gg, Gr.U(i))) -> Ran(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, c, y, n, st, ps, m0, shown, notes, ss, m, q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, nt):
  (((+sf, +ou), ((+e16, _), (_, (_, +e54)))), ((+e2, (+pv, +lg)), (((_, (+l8, (_, +rp))), +ec), +hd))) = h
  entries(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, c, y, n, st, ps, m0, shown, notes, ss, m, q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, nt, fs, la, ak, yes, f16, pv, lg, e2, e16, e54, he, lc, room(y, l, ss, shown, q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, ou),
    Men.entries(Msd.Z(y, n, st, ps, m0, shown, notes, ss, m, v, Mcs.Saved(two, v, ws, i, t, p, gg), q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds), Mcs.K0(own, es), nt, T.D(vs, G.Ripe()), c, l8, Equal.sym(Nat, c, N.Task.count(own, es, nt), ec), lc, rp, sf, hd), r, f)
