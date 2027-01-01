# roles: THE ROW OF A HELPER
# ==========================
#
# work_row_spec.bend says what is proven here: from what a helper has when its step starts, over all commands, to what goes on. The laws on Fun.submit and
# Fun.cancel are premises, one time for each command (Laws of help_rows.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Sm
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../../Compiler/Select/proofs/turn_spec.bend as Tn
import ../../../Pair/body.bend as B
import ../../../Pair/role.bend as Pr
import ../names.bend as Nm
import ../codec.bend as Cd
import ../slots.bend as Ss
import ../commands.bend as Cm
import ../main.bend as Ma
import ../worker.bend as Wk
import ./field_spec.bend as Fs
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./slots_number.bend as Nu
import ./row_bytes.bend as Rb
import ./talk_held.bend as H
import ./talk_slots.bend as Ts
import ./mark.bend as Mk
import ./state.bend as Sa
import ./work_row_spec.bend as W
import ./commands_held.bend as Hd
import ./commands_evict.bend as Ev
import ./help_state.bend as Cs
import ./help_slot.bend as Sl2
import ./help_block.bend as Bk
import ./help_handle.bend as Hh
import ./help_known.bend as Kn
import ../../../../Compiler/Runtime/proofs/gc_funs.bend as Fu
import ../../../Pair/partner.bend as Pa
import ./slots_free.bend as Fe
import ./says_row.bend as Sr
import ./queue_spec.bend as Q
import ./queue_laws.bend as Ql
import ./commands_kids.bend as Kd
import ./help_read.bend as Rd
import ./help_loop.bend as Lo
import ./help_commands.bend as Co
import ./help_evict.bend as Et
import ./help_queue.bend as Hq
import ./names_spec.bend as Ns
import ./read_words.bend as Rw
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ./help_submit.bend as Hs
import ./help_end.bend as He
import ../block.bend as Bl
import ../message.bend as Msg
import ../collect.bend as Col
import ./call_spec.bend as C
import ./help_rows.bend as Hr
import ../../../../Compiler/Select/proofs/turn_begin.bend as Tb
import ../../../../Compiler/Runtime/proofs/gc_new.bend as Gn
import ../../../../Compiler/Runtime/proofs/gc_cells.bend as Ce
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ./help_linked.bend as Hl
import ./help_entry.bend as He2
import ../../../Pair/Model/impl.bend as FP
import ../../../../Compiler/Flow/spec.bend as Fw
import ./main_row_spec.bend as Mr

# The helper
# ----------

def Sof(+y: Rt.Layout, +y2: Rt.Layout, +lq: Gc.Lim, +max: Nat, +gs: List<&2, Nt.Fun>, +b: Nat, +cs: Cs.Cuts(), +ns: Nm.Names, +us2: List<&2, B.Func>, +eng: Hp.Eng, +end: Nat, +a: Nat, +all: Fs.Bytes()) -> Lo.Sta:
  Lo.S{b, gs, ns, us2, cs, Rt.Layout.start(y), Hq.N(), Nu.Room(), y2, lq, max, eng, a, end, all}

def room.le(r: Gc.Regs, +n: Nat, h: Gc.Regs.room(r, n)) -> Gc.Le(Nat.add(n, Gc.Regs.hp(r)), Hp.Regs.lim(r)):
  match r h:
    case Gc.Regs{_, _, _, _, _, _, _, _} h: h

def words.some(n: Nat, h: Gc.Le(1n, n)) -> Gc.Le(1n, Nt.Byte.words(n)):
  match n h:
    case 0n h: K.ff(Gc.Le(1n, Nt.Byte.words(0n)), h)
    case 1n _: {==}
    case 2n _: {==}
    case 3n _: {==}
    case 4n _: {==}
    case 5n _: {==}
    case 6n _: {==}
    case 7n _: {==}
    case 8n+(+p) _: K.le.of_zero(Nt.Byte.words(p))

def fine.of(+y: Rt.Layout, +y2: Rt.Layout, +lq: Gc.Lim, +max: Nat, +gs: List<&2, Nt.Fun>, +b: Nat, +cs: Cs.Cuts(), +ns: Nm.Names, +us2: List<&2, B.Func>, +eng: Hp.Eng, +a: Nat, +all: Fs.Bytes(), +g: Gc.Regs, +new: Cs.Spots(), +old: Cs.Spots(), +le40: Gc.Le(40n, Rt.Layout.start(y)), +lf: Gc.Layout.fine(y2), +e3: {Rt.Layout.start(y2) == Nat.add(Hq.N(), Nat.add(Rt.Layout.start(y), Hq.N())) : Nat}, +live: Hp.Live(y2, lq, max, g, eng, new, old),
  +sa: Gc.Le(Rt.Layout.start(y2), a), +up: Gc.Le(Nat.add(Nt.Byte.words(By.len(all)), a), Gc.Regs.hp(g)), +some: Gc.Le(1n, By.len(all)), +room: Gc.Le(Gc.Regs.hp(g), Hp.Regs.lim(g)), +sp: Lo.Spans(g, eng)) -> Lo.Fine(Sof(y, y2, lq, max, gs, b, cs, ns, us2, eng, Gc.Regs.end(g), a, all), g):
  +end = Gc.Regs.end(g)
  +st = Rt.Layout.start(y)
  +c = Hq.N()
  +top = Nat.add(c, Nat.add(st, c))
  +j = Nt.Byte.words(By.len(all))
  +hp = Gc.Regs.hp(g)
  +po = {Rw.end.of(g, new, old, y2, lq, max, eng, live) : Gc.And({end == Nat.mul(Hp.Eng.pages(eng), Nt.Page.words()) : Nat}, Ft.Cap(Gc.Pages.most(), end))}
  +ep = {L.fst({end == Nat.mul(Hp.Eng.pages(eng), Nt.Page.words()) : Nat}, Ft.Cap(Gc.Pages.most(), end), po) : {end == Nat.mul(Hp.Eng.pages(eng), Nt.Page.words()) : Nat}}
  +cap = {L.snd({end == Nat.mul(Hp.Eng.pages(eng), Nt.Page.words()) : Nat}, Ft.Cap(Gc.Pages.most(), end), po) : Ft.Cap(Gc.Pages.most(), end)}
  +t2 = {L.le.eq(top, Rt.Layout.start(y2), Equal.sym(Nat, Rt.Layout.start(y2), top, e3)) : Gc.Le(top, Rt.Layout.start(y2))}
  +ta = {K.le.trans(top, Rt.Layout.start(y2), a, t2, sa) : Gc.Le(top, a)}
  +me = {L.snd(Gc.Le(4n, end), Gc.Le(Hp.Regs.most(y2, g), end), Ce.end.of(y2, lf, g, new, old, Wr.live.fit(y2, lq, max, g, eng, new, old, live))) : Gc.Le(Hp.Regs.most(y2, g), end)}
  +he = {K.le.trans(hp, Hp.Regs.lim(g), end, room, K.le.trans(Hp.Regs.lim(g), Hp.Regs.most(y2, g), end, Bk.lim.most(y2, g), me)) : Gc.Le(hp, end)}
  +je = {K.le.trans(Nat.add(j, a), hp, end, up, he) : Gc.Le(Nat.add(j, a), end)}
  +ae = {K.le.trans(a, Nat.add(j, a), end, L.le.up(j, a), je) : Gc.Le(a, end)}
  +sta = {Kd.past.low(st, c, a, ta) : Gc.Le(st, a)}
  +a40 = {K.le.trans(40n, st, a, le40, sta) : Gc.Le(40n, a)}
  +one = {K.le.trans(1n+Rt.Layout.start(y2), 1n+a, hp, sa, K.le.trans(1n+a, Nat.add(j, a), hp, L.le.both(1n, j, a, a, words.some(By.len(all), some), K.le.refl(a)), up)) : Gc.Le(1n+Rt.Layout.start(y2), hp)}
  ((le40, sp), ((lf, (t2, K.le.trans(top, Rt.Layout.start(y2), Rt.Layout.old(y2), t2, K.le.add(Rt.Layout.start(y2), Rt.Layout.nursery(y2))))), (({==}, {==}), ((ep, (cap, (K.le.trans(32n, 40n, st, {==}, le40), K.le.trans(top, a, end, ta, ae)))),
    ((ep, (cap, (K.le.trans(2n, 40n, a, {==}, a40), je))), (ta, (up, one)))))))

# When the step starts
# --------------------

def Begin(+s: Lo.Sta, +g: Gc.Regs, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +t: Pr.Talk, +run: List<&2, H.Call>, +c: Sa.Stop, +bs: List<&2, Fl.Block>, +us: Pr.Table(Pa.Offer)) -> Data:
  Hp.Ex(H.Nexts(), qs => Hp.Ex(H.Seens(), ss => Hp.Ex(T.Slots(), xs => Gc.And(Lo.Loop(s, He2.P0(m, run, c), He2.D1(g, m, new, old, ss, xs), t, run, c, qs), Gc.And(Sa.Stop.fine(run, c, Lo.S.cs(s), bs, us), Sa.Made.at(run, Sm.Here{m, g, Lo.S.g(s), new, old}))))))

# the slots do not change with the bottom frame
def table.bottom(+ss: H.Seens(), +xs: T.Slots(), +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +a: Nat, +c: Nat, +lo: Gc.Le(40n, a), +k: Ah.Keeps(m, new, old, He2.Nm(m), new, old), h: H.Table(ss, xs, m, new, old, a, c)) -> H.Table(ss, xs, He2.Nm(m), new, old, a, c):
  match h:
    case Tuple{Tuple{hu, Tuple{+hc, hs}}, Tuple{g, d}}:
      +n = T.Len(xs)
      +m1 = {Nt.Wds.set(m, 2n, He2.Hdr()) : T.Mem()}
      +ac = Nat.add(a, c)
      +v4 = {K.le.trans(4n, 40n, a, {==}, lo) : Gc.Le(4n, a)}
      +w4 = {K.le.trans(4n, a, ac, v4, K.le.add(a, c)) : Gc.Le(4n, ac)}
      +v3 = {K.le.trans(3n, 4n, a, {==}, v4) : Gc.Le(3n, a)}
      +w3 = {K.le.trans(3n, 4n, ac, {==}, w4) : Gc.Le(3n, ac)}
      ((Equal.trans(Nt.Wd, Nt.Mem.get(He2.Nm(m), 31n), Nt.Mem.get(m, 31n), Nt.Wd.num{n}, He2.past.get(m, 31n, {==}, {==}), hu), (hc, T.has.keep(xs, m1, 3n, Nt.Wd.none{}, a, ac, Inl{v4}, Inl{w4}, T.has.keep(xs, m, 2n, He2.Hdr(), a, ac, Inl{v3}, Inl{w3}, hs)))),
        (Ts.gaps.keep(xs, m1, 3n, Nt.Wd.none{}, ac, Inl{w4}, Ts.gaps.keep(xs, m, 2n, He2.Hdr(), ac, Inl{w3}, g)), Ts.held.keep(ss, xs, m, new, old, He2.Nm(m), new, old, k, d)))

def table.nil(+m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +a: Nat, +c: Nat, h: H.Table(Nil{}, Nil{}, m, new, old, a, c)) -> H.Table(Nil{}, Nil{}, He2.Nm(m), new, old, a, c):
  match h:
    case Tuple{Tuple{hu, Tuple{+hc, _}}, _}: ((Equal.trans(Nt.Wd, Nt.Mem.get(He2.Nm(m), 31n), Nt.Mem.get(m, 31n), Nt.Wd.num{0n}, He2.past.get(m, 31n, {==}, {==}), hu), (hc, Unit{})), (Unit{}, Unit{}))

# between two steps
def rests.begin(+s: Lo.Sta, +g: Gc.Regs, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +t: Pr.Talk, +run: List<&2, H.Call>, +c: Sa.Stop, +qs: H.Nexts(), +bs: List<&2, Fl.Block>, +us: Pr.Table(Pa.Offer), +fine: Lo.Fine(s, g), +row: By.words(Lo.S.all(s), m, Lo.S.e(s)), +talk: Sa.Work.talk(t), +ss: H.Seens(), +xs: T.Slots(),
  +tb: H.Table(ss, xs, m, new, old, Lo.S.a(s), Lo.S.c(s)), +has: H.Worker.has(t, Lo.S.cs(s), run, Nil{}, qs, ss, m), +sf: Sa.Stop.fine(run, c, Lo.S.cs(s), bs, us), +live: Hp.Live(Lo.S.y(s), Lo.S.l(s), Lo.S.max(s), g, Lo.S.g(s), new, old), +flats: Ah.Flats(m, Lo.S.max(s)),
  +next: Ah.Holds(Sa.Stop.tree(Lo.S.b(s), c), m, new, old, Mk.Regs.next(g)), +bot: Ah.Holds(Re.Frames.tree(Nil{}), m, new, old, Tn.Turn.frame()), +ep: {Lo.S.end(s) == Nat.mul(Hp.Eng.pages(Lo.S.g(s)), Nt.Page.words()) : Nat}, +l4: Gc.Le(4n, Lo.S.end(s)), +e4: Gc.Le(4n, Lo.S.e(s)), +ma: Sa.Made.at(run, Sm.Here{m, g, Lo.S.g(s), new, old})) -> Begin(s, g, m, new, old, t, run, c, bs, us):
  +x = {Lo.Env(s, g, m, new, old, ss) : Cs.Env}
  +k = {He2.bottom.keeps(Lo.S.y(s), Cs.fine.layout(x, Lo.fine.env(s, g, m, new, old, ss, fine)), Lo.S.l(s), Lo.S.max(s), m, g, Lo.S.g(s), new, old, live, bot, Lo.S.end(s), ep, l4) : Ah.Keeps(m, new, old, He2.Nm(m), new, old)}
  (qs, (ss, (xs, (He2.first(s, g, m, new, old, ss, xs, t, run, c, qs, fine, live, flats, row, e4, table.bottom(ss, xs, m, new, old, Lo.S.a(s), Lo.S.c(s), Lo.fine.low(s, g, fine), k, tb), has, talk, Ah.keep(Sa.Stop.tree(Lo.S.b(s), c), m, new, old, He2.Nm(m), new, old, k, Mk.Regs.next(g), next)), (sf, ma)))))

def new.has(t: Pr.Talk, +cs: Cs.Cuts(), +m: T.Mem(), +g0: {Pr.Talk.got(t) == Nil{} : Pr.Blocks()}, o0: Hr.open.nil(t), +b0: {Nt.Mem.get(m, Wk.Busy.at()) == Nt.Wd.num{0n} : Nt.Wd}, +f0: {Nt.Mem.get(m, Wk.First.at()) == Nt.Wd.num{0n} : Nt.Wd}) -> H.Worker.has(t, cs, Nil{}, Nil{}, Nil{}, Nil{}, m):
  match t g0 o0:
    case Pr.Talk{+got, _, _, _, _, _, _, _} +g0 o0:
      ((%Equal.sym(Pr.Blocks(), got, Nil{}, g0) : H.Got.seen(_, cs, Nil{}); Unit{}), ((o0, {==}), ((b0, (f0, Unit{})), ((Unit{}, Unit{}), (Unit{}, Unit{})))))

# before the first row
def new.begin(+s: Lo.Sta, +g: Gc.Regs, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +t: Pr.Talk, +run: List<&2, H.Call>, +c: Sa.Stop, +bs: List<&2, Fl.Block>, +us: Pr.Table(Pa.Offer), +fine: Lo.Fine(s, g), +row: By.words(Lo.S.all(s), m, Lo.S.e(s)), +talk: Sa.Work.talk(t), +er: {run == Nil{} : List<&2, H.Call>}, +ec: {c == Sa.Stop.none{} : Sa.Stop},
  +g0: {Pr.Talk.got(t) == Nil{} : Pr.Blocks()}, +o0: Hr.open.nil(t), +tb: H.Table(Nil{}, Nil{}, m, new, old, Lo.S.a(s), Lo.S.c(s)), +b0: {Nt.Mem.get(m, Wk.Busy.at()) == Nt.Wd.num{0n} : Nt.Wd}, +f0: {Nt.Mem.get(m, Wk.First.at()) == Nt.Wd.num{0n} : Nt.Wd},
  +live: Hp.Live(Lo.S.y(s), Lo.S.l(s), Lo.S.max(s), g, Lo.S.g(s), new, old), +flats: Ah.Flats(m, Lo.S.max(s)), +nx: {Mk.Regs.next(g) == Nt.Wd.nil{} : Nt.Wd}, +e4: Gc.Le(4n, Lo.S.e(s))) -> Begin(s, g, m, new, old, t, run, c, bs, us):
  %Equal.sym(List<&2, H.Call>, run, Nil{}, er) : Begin(s, g, m, new, old, t, _, c, bs, us)
  %Equal.sym(Sa.Stop, c, Sa.Stop.none{}, ec) : Begin(s, g, m, new, old, t, Nil{}, _, bs, us)
  (Nil{}, (Nil{}, (Nil{}, (He2.first(s, g, m, new, old, Nil{}, Nil{}, t, Nil{}, Sa.Stop.none{}, Nil{}, fine, live, flats, row, e4, table.nil(m, new, old, Lo.S.a(s), Lo.S.c(s), tb), new.has(t, Lo.S.cs(s), m, g0, o0, b0, f0), talk,
    (%Equal.sym(Nt.Wd, Mk.Regs.next(g), Nt.Wd.nil{}, nx) : Ah.Holds(Sa.Stop.tree(Lo.S.b(s), Sa.Stop.none{}), He2.Nm(m), new, old, _); Inl{({==}, {==})})), (Unit{}, Unit{})))))

# What goes on
# ------------

def resume.zero(+n: Nat, +b: Nat, +gs: List<&2, Nt.Fun>, +lt: Gc.Lt(n, Wk.Words.most()), h: Gc.Funs.in(Wk.Funs.resume(Wk.Words.most(), b, 0n), gs)) -> {Nt.Fun.find(gs, Nt.Fn.rt{Wk.Code.resume(b, n)}) == Some{Wk.Fun.resume(b, n)} : Maybe<&2, Nt.Fun>}:
  %K.add.zero(n) : {Nt.Fun.find(gs, Nt.Fn.rt{Wk.Code.resume(b, _)}) == Some{Wk.Fun.resume(b, _)} : Maybe<&2, Nt.Fun>}
  Hl.resume.at(Wk.Words.most(), n, b, 0n, gs, K.lt.le(n, Wk.Words.most(), lt), h)

def resumes.of(+s: Lo.Sta, run: List<&2, H.Call>, c: Sa.Stop, +cs: Cs.Cuts(), +bs: List<&2, Fl.Block>, +us: Pr.Table(Pa.Offer), h: Sa.Stop.fine(run, c, cs, bs, us), hs: Gc.Funs.in(Wk.Funs.resume(Wk.Words.most(), Lo.S.b(s), 0n), Lo.S.gs(s))) -> He.Resumes(s, c):
  match run c h:
    case Nil{} Sa.Stop.none{} _: Unit{}
    case Nil{} Sa.Stop.next{} _: resume.zero(0n, Lo.S.b(s), Lo.S.gs(s), {==}, hs)
    case Nil{} Sa.Stop.refused{} e: Empty.absurd(He.Resumes(s, Sa.Stop.refused{}), e)
    case Nil{} Sa.Stop.at{+d} e: Empty.absurd(He.Resumes(s, Sa.Stop.at{d}), e)
    case Con{H.Call{_, _}, Nil{}} Sa.Stop.none{} e: Empty.absurd(He.Resumes(s, Sa.Stop.none{}), e)
    case Con{H.Call{_, _}, Nil{}} Sa.Stop.next{} e: Empty.absurd(He.Resumes(s, Sa.Stop.next{}), e)
    case Con{H.Call{_, _}, Nil{}} Sa.Stop.refused{} _: resume.zero(2n, Lo.S.b(s), Lo.S.gs(s), {==}, hs)
    case Con{H.Call{_, _}, Nil{}} Sa.Stop.at{+d} Tuple{_, +lt}: resume.zero(Gc.Tree.count(Sm.Call.trees(d)), Lo.S.b(s), Lo.S.gs(s), lt, hs)
    case Con{H.Call{_, _}, Con{_, _}} Sa.Stop.none{} e: Empty.absurd(He.Resumes(s, Sa.Stop.none{}), e)
    case Con{H.Call{_, _}, Con{_, _}} Sa.Stop.next{} e: Empty.absurd(He.Resumes(s, Sa.Stop.next{}), e)
    case Con{H.Call{_, _}, Con{_, _}} Sa.Stop.refused{} e: Empty.absurd(He.Resumes(s, Sa.Stop.refused{}), e)
    case Con{H.Call{_, _}, Con{_, _}} Sa.Stop.at{+d} e: Empty.absurd(He.Resumes(s, Sa.Stop.at{d}), e)

def stop.stays(+run: List<&2, H.Call>, +c: Sa.Stop, +run2: List<&2, H.Call>, +c2: Sa.Stop, +cs: Cs.Cuts(), +bs: List<&2, Fl.Block>, +us: Pr.Table(Pa.Offer), h: Sa.Stop.fine(run, c, cs, bs, us), k: W.Run.stays(run, c, run2, c2)) -> Sa.Stop.fine(run2, c2, cs, bs, us):
  match k:
    case Inl{Tuple{+e, +f}}:
      %Equal.sym(List<&2, H.Call>, run2, run, e) : Sa.Stop.fine(_, c2, cs, bs, us)
      %Equal.sym(Sa.Stop, c2, c, f) : Sa.Stop.fine(run, _, cs, bs, us)
      h
    case Inr{Tuple{+e, +f}}:
      %Equal.sym(List<&2, H.Call>, run2, Nil{}, e) : Sa.Stop.fine(_, c2, cs, bs, us)
      %Equal.sym(Sa.Stop, c2, Sa.Stop.none{}, f) : Sa.Stop.fine(Nil{}, _, cs, bs, us)
      Unit{}

# the registers then
def G2(+r: Gc.Regs, +h: Nat) -> Gc.Regs:
  Hp.Regs.at(Hp.Regs.keep(r, Nt.Wd.nil{}), h)

def room.keep(r: Gc.Regs, +h: Nat, le: Gc.Le(Nat.add(0n, h), Hp.Regs.lim(r))) -> Gc.Regs.room(G2(r, h), 0n):
  match r le:
    case Gc.Regs{_, _, _, _, _, _, _, _} le: le

def nil.keep(r: Gc.Regs, +h: Nat) -> {Mk.Regs.next(G2(r, h)) == Nt.Wd.nil{} : Nt.Wd}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}: {==}

def spans.keep(r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +eng: Hp.Eng, sp: Lo.Spans(r, eng)) -> Sa.Spans.at(Sm.Here{m, G2(r, h), eng, new, old}):
  match r sp:
    case Gc.Regs{_, _, _, _, _, _, _, _} sp: sp

def spans.regs(g: Gc.Regs, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +eng: Hp.Eng, sp: Sa.Spans.at(Sm.Here{m, g, eng, new, old})) -> Lo.Spans(g, eng):
  match g sp:
    case Gc.Regs{_, _, _, _, _, _, _, _} sp: sp

def Kh(+r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +eng: Hp.Eng) -> Sm.Here:
  Sm.Here{m, G2(r, h), eng, new, old}

def begins.starts(c: Sa.Stop, +s: Lo.Sta, +x: Sm.Fix, +sl: Ss.Slots, +qp: Fw.Prog, +r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +f: Nat, +e: Nt.Res, b: He.Begins(s, Lo.D{r, h, m, new, old, ss, xs}, c, f, e)) ->
  W.Starts(Sa.Role{x, Lo.S.gs(s), Lo.S.b(s), sl, Lo.S.cs(s), qp}, c, Kh(r, h, m, new, old, Lo.S.g(s)), f, e):
  match c b:
    case Sa.Stop.none{} Tuple{_, k}: k
    case Sa.Stop.next{} Tuple{_, Tuple{+ba, k}}: ((%Equal.sym(Nat, Gc.Regs.hp(G2(r, h)), h, Cs.hp.at(Hp.Regs.keep(r, Nt.Wd.nil{}), h)) : {Nt.Mem.get(m, Wk.Base.at()) == Nt.Wd.adr{_} : Nt.Wd}; ba), k)
    case Sa.Stop.refused{} Tuple{_, Tuple{+ba, k}}: ((%Equal.sym(Nat, Gc.Regs.hp(G2(r, h)), h, Cs.hp.at(Hp.Regs.keep(r, Nt.Wd.nil{}), h)) : {Nt.Mem.get(m, Wk.Base.at()) == Nt.Wd.adr{_} : Nt.Wd}; ba), k)
    case Sa.Stop.at{+d} Tuple{_, Tuple{+ba, k}}: ((%Equal.sym(Nat, Gc.Regs.hp(G2(r, h)), h, Cs.hp.at(Hp.Regs.keep(r, Nt.Wd.nil{}), h)) : {Nt.Mem.get(m, Wk.Base.at()) == Nt.Wd.adr{_} : Nt.Wd}; ba), k)

def begins.counts(c: Sa.Stop, +s: Lo.Sta, +r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +f: Nat, +e: Nt.Res, b: He.Begins(s, Lo.D{r, h, m, new, old, ss, xs}, c, f, e)) -> He.Counts(m):
  match c b:
    case Sa.Stop.none{} Tuple{k, _}: k
    case Sa.Stop.next{} Tuple{k, _}: k
    case Sa.Stop.refused{} Tuple{k, _}: k
    case Sa.Stop.at{_} Tuple{k, _}: k

def roots.bottom(+b: Nat, +c: Sa.Stop, +r: Gc.Regs, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), h: Lo.Roots(b, c, r, m, new, old)) -> Ah.Holds(Re.Frames.tree(Nil{}), m, new, old, Tn.Turn.frame()): (x, _) = h; x

def made.move(run: List<&2, H.Call>, +h: Sm.Here, +m2: T.Mem(), +g2: Gc.Regs, +e2: Hp.Eng, +n2: Cs.Spots(), +o2: Cs.Spots(), +e: Mr.Low.stays(h, Sm.Here{m2, g2, e2, n2, o2}, Wk.Made.at()), d: Sa.Made.at(run, h)) -> Sa.Made.at(run, Sm.Here{m2, g2, e2, n2, o2}):
  match run h e d:
    case Nil{} _ _ _: Unit{}
    case Con{_, _} Sm.Here{+m, _, _, _, _} +e Tuple{+k, Tuple{+f, +le}}: (k, (Equal.trans(Nt.Wd, Nt.Mem.get(m2, Wk.Made.at()), Nt.Mem.get(m, Wk.Made.at()), Nt.Wd.num{k}, e, f), le))

def made.stays(+run: List<&2, H.Call>, +c: Sa.Stop, +run2: List<&2, H.Call>, +c2: Sa.Stop, +h: Sm.Here, k: W.Run.stays(run, c, run2, c2), d: Sa.Made.at(run, h)) -> Sa.Made.at(run2, h):
  match k:
    case Inl{Tuple{+e, _}}: (%Equal.sym(List<&2, H.Call>, run2, run, e) : Sa.Made.at(_, h); d)
    case Inr{Tuple{+e, _}}: (%Equal.sym(List<&2, H.Call>, run2, Nil{}, e) : Sa.Made.at(_, h); Unit{})

# FACT: what the row comes to is what the statement says
def goes.of(+y: Rt.Layout, +y2: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fw.Part>, +gs: List<&2, Nt.Fun>, +b: Nat, +cs: Cs.Cuts(), +qp: Fw.Prog, +ns: Nm.Names, +us2: List<&2, B.Func>, +eng: Hp.Eng, +a: Nat, +g: Gc.Regs, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(),
  +run: List<&2, H.Call>, +c: Sa.Stop, +us: Pr.Table(Pa.Offer), +ys: List<&2, Pr.Say<Fs.Bytes()>>, +u: Pr.Talk, +q: Nat, +f: Nat, +eq: {q == Nat.add(2n+Hr.Count(ys), f) : Nat}, +e: Nt.Res, +sf: Sa.Stop.fine(run, c, cs, Sm.Fix.bs(Sm.Fix{y2, lq, max, st, ps}), us), +ma: Sa.Made.at(run, Sm.Here{m, g, eng, new, old}),
  d: He.End(Sof(y, y2, lq, max, gs, b, cs, ns, us2, eng, Gc.Regs.end(g), a, Pr.Says.bytes(ys)), He2.P0(m, run, c), u, f, e)) -> W.Row.goes(Sa.Role{Sm.Fix{y2, lq, max, st, ps}, gs, b, Ss.Slots.of(y), cs, qp}, u, us, run, c, ys, Sm.Here{m, g, eng, new, old}, q, e):
  match d:
    case Inl{k}: Inl{k}
    case Inr{Tuple{Lo.D{+r, +h, +m2, +new2, +old2, +ss, +xs}, Tuple{+run2, Tuple{+c2, Tuple{+qs2, Tuple{+l, Tuple{+room, +be}}}}}}}:
      +s = {Sof(y, y2, lq, max, gs, b, cs, ns, us2, eng, Gc.Regs.end(g), a, Pr.Says.bytes(ys)) : Lo.Sta}
      +p = {He2.P0(m, run, c) : Lo.Par}
      +x = {Lo.Env(s, r, m2, new2, old2, ss) : Cs.Env}
      +inv = {Co.loop.inv(s, p, r, h, m2, new2, old2, ss, xs, u, run2, c2, qs2, l) : Cs.Inv(x, Cs.Now{h, m2, new2, old2, ss, xs})}
      +ok = {Sl2.inv.mem(x, h, m2, new2, old2, ss, xs, inv) : Cs.Mem.ok(x, m2, new2, old2, ss, xs)}
      +kept = {Co.loop.kept(s, p, r, h, m2, new2, old2, ss, xs, u, run2, c2, qs2, l) : Gc.And({Nt.Mem.get(m2, Wk.Made.at()) == Nt.Mem.get(m, Wk.Made.at()) : Nt.Wd}, W.Run.stays(run, c, run2, c2))}
      +stays = {L.snd({Nt.Mem.get(m2, Wk.Made.at()) == Nt.Mem.get(m, Wk.Made.at()) : Nt.Wd}, W.Run.stays(run, c, run2, c2), kept) : W.Run.stays(run, c, run2, c2)}
      +cn = {begins.counts(c2, s, r, h, m2, new2, old2, ss, xs, f, e, be) : He.Counts(m2)}
      +d34 = {L.fst({Nt.Mem.get(m2, Wk.Done.at()) == Nt.Wd.num{0n} : Nt.Wd}, {Nt.Mem.get(m2, Wk.Turns.at()) == Nt.Wd.num{0n} : Nt.Wd}, cn) : {Nt.Mem.get(m2, Wk.Done.at()) == Nt.Wd.num{0n} : Nt.Wd}}
      +d35 = {L.snd({Nt.Mem.get(m2, Wk.Done.at()) == Nt.Wd.num{0n} : Nt.Wd}, {Nt.Mem.get(m2, Wk.Turns.at()) == Nt.Wd.num{0n} : Nt.Wd}, cn) : {Nt.Mem.get(m2, Wk.Turns.at()) == Nt.Wd.num{0n} : Nt.Wd}}
      Inr{(run2, (c2, (qs2, (Kh(r, h, m2, new2, old2, eng), (f, (eq, (stays, (
        ((Co.loop.talk(s, p, r, h, m2, new2, old2, ss, xs, u, run2, c2, qs2, l), ((ss, ((xs, Hq.ok.table(x, m2, new2, old2, ss, xs, ok)), Co.loop.has(s, p, r, h, m2, new2, old2, ss, xs, u, run2, c2, qs2, l))), stop.stays(run, c, run2, c2, cs, Sm.Fix.bs(Sm.Fix{y2, lq, max, st, ps}), us, sf, stays))),
          ((d34, (d35, (L.fst({Nt.Mem.get(m2, Wk.Made.at()) == Nt.Mem.get(m, Wk.Made.at()) : Nt.Wd}, W.Run.stays(run, c, run2, c2), kept), made.move(run2, Sm.Here{m, g, eng, new, old}, m2, G2(r, h), eng, new2, old2, L.fst({Nt.Mem.get(m2, Wk.Made.at()) == Nt.Mem.get(m, Wk.Made.at()) : Nt.Wd}, W.Run.stays(run, c, run2, c2), kept), made.stays(run, c, run2, c2, Sm.Here{m, g, eng, new, old}, stays, ma))))),
            (((Hq.live.keep(s, r, h, new2, old2, Sl2.inv.live(x, h, m2, new2, old2, ss, xs, inv)), Hq.ok.flats(x, m2, new2, old2, ss, xs, ok)), room.keep(r, h, room)), (nil.keep(r, h), (roots.bottom(b, c2, r, m2, new2, old2, Co.loop.roots(s, p, r, h, m2, new2, old2, ss, xs, u, run2, c2, qs2, l)), spans.keep(r, h, m2, new2, old2, eng, Lo.fine.spans(s, r, Co.loop.fine(s, p, r, h, m2, new2, old2, ss, xs, u, run2, c2, qs2, l)))))))),
        begins.starts(c2, s, Sm.Fix{y2, lq, max, st, ps}, Ss.Slots.of(y), qp, r, h, m2, new2, old2, ss, xs, f, e, be)))))))))}

# The law
# -------

def fuel.of(+n: Nat, +c: Nat, +k: Nat, +f: Nat, +q: Nat, +e: {Nat.add(2n+k, f) == q : Nat}, +long: Gc.Le(1n+k, n), +h: Gc.Le(W.Row.steps(n, c), q)) -> Gc.Le(Nat.add(Nat.mul(4n, n), Nat.add(60n, Nat.mul(4n, c))), f):
  +h2 = {(%Equal.sym(Nat, Nat.add(2n+k, f), q, e) : Gc.Le(W.Row.steps(n, c), _); h) : Gc.Le(W.Row.steps(n, c), Nat.add(2n+k, f))}
  L.lin([n, c, k, f], L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}}, L.P{L.C{60n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}}}}}, L.V{3n}, [L.F{L.P{L.C{1n}, L.V{2n}}, L.V{0n}}, L.F{L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}}}}}}}}}}}}}}, L.P{L.C{64n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}}}}}, L.P{L.P{L.C{2n}, L.V{2n}}, L.V{3n}}}], (long, (h2, Unit{})), {==})

def count.fuel(+n: Nat, +c: Nat, +k: Nat, +q: Nat, +long: Gc.Le(1n+k, n), +h: Gc.Le(W.Row.steps(n, c), q)) -> Gc.Le(2n+k, q):
  L.lin([n, c, k, q], L.P{L.C{2n}, L.V{2n}}, L.V{3n}, [L.F{L.P{L.C{1n}, L.V{2n}}, L.V{0n}}, L.F{L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}}}}}}}}}}}}}}, L.P{L.C{64n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}}}}}, L.V{3n}}], (long, (h, Unit{})), {==})

def put.one(+n: Nat, +zs: Fs.Bytes()) -> Gc.Le(1n, By.len(FP.Field.put(n, zs))):
  K.le.trans(1n, 1n+By.len(zs), By.len(FP.Field.put(n, zs)), K.le.of_zero(By.len(zs)), Sr.put.some(n, zs))

# a row is never empty
def bytes.some(ys: List<&2, Pr.Say<Fs.Bytes()>>) -> Gc.Le(1n, By.len(Pr.Says.bytes(ys))):
  match ys:
    case Nil{}: put.one(0n, Nil{})
    case Con{Pr.Say.begin{+i}, +rest}: put.one(1n, Pr.Bytes.put(i, Pr.Says.bytes(rest)))
    case Con{Pr.Say.response{+i}, +rest}: put.one(2n, Pr.Bytes.put(i, Pr.Says.bytes(rest)))
    case Con{Pr.Say.submit{+k, +h}, +rest}: put.one(3n, Pr.Name.put(k, Pr.Handle.put(h, Pr.Says.bytes(rest))))
    case Con{Pr.Say.cancel{+k}, +rest}: put.one(4n, Pr.Name.put(k, Pr.Says.bytes(rest)))
    case Con{Pr.Say.local{+k}, +rest}: put.one(6n, Pr.Name.put(k, Pr.Says.bytes(rest)))
    case Con{Pr.Say.value{+k, +h}, +rest}: put.one(7n, Pr.Name.put(k, Pr.Handle.put(h, Pr.Says.bytes(rest))))
    case Con{Pr.Say.evict{+ns}, +rest}: put.one(9n, Pr.Names.list(ns, Pr.Says.bytes(rest)))
    case Con{Pr.Say.welcome{+yes}, +rest}: put.one(Bool.pick(Nat, yes, 11n, 12n), Pr.Says.bytes(rest))

def each.resume(+b: Nat, +y: Rt.Layout, +ns: Nm.Names, +ps: List<&2, Wk.Part>, +fs: List<&2, Nt.Fun>, h: Hl.Each(b, y, ns, ps, fs)) -> Gc.Funs.in(Wk.Funs.resume(Wk.Words.most(), b, 0n), fs): (_, (r, _)) = h; r

# before the first row, by its parts
def New(+y: Rt.Layout, +y2: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fw.Part>, +gs: List<&2, Nt.Fun>, +b: Nat, +cs: Cs.Cuts(), +qp: Fw.Prog, +m: T.Mem(), +g: Gc.Regs, +eng: Hp.Eng, +new: Cs.Spots(), +old: Cs.Spots(), +t: Pr.Talk) -> Data:
  Gc.And(Gc.And({Pr.Talk.got(t) == Nil{} : Pr.Blocks()}, Hr.open.nil(t)), Gc.And(Gc.And(H.Table(Nil{}, Nil{}, m, new, old, Rt.Layout.start(y), Hq.N()), Gc.And({Nt.Mem.get(m, Wk.Busy.at()) == Nt.Wd.num{0n} : Nt.Wd}, {Nt.Mem.get(m, Wk.First.at()) == Nt.Wd.num{0n} : Nt.Wd})),
    Gc.And(Gc.And(Hp.Live(y2, lq, max, g, eng, new, old), Ah.Flats(m, max)), Gc.And({Mk.Regs.next(g) == Nt.Wd.nil{} : Nt.Wd}, Sa.Spans.at(Sm.Here{m, g, eng, new, old})))))

def new.parts(+y: Rt.Layout, +y2: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fw.Part>, +gs: List<&2, Nt.Fun>, +b: Nat, +cs: Cs.Cuts(), +qp: Fw.Prog, +m: T.Mem(), +g: Gc.Regs, +eng: Hp.Eng, +new: Cs.Spots(), +old: Cs.Spots(), t: Pr.Talk, h: W.Work.new(Sa.Role{Sm.Fix{y2, lq, max, st, ps}, gs, b, Ss.Slots.of(y), cs, qp}, t, Sm.Here{m, g, eng, new, old})) -> New(y, y2, lq, max, st, ps, gs, b, cs, qp, m, g, eng, new, old, t):
  match t h:
    case Pr.Talk{_, _, _, _, _, _, _, _} Tuple{Tuple{g0, Tuple{o0, _}}, more}: ((g0, o0), more)

def begin.new(+y: Rt.Layout, +y2: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fw.Part>, +gs: List<&2, Nt.Fun>, +b: Nat, +cs: Cs.Cuts(), +qp: Fw.Prog, +ns: Nm.Names, +us2: List<&2, B.Func>, +ys: List<&2, Pr.Say<Fs.Bytes()>>, +a: Nat, +m: T.Mem(), +g: Gc.Regs, +eng: Hp.Eng, +new: Cs.Spots(), +old: Cs.Spots(), +t: Pr.Talk, +us: Pr.Table(Pa.Offer), +run: List<&2, H.Call>, +c: Sa.Stop,
  +fine: Lo.Fine(Sof(y, y2, lq, max, gs, b, cs, ns, us2, eng, Gc.Regs.end(g), a, Pr.Says.bytes(ys)), g), +row: By.words(Pr.Says.bytes(ys), m, a), +talk: Sa.Work.talk(t), +e4: Gc.Le(4n, a), +er: {run == Nil{} : List<&2, H.Call>}, +ec: {c == Sa.Stop.none{} : Sa.Stop}, n: New(y, y2, lq, max, st, ps, gs, b, cs, qp, m, g, eng, new, old, t)) -> Begin(Sof(y, y2, lq, max, gs, b, cs, ns, us2, eng, Gc.Regs.end(g), a, Pr.Says.bytes(ys)), g, m, new, old, t, run, c, Sm.Fix.bs(Sm.Fix{y2, lq, max, st, ps}), us):
  match n:
    case Tuple{Tuple{+g0, +o0}, Tuple{Tuple{+tb, Tuple{+b0, +f0}}, Tuple{Tuple{+live, +flats}, Tuple{+nx, _}}}}: new.begin(Sof(y, y2, lq, max, gs, b, cs, ns, us2, eng, Gc.Regs.end(g), a, Pr.Says.bytes(ys)), g, m, new, old, t, run, c, Sm.Fix.bs(Sm.Fix{y2, lq, max, st, ps}), us, fine, row, talk, er, ec, g0, o0, tb, b0, f0, live, flats, nx, e4)

def four.of(+s: Lo.Sta, +g: Gc.Regs, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +fine: Lo.Fine(s, g)) -> Gc.Le(4n, Lo.S.e(s)):
  +x = {Lo.Env(s, g, m, new, old, Nil{}) : Cs.Env}
  +fe = {Lo.fine.env(s, g, m, new, old, Nil{}, fine) : Cs.Env.fine(x)}
  K.le.trans(4n, Lo.S.a(s), Lo.S.e(s), K.le.trans(4n, 40n, Lo.S.a(s), {==}, Lo.fine.low(s, g, fine)), Cs.past.a(x, fe))

def begin.by(+y: Rt.Layout, +y2: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fw.Part>, +gs: List<&2, Nt.Fun>, +b: Nat, +cs: Cs.Cuts(), +qp: Fw.Prog, +ns: Nm.Names, +us2: List<&2, B.Func>, +ys: List<&2, Pr.Say<Fs.Bytes()>>, +a: Nat, +m: T.Mem(), +g: Gc.Regs, +eng: Hp.Eng, +new: Cs.Spots(), +old: Cs.Spots(), +t: Pr.Talk, +us: Pr.Table(Pa.Offer), +run: List<&2, H.Call>, +c: Sa.Stop, +qs: H.Nexts(),
  +fine: Lo.Fine(Sof(y, y2, lq, max, gs, b, cs, ns, us2, eng, Gc.Regs.end(g), a, Pr.Says.bytes(ys)), g), +row: By.words(Pr.Says.bytes(ys), m, a), +talk: Sa.Work.talk(t), +ep: {Gc.Regs.end(g) == Nat.mul(Hp.Eng.pages(eng), Nt.Page.words()) : Nat}, +l4: Gc.Le(4n, Gc.Regs.end(g)), +e4: Gc.Le(4n, a),
  w: Gc.Alt(Gc.And(Sa.Work.rests(Sa.Role{Sm.Fix{y2, lq, max, st, ps}, gs, b, Ss.Slots.of(y), cs, qp}, t, us, run, c, qs, Sm.Here{m, g, eng, new, old}), Sa.Bottom.at(Sm.Here{m, g, eng, new, old})), Gc.And({run == Nil{} : List<&2, H.Call>}, Gc.And({c == Sa.Stop.none{} : Sa.Stop}, W.Work.new(Sa.Role{Sm.Fix{y2, lq, max, st, ps}, gs, b, Ss.Slots.of(y), cs, qp}, t, Sm.Here{m, g, eng, new, old}))))) -> Begin(Sof(y, y2, lq, max, gs, b, cs, ns, us2, eng, Gc.Regs.end(g), a, Pr.Says.bytes(ys)), g, m, new, old, t, run, c, Sm.Fix.bs(Sm.Fix{y2, lq, max, st, ps}), us):
  match w:
    case Inl{Tuple{Tuple{Tuple{+ma, Tuple{+ss, Tuple{Tuple{+xs, +tb}, Tuple{+has, _}}}}, Tuple{+sf, Tuple{Tuple{+live, +flats}, +next}}}, +bot}}:
      rests.begin(Sof(y, y2, lq, max, gs, b, cs, ns, us2, eng, Gc.Regs.end(g), a, Pr.Says.bytes(ys)), g, m, new, old, t, run, c, qs, Sm.Fix.bs(Sm.Fix{y2, lq, max, st, ps}), us, fine, row, talk, ss, xs, tb, has, sf, live, flats, next, bot, ep, l4, e4, ma)
    case Inr{Tuple{+er, Tuple{+ec, n}}}: begin.new(y, y2, lq, max, st, ps, gs, b, cs, qp, ns, us2, ys, a, m, g, eng, new, old, t, us, run, c, fine, row, talk, e4, er, ec, new.parts(y, y2, lq, max, st, ps, gs, b, cs, qp, m, g, eng, new, old, t, n))

# FACT: Loop holds when the commands start
def begin.of(+y: Rt.Layout, +y2: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fw.Part>, +gs: List<&2, Nt.Fun>, +b: Nat, +cs: Cs.Cuts(), +qp: Fw.Prog, +ns: Nm.Names, +us2: List<&2, B.Func>, +ys: List<&2, Pr.Say<Fs.Bytes()>>, +a: Nat, +m: T.Mem(), +g: Gc.Regs, +eng: Hp.Eng, +new: Cs.Spots(), +old: Cs.Spots(), +t: Pr.Talk, +us: Pr.Table(Pa.Offer), +run: List<&2, H.Call>, +c: Sa.Stop, +qs: H.Nexts(),
  +live0: Hp.Live(y2, lq, max, g, eng, new, old), +fine: Lo.Fine(Sof(y, y2, lq, max, gs, b, cs, ns, us2, eng, Gc.Regs.end(g), a, Pr.Says.bytes(ys)), g), +row: By.words(Pr.Says.bytes(ys), m, a), h: W.Work.steps(Sa.Role{Sm.Fix{y2, lq, max, st, ps}, gs, b, Ss.Slots.of(y), cs, qp}, t, us, run, c, qs, Sm.Here{m, g, eng, new, old})) -> Begin(Sof(y, y2, lq, max, gs, b, cs, ns, us2, eng, Gc.Regs.end(g), a, Pr.Says.bytes(ys)), g, m, new, old, t, run, c, Sm.Fix.bs(Sm.Fix{y2, lq, max, st, ps}), us):
  match h:
    case Tuple{+talk, w}:
      +s = {Sof(y, y2, lq, max, gs, b, cs, ns, us2, eng, Gc.Regs.end(g), a, Pr.Says.bytes(ys)) : Lo.Sta}
      +x = {Lo.Env(s, g, m, new, old, Nil{}) : Cs.Env}
      +fe = {Lo.fine.env(s, g, m, new, old, Nil{}, fine) : Cs.Env.fine(x)}
      +ep = {Hh.ends.pages(x, fe) : {Gc.Regs.end(g) == Nat.mul(Hp.Eng.pages(eng), Nt.Page.words()) : Nat}}
      +l4 = {K.le.trans(4n, 32n, Gc.Regs.end(g), {==}, Hh.ends.low(x, fe)) : Gc.Le(4n, Gc.Regs.end(g))}
      +e4 = {four.of(s, g, m, new, old, fine) : Gc.Le(4n, a)}
      begin.by(y, y2, lq, max, st, ps, gs, b, cs, qp, ns, us2, ys, a, m, g, eng, new, old, t, us, run, c, qs, fine, row, talk, ep, l4, e4, w)

def row.runs(+y: Rt.Layout, +y2: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fw.Part>, +gs: List<&2, Nt.Fun>, +b: Nat, +cs: Cs.Cuts(), +qp: Fw.Prog, +ns: Nm.Names, +us2: List<&2, B.Func>, +m: T.Mem(), +g: Gc.Regs, +eng: Hp.Eng, +new: Cs.Spots(), +old: Cs.Spots(), +t: Pr.Talk, +us: Pr.Table(Pa.Offer), +run: List<&2, H.Call>, +c: Sa.Stop, +ys: List<&2, Pr.Say<Fs.Bytes()>>, +u: Pr.Talk, +cl: List<&2, Pr.Claim>, +said: {Pr.Says.hear(ys, False{}, Ns.Names.of(ns, us2), t) == Some{Pr.Heard{u, cl}} : Maybe<&2, Pr.Heard>},
  +a: Nat, +q: Nat, +f: Nat, +eq: {Nat.add(2n+Hr.Count(ys), f) == q : Nat}, +fuel: Co.Fuel(Sof(y, y2, lq, max, gs, b, cs, ns, us2, eng, Gc.Regs.end(g), a, Pr.Says.bytes(ys)), f), +lk: Lo.Linked(Sof(y, y2, lq, max, gs, b, cs, ns, us2, eng, Gc.Regs.end(g), a, Pr.Says.bytes(ys))), +hres: Gc.Funs.in(Wk.Funs.resume(Wk.Words.most(), b, 0n), gs), +frun: {Nt.Fun.find(gs, Nt.Fn.rt{Rt.Rt.run()}) == Some{Wk.Fun.run(b)} : Maybe<&2, Nt.Fun>}, +eb: {Pr.Says.bytes(ys) == Sr.Says.row(ys) : Fs.Bytes()},
  +room: Gc.Le(Nat.add(By.len(Sr.Says.row(ys)), Gc.Regs.hp(g)), Hp.Regs.lim(g)), +ep: {Gc.Regs.end(g) == Nat.mul(Hp.Eng.pages(eng), Nt.Page.words()) : Nat}, +l4: Gc.Le(4n, Gc.Regs.end(g)), laws: Hr.Laws(ys), d: Begin(Sof(y, y2, lq, max, gs, b, cs, ns, us2, eng, Gc.Regs.end(g), a, Pr.Says.bytes(ys)), g, m, new, old, t, run, c, Sm.Fix.bs(Sm.Fix{y2, lq, max, st, ps}), us)) ->
  W.Row.goes(Sa.Role{Sm.Fix{y2, lq, max, st, ps}, gs, b, Ss.Slots.of(y), cs, qp}, u, us, run, c, ys, Sm.Here{m, g, eng, new, old}, q, Gc.Fn.run(q, Nt.Fn.rt{Rt.Rt.run()}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(Pr.Says.bytes(ys))}], R.St(m, g, eng), gs)):
  match d:
    case Tuple{+qs, Tuple{+ss, Tuple{+xs, Tuple{+l, Tuple{+sf, +ma}}}}}:
      +s = {Sof(y, y2, lq, max, gs, b, cs, ns, us2, eng, Gc.Regs.end(g), a, Pr.Says.bytes(ys)) : Lo.Sta}
      +p = {He2.P0(m, run, c) : Lo.Par}
      +n = By.len(Pr.Says.bytes(ys))
      +k = Hr.Count(ys)
      goes.of(y, y2, lq, max, st, ps, gs, b, cs, qp, ns, us2, eng, a, g, m, new, old, run, c, us, ys, u, q, f, Equal.sym(Nat, Nat.add(2n+k, f), q, eq), Gc.Fn.run(q, Nt.Fn.rt{Rt.Rt.run()}, [Nt.Wd.adr{a}, Nt.Wd.num{n}], R.St(m, g, eng), gs), sf, ma,
        (%eq : He.End(s, p, u, f, Gc.Fn.run(_, Nt.Fn.rt{Rt.Rt.run()}, [Nt.Wd.adr{a}, Nt.Wd.num{n}], R.St(m, g, eng), gs));
          %Equal.sym(Nt.Res, Gc.Fn.run(2n+Nat.add(k, f), Nt.Fn.rt{Rt.Rt.run()}, [Nt.Wd.adr{a}, Nt.Wd.num{n}], R.St(m, g, eng), gs), Lo.Run(s, 1n+Nat.add(k, f), 0n, He2.D1(g, m, new, old, ss, xs)), He2.enters(s, 1n+Nat.add(k, f), g, m, new, old, ss, xs, n, frun, ep, l4)) : He.End(s, p, u, f, _);
          Hr.rows(ys, s, lk, p, g, Gc.Regs.hp(g), He2.Nm(m), new, old, ss, xs, t, run, c, qs, l, Nil{}, eb, room, f, fuel, resumes.of(s, run, c, cs, Sm.Fix.bs(Sm.Fix{y2, lq, max, st, ps}), us, sf, hres), u, (cl, said), laws)))

# FACT
def row.known(+y: Rt.Layout, +y2: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fw.Part>, +gs: List<&2, Nt.Fun>, +b: Nat, +cs: Cs.Cuts(), +qp: Fw.Prog, +ns: Nm.Names, +us2: List<&2, B.Func>, +le40: Gc.Le(40n, Rt.Layout.start(y)), +e3: {Rt.Layout.start(y2) == Nat.add(Hq.N(), Nat.add(Rt.Layout.start(y), Hq.N())) : Nat}, +nf: Ns.Names.fine(ns), +cn: C.Cuts.named(cs, ns, us2), +lf: Gc.Layout.fine(y2),
  +frun: {Nt.Fun.find(gs, Nt.Fn.rt{Rt.Rt.run()}) == Some{Wk.Fun.run(b)} : Maybe<&2, Nt.Fun>}, +funs: Gc.Funs.in(Wk.Role.funs(b, y, ns, Wk.Cuts.parts(cs, ns)), gs), +m: T.Mem(), +g: Gc.Regs, +eng: Hp.Eng, +new: Cs.Spots(), +old: Cs.Spots(), +t: Pr.Talk, +us: Pr.Table(Pa.Offer), +run: List<&2, H.Call>, +c: Sa.Stop, +qs: H.Nexts(),
  +live: Hp.Live(y2, lq, max, g, eng, new, old), +sp: Lo.Spans(g, eng), +steps: W.Work.steps(Sa.Role{Sm.Fix{y2, lq, max, st, ps}, gs, b, Ss.Slots.of(y), cs, qp}, t, us, run, c, qs, Sm.Here{m, g, eng, new, old}), +ys: List<&2, Pr.Say<Fs.Bytes()>>, +u: Pr.Talk, +cl: List<&2, Pr.Claim>, +said: {Pr.Says.hear(ys, False{}, Ns.Names.of(ns, us2), t) == Some{Pr.Heard{u, cl}} : Maybe<&2, Pr.Heard>},
  +a: Nat, +row: By.words(Pr.Says.bytes(ys), m, a), +sa: Gc.Le(Rt.Layout.start(y2), a), +up: Gc.Le(Nat.add(Nt.Byte.words(By.len(Pr.Says.bytes(ys))), a), Gc.Regs.hp(g)), +room: Gc.Regs.room(g, Nat.add(By.len(Pr.Says.bytes(ys)), By.len(Pr.Says.bytes(ys)))),
  +q: Nat, +fuel: Gc.Le(W.Row.steps(By.len(Pr.Says.bytes(ys)), Hq.N()), q), laws: Hr.Laws(ys)) ->
  W.Row.goes(Sa.Role{Sm.Fix{y2, lq, max, st, ps}, gs, b, Ss.Slots.of(y), cs, qp}, u, us, run, c, ys, Sm.Here{m, g, eng, new, old}, q, Gc.Fn.run(q, Nt.Fn.rt{Rt.Rt.run()}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(Pr.Says.bytes(ys))}], R.St(m, g, eng), gs)):
  +s = {Sof(y, y2, lq, max, gs, b, cs, ns, us2, eng, Gc.Regs.end(g), a, Pr.Says.bytes(ys)) : Lo.Sta}
  +n = By.len(Pr.Says.bytes(ys))
  +hp = Gc.Regs.hp(g)
  +rl = {room.le(g, Nat.add(n, n), room) : Gc.Le(Nat.add(Nat.add(n, n), hp), Hp.Regs.lim(g))}
  +r0 = {K.le.trans(hp, Nat.add(Nat.add(n, n), hp), Hp.Regs.lim(g), L.le.up(Nat.add(n, n), hp), rl) : Gc.Le(hp, Hp.Regs.lim(g))}
  +r1 = {L.lin([n, hp, Hp.Regs.lim(g)], L.P{L.V{0n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.P{L.V{0n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (rl, Unit{}), {==}) : Gc.Le(Nat.add(n, hp), Hp.Regs.lim(g))}
  +fine = {fine.of(y, y2, lq, max, gs, b, cs, ns, us2, eng, a, Pr.Says.bytes(ys), g, new, old, le40, lf, e3, live, sa, up, bytes.some(ys), r0, sp) : Lo.Fine(s, g)}
  +x = {Lo.Env(s, g, m, new, old, Nil{}) : Cs.Env}
  +fe = {Lo.fine.env(s, g, m, new, old, Nil{}, fine) : Cs.Env.fine(x)}
  +eb = {Sr.says.row(ys, a, Gc.Regs.end(g), eng, Cs.fine.room(x, fe)) : {Pr.Says.bytes(ys) == Sr.Says.row(ys) : Fs.Bytes()}}
  +long = {(%Equal.sym(Fs.Bytes(), Pr.Says.bytes(ys), Sr.Says.row(ys), eb) : Gc.Le(1n+Hr.Count(ys), By.len(_)); Hl.says.long(ys)) : Gc.Le(1n+Hr.Count(ys), n)}
  +k = Hr.Count(ys)
  +f = Nat.sub(q, 2n+k)
  +eq = {K.le.sub(2n+k, q, count.fuel(n, Hq.N(), k, q, long, fuel)) : {Nat.add(2n+k, f) == q : Nat}}
  +each = {Hl.each.of(b, y, ns, Wk.Cuts.parts(cs, ns), gs, funs) : Hl.Each(b, y, ns, Wk.Cuts.parts(cs, ns), gs)}
  +lk = {Hl.linked.of(s, y, {==}, nf, cn, each) : Lo.Linked(s)}
  row.runs(y, y2, lq, max, st, ps, gs, b, cs, qp, ns, us2, m, g, eng, new, old, t, us, run, c, ys, u, cl, said, a, q, f, eq, fuel.of(n, Hq.N(), k, f, q, eq, long, fuel), lk, each.resume(b, y, ns, Wk.Cuts.parts(cs, ns), gs, each), frun, eb,
    (%eb : Gc.Le(Nat.add(By.len(_), hp), Hp.Regs.lim(g)); r1), Hh.ends.pages(x, fe), K.le.trans(4n, 32n, Gc.Regs.end(g), {==}, Hh.ends.low(x, fe)), laws, begin.of(y, y2, lq, max, st, ps, gs, b, cs, qp, ns, us2, ys, a, m, g, eng, new, old, t, us, run, c, qs, live, fine, row, steps))

def new.live(+y: Rt.Layout, +y2: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fw.Part>, +gs: List<&2, Nt.Fun>, +b: Nat, +cs: Cs.Cuts(), +qp: Fw.Prog, +m: T.Mem(), +g: Gc.Regs, +eng: Hp.Eng, +new: Cs.Spots(), +old: Cs.Spots(), +t: Pr.Talk, h: New(y, y2, lq, max, st, ps, gs, b, cs, qp, m, g, eng, new, old, t)) -> Hp.Live(y2, lq, max, g, eng, new, old): (_, (_, ((live, _), _))) = h; live

def new.spans(+y: Rt.Layout, +y2: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fw.Part>, +gs: List<&2, Nt.Fun>, +b: Nat, +cs: Cs.Cuts(), +qp: Fw.Prog, +m: T.Mem(), +g: Gc.Regs, +eng: Hp.Eng, +new: Cs.Spots(), +old: Cs.Spots(), +t: Pr.Talk, h: New(y, y2, lq, max, st, ps, gs, b, cs, qp, m, g, eng, new, old, t)) -> Lo.Spans(g, eng):
  (_, (_, (_, (_, sp)))) = h
  spans.regs(g, m, new, old, eng, sp)

def live.of(+y: Rt.Layout, +y2: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fw.Part>, +gs: List<&2, Nt.Fun>, +b: Nat, +cs: Cs.Cuts(), +qp: Fw.Prog, +m: T.Mem(), +g: Gc.Regs, +eng: Hp.Eng, +new: Cs.Spots(), +old: Cs.Spots(), +t: Pr.Talk, +us: Pr.Table(Pa.Offer), +run: List<&2, H.Call>, +c: Sa.Stop, +qs: H.Nexts(), h: W.Work.steps(Sa.Role{Sm.Fix{y2, lq, max, st, ps}, gs, b, Ss.Slots.of(y), cs, qp}, t, us, run, c, qs, Sm.Here{m, g, eng, new, old})) -> Hp.Live(y2, lq, max, g, eng, new, old):
  match h:
    case Tuple{_, Inl{Tuple{Tuple{_, Tuple{_, Tuple{Tuple{live, _}, _}}}, _}}}: live
    case Tuple{_, Inr{Tuple{_, Tuple{_, n}}}}: new.live(y, y2, lq, max, st, ps, gs, b, cs, qp, m, g, eng, new, old, t, new.parts(y, y2, lq, max, st, ps, gs, b, cs, qp, m, g, eng, new, old, t, n))

def spans.of(+y: Rt.Layout, +y2: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fw.Part>, +gs: List<&2, Nt.Fun>, +b: Nat, +cs: Cs.Cuts(), +qp: Fw.Prog, +m: T.Mem(), +g: Gc.Regs, +eng: Hp.Eng, +new: Cs.Spots(), +old: Cs.Spots(), +t: Pr.Talk, +us: Pr.Table(Pa.Offer), +run: List<&2, H.Call>, +c: Sa.Stop, +qs: H.Nexts(), h: W.Work.steps(Sa.Role{Sm.Fix{y2, lq, max, st, ps}, gs, b, Ss.Slots.of(y), cs, qp}, t, us, run, c, qs, Sm.Here{m, g, eng, new, old})) -> Lo.Spans(g, eng):
  match h:
    case Tuple{_, Inl{Tuple{Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, sp}}}}}, _}, _}}}: spans.regs(g, m, new, old, eng, sp)
    case Tuple{_, Inr{Tuple{_, Tuple{_, n}}}}: new.spans(y, y2, lq, max, st, ps, gs, b, cs, qp, m, g, eng, new, old, t, new.parts(y, y2, lq, max, st, ps, gs, b, cs, qp, m, g, eng, new, old, t, n))

def row.open(r: Sa.Role, h: Sm.Here, +y: Rt.Layout, +ns: Nm.Names, +names: B.Names, built: W.Work.built(y, ns, names, r), +t: Pr.Talk, +us: Pr.Table(Pa.Offer), +run: List<&2, H.Call>, +c: Sa.Stop, +qs: H.Nexts(), +steps: W.Work.steps(r, t, us, run, c, qs, h),
  +ys: List<&2, Pr.Say<Fs.Bytes()>>, +u: Pr.Talk, +cl: List<&2, Pr.Claim>, +said: {Pr.Says.hear(ys, False{}, names, t) == Some{Pr.Heard{u, cl}} : Maybe<&2, Pr.Heard>}, +a: Nat, there: Mr.Row.there(Mr.Role.y(r), ys, a, h), +q: Nat, +fuel: Gc.Le(W.Row.steps(By.len(Pr.Says.bytes(ys)), Mr.Role.slots(r)), q), laws: Hr.Laws(ys)) ->
  W.Row.goes(r, u, us, run, c, ys, h, q, Gc.Fn.run(q, Nt.Fn.rt{Rt.Rt.run()}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(Pr.Says.bytes(ys))}], Sm.Here.state(h), Mr.Role.funs(r))):
  match r h built steps there fuel:
    case Sa.Role{Sm.Fix{+y2, +lq, +max, +st, +ps}, +gs, +b, +sl, +cs, +qp} Sm.Here{+m, +g, +eng, +new, +old} Tuple{Tuple{+e1, Tuple{+e2, Tuple{+le40, Tuple{_, +e3}}}}, Tuple{Tuple{+nf, Tuple{+us2, Tuple{+en, +cn}}}, Tuple{Tuple{+lf, _}, Tuple{+frun, +funs}}}} +steps Tuple{+row, Tuple{Tuple{_, +sa}, Tuple{+up, Tuple{+room, _}}}} +fuel:
      +stp = {(%e2 : W.Work.steps(Sa.Role{Sm.Fix{y2, lq, max, st, ps}, gs, b, _, cs, qp}, t, us, run, c, qs, Sm.Here{m, g, eng, new, old}); steps) : W.Work.steps(Sa.Role{Sm.Fix{y2, lq, max, st, ps}, gs, b, Ss.Slots.of(y), cs, qp}, t, us, run, c, qs, Sm.Here{m, g, eng, new, old})}
      +e4 = {(%Equal.sym(Rt.Layout, y2, Ss.Layout.role(y), e1) : {Rt.Layout.start(_) == Nat.add(Hq.N(), Nat.add(Rt.Layout.start(y), Hq.N())) : Nat}; e3) : {Rt.Layout.start(y2) == Nat.add(Hq.N(), Nat.add(Rt.Layout.start(y), Hq.N())) : Nat}}
      +sd = {(%en : {Pr.Says.hear(ys, False{}, _, t) == Some{Pr.Heard{u, cl}} : Maybe<&2, Pr.Heard>}; said) : {Pr.Says.hear(ys, False{}, Ns.Names.of(ns, us2), t) == Some{Pr.Heard{u, cl}} : Maybe<&2, Pr.Heard>}}
      +fl = {(%e2 : Gc.Le(W.Row.steps(By.len(Pr.Says.bytes(ys)), Ss.Slots.most(_)), q); fuel) : Gc.Le(W.Row.steps(By.len(Pr.Says.bytes(ys)), Hq.N()), q)}
      %Equal.sym(Ss.Slots, sl, Ss.Slots.of(y), e2) : W.Row.goes(Sa.Role{Sm.Fix{y2, lq, max, st, ps}, gs, b, _, cs, qp}, u, us, run, c, ys, Sm.Here{m, g, eng, new, old}, q, Gc.Fn.run(q, Nt.Fn.rt{Rt.Rt.run()}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(Pr.Says.bytes(ys))}], R.St(m, g, eng), gs))
      row.known(y, y2, lq, max, st, ps, gs, b, cs, qp, ns, us2, le40, e4, nf, cn, lf, frun, funs, m, g, eng, new, old, t, us, run, c, qs, live.of(y, y2, lq, max, st, ps, gs, b, cs, qp, m, g, eng, new, old, t, us, run, c, qs, stp), spans.of(y, y2, lq, max, st, ps, gs, b, cs, qp, m, g, eng, new, old, t, us, run, c, qs, stp), stp, ys, u, cl, sd, a, row, sa, up, room, q, fl, laws)

# THE ROW OF A HELPER, from the laws on Fun.submit and Fun.cancel
def row.is_right(laws: @+ys: List<&2, Pr.Say<Fs.Bytes()>> -> Hr.Laws(ys)) -> W.Row.is_right():
  +y => +ns => +names => +r => built => +t => +us => +run => +c => +qs => +h => +steps => +ys => +u => +cl => +said => +a => there => +q => +fuel => row.open(r, h, y, ns, names, built, t, us, run, c, qs, steps, ys, u, cl, said, a, there, q, fuel, laws(ys))
