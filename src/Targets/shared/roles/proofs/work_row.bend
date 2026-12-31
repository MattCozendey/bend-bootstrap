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
  +sa: Gc.Le(Rt.Layout.start(y2), a), +up: Gc.Le(Nat.add(Nt.Byte.words(By.len(all)), a), Gc.Regs.hp(g)), +some: Gc.Le(1n, By.len(all)), +room: Gc.Le(Gc.Regs.hp(g), Hp.Regs.lim(g))) -> Lo.Fine(Sof(y, y2, lq, max, gs, b, cs, ns, us2, eng, Gc.Regs.end(g), a, all), g):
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
  (le40, ((lf, (t2, K.le.trans(top, Rt.Layout.start(y2), Rt.Layout.old(y2), t2, K.le.add(Rt.Layout.start(y2), Rt.Layout.nursery(y2))))), (({==}, {==}), ((ep, (cap, (K.le.trans(32n, 40n, st, {==}, le40), K.le.trans(top, a, end, ta, ae)))),
    ((ep, (cap, (K.le.trans(2n, 40n, a, {==}, a40), je))), (ta, (up, one)))))))

# When the step starts
# --------------------

def Begin(+s: Lo.Sta, +g: Gc.Regs, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +t: Pr.Talk, +run: List<&2, H.Call>, +c: Maybe<&2, Sm.Call>, +bs: List<&2, Fl.Block>, +us: Pr.Table(Pa.Offer)) -> Data:
  Hp.Ex(H.Nexts(), qs => Hp.Ex(H.Seens(), ss => Hp.Ex(T.Slots(), xs => Gc.And(Lo.Loop(s, He2.P0(m, run, c), He2.D1(g, m, new, old, ss, xs), t, run, c, qs), Sa.Stop.fine(run, c, Lo.S.cs(s), bs, us)))))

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
def rests.begin(+s: Lo.Sta, +g: Gc.Regs, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +t: Pr.Talk, +run: List<&2, H.Call>, +c: Maybe<&2, Sm.Call>, +qs: H.Nexts(), +bs: List<&2, Fl.Block>, +us: Pr.Table(Pa.Offer), +fine: Lo.Fine(s, g), +row: By.words(Lo.S.all(s), m, Lo.S.e(s)), +talk: Sa.Work.talk(t), +ss: H.Seens(), +xs: T.Slots(),
  +tb: H.Table(ss, xs, m, new, old, Lo.S.a(s), Lo.S.c(s)), +has: H.Worker.has(t, Lo.S.cs(s), run, Nil{}, qs, ss, m), +sf: Sa.Stop.fine(run, c, Lo.S.cs(s), bs, us), +live: Hp.Live(Lo.S.y(s), Lo.S.l(s), Lo.S.max(s), g, Lo.S.g(s), new, old), +flats: Ah.Flats(m, Lo.S.max(s)),
  +next: Ah.Holds(Sa.Stop.tree(Lo.S.b(s), c), m, new, old, Mk.Regs.next(g)), +bot: Ah.Holds(Re.Frames.tree(Nil{}), m, new, old, Tn.Turn.frame()), +ep: {Lo.S.end(s) == Nat.mul(Hp.Eng.pages(Lo.S.g(s)), Nt.Page.words()) : Nat}, +l4: Gc.Le(4n, Lo.S.end(s)), +e4: Gc.Le(4n, Lo.S.e(s))) -> Begin(s, g, m, new, old, t, run, c, bs, us):
  +x = {Lo.Env(s, g, m, new, old, ss) : Cs.Env}
  +k = {He2.bottom.keeps(Lo.S.y(s), Cs.fine.layout(x, Lo.fine.env(s, g, m, new, old, ss, fine)), Lo.S.l(s), Lo.S.max(s), m, g, Lo.S.g(s), new, old, live, bot, Lo.S.end(s), ep, l4) : Ah.Keeps(m, new, old, He2.Nm(m), new, old)}
  (qs, (ss, (xs, (He2.first(s, g, m, new, old, ss, xs, t, run, c, qs, fine, live, flats, row, e4, table.bottom(ss, xs, m, new, old, Lo.S.a(s), Lo.S.c(s), Lo.fine.low(s, g, fine), k, tb), has, talk, Ah.keep(Sa.Stop.tree(Lo.S.b(s), c), m, new, old, He2.Nm(m), new, old, k, Mk.Regs.next(g), next)), sf))))

def new.has(t: Pr.Talk, +cs: Cs.Cuts(), +m: T.Mem(), +g0: {Pr.Talk.got(t) == Nil{} : Pr.Blocks()}, o0: Hr.open.nil(t), +b0: {Nt.Mem.get(m, Wk.Busy.at()) == Nt.Wd.num{0n} : Nt.Wd}, +f0: {Nt.Mem.get(m, Wk.First.at()) == Nt.Wd.num{0n} : Nt.Wd}) -> H.Worker.has(t, cs, Nil{}, Nil{}, Nil{}, Nil{}, m):
  match t g0 o0:
    case Pr.Talk{+got, _, _, _, _, _, _, _} +g0 o0:
      ((%Equal.sym(Pr.Blocks(), got, Nil{}, g0) : H.Got.seen(_, cs, Nil{}); Unit{}), ((o0, {==}), ((b0, (f0, Unit{})), ((Unit{}, Unit{}), (Unit{}, Unit{})))))

# before the first row
def new.begin(+s: Lo.Sta, +g: Gc.Regs, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +t: Pr.Talk, +run: List<&2, H.Call>, +c: Maybe<&2, Sm.Call>, +bs: List<&2, Fl.Block>, +us: Pr.Table(Pa.Offer), +fine: Lo.Fine(s, g), +row: By.words(Lo.S.all(s), m, Lo.S.e(s)), +talk: Sa.Work.talk(t), +er: {run == Nil{} : List<&2, H.Call>}, +ec: {c == None{} : Maybe<&2, Sm.Call>},
  +g0: {Pr.Talk.got(t) == Nil{} : Pr.Blocks()}, +o0: Hr.open.nil(t), +tb: H.Table(Nil{}, Nil{}, m, new, old, Lo.S.a(s), Lo.S.c(s)), +b0: {Nt.Mem.get(m, Wk.Busy.at()) == Nt.Wd.num{0n} : Nt.Wd}, +f0: {Nt.Mem.get(m, Wk.First.at()) == Nt.Wd.num{0n} : Nt.Wd},
  +live: Hp.Live(Lo.S.y(s), Lo.S.l(s), Lo.S.max(s), g, Lo.S.g(s), new, old), +flats: Ah.Flats(m, Lo.S.max(s)), +nx: {Mk.Regs.next(g) == Nt.Wd.nil{} : Nt.Wd}, +e4: Gc.Le(4n, Lo.S.e(s))) -> Begin(s, g, m, new, old, t, run, c, bs, us):
  %Equal.sym(List<&2, H.Call>, run, Nil{}, er) : Begin(s, g, m, new, old, t, _, c, bs, us)
  %Equal.sym(Maybe<&2, Sm.Call>, c, None{}, ec) : Begin(s, g, m, new, old, t, Nil{}, _, bs, us)
  (Nil{}, (Nil{}, (Nil{}, (He2.first(s, g, m, new, old, Nil{}, Nil{}, t, Nil{}, None{}, Nil{}, fine, live, flats, row, e4, table.nil(m, new, old, Lo.S.a(s), Lo.S.c(s), tb), new.has(t, Lo.S.cs(s), m, g0, o0, b0, f0), talk,
    (%Equal.sym(Nt.Wd, Mk.Regs.next(g), Nt.Wd.nil{}, nx) : Ah.Holds(Sa.Stop.tree(Lo.S.b(s), None{}), He2.Nm(m), new, old, _); Inl{({==}, {==})})), Unit{}))))
