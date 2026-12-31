# roles: an offer that has no room for its cell
# =============================================
#
# Fun.offer starts as each function that makes a cell: without the room it jumps to Rt.collect with its words (Select, Fun.of), which calls it
# again with the same trees in a new heap. FACT any: so an offer comes to what offer_law.bend says, with room or without.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/turn_spec.bend as Ts
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../Pair/body.bend as B
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../cut.bend as Cu
import ../names.bend as Nm
import ../pays.bend as Py
import ../slots.bend as Sl
import ../main.bend as Ma
import ./closed.bend as Cl
import ./names_spec.bend as Ns
import ./block_spec.bend as Bs
import ./field_spec.bend as S
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./said_base.bend as Sb
import ./said_ask.bend as Sk
import ./offer_off.bend as Oo
import ./offer_levels.bend as Lv
import ./offer_item.bend as Oi
import ./offer_say.bend as Os
import ./talk_held.bend as Th
import ./talk_offer.bend as To
import ./state.bend as Sa
import ./steps.bend as St
import ./keep_state.bend as Ks
import ./offer_state.bend as Ot
import ./read_cell.bend as Rc
import ../block.bend as Bl
import ./offer_open.bend as Op
import ./offer_sums.bend as Om
import ./offer_after.bend as Oa
import ./offer_run.bend as Or
import ./offer_whole.bend as W
import ./offer_next.bend as Nx
import ./main_found.bend as Fo
import ./site_words.bend as Sw
import ./tail_run.bend as Tr
import ./offer_fields.bend as Of
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ./pack_loop.bend as Pl
import ./call_frames.bend as Cf
import ./offer_room.bend as Rm
import ./queue_submit.bend as Qs
import ./said_wait.bend as Wt
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/gc_grow.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Select/proofs/sim_good.bend as Sg
import ../../../../Compiler/Select/impl.bend as Sel
import ../../../../Compiler/Runtime/proofs/gc_enter.bend as Ge
import ../../../../Compiler/Runtime/proofs/gc_collect.bend as Gl
import ../../../../Compiler/Runtime/proofs/gc_steps.bend as Gt
import ../../../../Compiler/Runtime/proofs/gc_num.bend as Gn
import ../../../../Compiler/Runtime/proofs/arr_kept.bend as Ak
import ../../../../Compiler/Select/proofs/rel_pure.bend as Pu
import ./collect_here.bend as Ch
import ./collect_pure.bend as Cp
import ./words_two.bend as Wo
import ./next_later.bend as Nl
import ./offer_law.bend as Ol
import ./mark.bend as Mk


# steps that are enough for the collection, the two jumps and the offer
def Offer.steps(+max: Nat, +c: Nat, +ns: Nm.Names) -> Nat:
  Nat.add(Gc.Steps(max), 3n+Rm.Need(max, c, ns))

# The call again
# --------------

# LEMMA: collect_here.runs.back, with the word o that the call had before
def runs.back(+x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +i: Sa.Place, +n: Sa.Now, +rs: List<&2, Sa.Row>, +t: Ro.Talk, +h: Ss.Here, +ss: Th.Seens(), +o: Ss.Go,
  suits: Gc.And({Ss.Go.fn(o) == Some{Ss.Call.fn(Sa.Now.on(n, Sa.Rows.role(b, rs)))} : Maybe<&2, Nt.Fn>}, Ss.T(Ss.Go.suits(o, Sa.Now.on(n, Sa.Rows.role(b, rs))))), at: Sa.Run.at(run, i, Ss.Call.step(Fs.Prog.blocks(q), Sa.Now.on(n, Sa.Rows.real(rs)))), fine: Sa.Rows.fine(cs, run, rs),
  zero: Sa.Low.at(h, Ma.Rest.at(), 0n), good: Ss.T(Ss.Call.is_good(Sa.Now.on(n, Sa.Rows.role(b, rs)))), talks: Sa.Main.talks(t, i), has: Ch.Knows(t, rs, ss, h), +ws2: T.Mem(), +h2: Ss.Here, back: Ch.Back(x, s, ss, h, Ss.Call.trees(Sa.Now.on(n, Sa.Rows.role(b, rs))), ws2, h2)) ->
  Sa.Main.runs(Sa.Role{x, gs, b, s, cs, q}, run, i, n, rs, t, o, ws2, h2):
  (kp, ((marked, +same), (tight, all))) = back
  (at, (fine, (Ch.main.out(x, gs, b, s, cs, q, rs, t, h2, ss, kp, Ch.knows.back(t, rs, ss, h, h2, same, has)), ((marked, Ch.zero.back(h, h2, zero, same)), ((suits, (tight, (all, good))), talks)))))

# the words vs are those of the call and ms behind them
def Site(+r: Sa.Role, +run: Ro.Run, +p: Sa.Place, +c: Sa.Now, +rows: List<&2, Sa.Row>, +t: Ro.Talk, +o: Ss.Go, +ms: T.Mem(), +n: Nat, +vs: T.Mem(), +h: Ss.Here) -> Data:
  Hp.Ex(T.Mem(), ws => Gc.And({vs == List.append(&2, Nt.Wd, ws, ms) : T.Mem()}, Gc.And({Nv.Wds.length(ws) == n : Nat}, Sa.Main.runs(r, run, p, c, rows, t, o, ws, h))))

def Parts(+zs: Gc.Tree, +ms: T.Mem(), +vs: T.Mem(), +h: Ss.Here) -> Data:
  Hp.Ex(T.Mem(), ws => Gc.And({vs == List.append(&2, Nt.Wd, ws, ms) : T.Mem()}, Gc.And({Nv.Wds.length(ws) == Gc.Tree.count(zs) : Nat}, Ss.Here.all(h, zs, ws))))

def parts.of(+zs: Gc.Tree, +ms: T.Mem(), +vs: T.Mem(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), h: Wo.Cut(zs, Wo.Leaves(ms), m, new, old, vs)) -> Parts(zs, ms, vs, Ss.Here{m, r, g, new, old}):
  (+ws, (+us, (+e, (+a, b)))) = h
  (ws, ((%Wo.leaves.are(ms, m, new, old, us, b) : {vs == List.append(&2, Nt.Wd, ws, _) : T.Mem()}; e), (Cp.all.count(zs, m, new, old, ws, a), a)))

def parts(+zs: Gc.Tree, +l: Wo.Is.list(zs), +ms: T.Mem(), +vs: T.Mem(), h: Ss.Here, all: Ss.Here.all(h, Re.Trees.append(zs, Wo.Leaves(ms)), vs)) -> Parts(zs, ms, vs, h):
  match h all:
    case Ss.Here{+m, +r, +g, +new, +old} all:
      parts.of(zs, ms, vs, m, r, g, new, old, Wo.cut(zs, Wo.Leaves(ms), m, new, old, vs, l, all))

def site.at(+x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +i: Sa.Place, +c: Sa.Now, +rs: List<&2, Sa.Row>, +t: Ro.Talk, +h: Ss.Here, +ss: Th.Seens(), +o: Ss.Go, +ms: T.Mem(), +n: Nat, +en: {Gc.Tree.count(Ss.Call.trees(Sa.Now.on(c, Sa.Rows.role(b, rs)))) == n : Nat}, +l: Wo.Is.list(Ss.Call.trees(Sa.Now.on(c, Sa.Rows.role(b, rs)))),
  suits: Gc.And({Ss.Go.fn(o) == Some{Ss.Call.fn(Sa.Now.on(c, Sa.Rows.role(b, rs)))} : Maybe<&2, Nt.Fn>}, Ss.T(Ss.Go.suits(o, Sa.Now.on(c, Sa.Rows.role(b, rs))))), at: Sa.Run.at(run, i, Ss.Call.step(Fs.Prog.blocks(q), Sa.Now.on(c, Sa.Rows.real(rs)))), fine: Sa.Rows.fine(cs, run, rs),
  zero: Sa.Low.at(h, Ma.Rest.at(), 0n), good: Ss.T(Ss.Call.is_good(Sa.Now.on(c, Sa.Rows.role(b, rs)))), talks: Sa.Main.talks(t, i), has: Ch.Knows(t, rs, ss, h), +vs: T.Mem(), +h2: Ss.Here,
  kp: Ch.Keeps(s, ss, h2), more: Gc.And(Mk.Here.marked(h2), Ch.Same(Ch.Here.words(h), h2)), tight: Ss.Here.tight(x, h2), h9: Parts(Ss.Call.trees(Sa.Now.on(c, Sa.Rows.role(b, rs))), ms, vs, h2)) ->
  Site(Sa.Role{x, gs, b, s, cs, q}, run, i, c, rs, t, o, ms, n, vs, h2):
  (+ws, (+e, (+len, +a2))) = h9
  (ws, (e, (Equal.trans(Nat, Nv.Wds.length(ws), Gc.Tree.count(Ss.Call.trees(Sa.Now.on(c, Sa.Rows.role(b, rs)))), n, len, en), runs.back(x, gs, b, s, cs, q, run, i, c, rs, t, h, ss, o, suits, at, fine, zero, good, talks, has, ws, h2, (kp, (more, (tight, a2)))))))

def site.of(+x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +i: Sa.Place, +c: Sa.Now, +rs: List<&2, Sa.Row>, +t: Ro.Talk, +h: Ss.Here, +ss: Th.Seens(), +o: Ss.Go, +ms: T.Mem(), +n: Nat, +en: {Gc.Tree.count(Ss.Call.trees(Sa.Now.on(c, Sa.Rows.role(b, rs)))) == n : Nat}, +l: Wo.Is.list(Ss.Call.trees(Sa.Now.on(c, Sa.Rows.role(b, rs)))),
  suits: Gc.And({Ss.Go.fn(o) == Some{Ss.Call.fn(Sa.Now.on(c, Sa.Rows.role(b, rs)))} : Maybe<&2, Nt.Fn>}, Ss.T(Ss.Go.suits(o, Sa.Now.on(c, Sa.Rows.role(b, rs))))), at: Sa.Run.at(run, i, Ss.Call.step(Fs.Prog.blocks(q), Sa.Now.on(c, Sa.Rows.real(rs)))), fine: Sa.Rows.fine(cs, run, rs),
  zero: Sa.Low.at(h, Ma.Rest.at(), 0n), good: Ss.T(Ss.Call.is_good(Sa.Now.on(c, Sa.Rows.role(b, rs)))), talks: Sa.Main.talks(t, i), has: Ch.Knows(t, rs, ss, h), +vs: T.Mem(), +h2: Ss.Here, back: Ch.Back(x, s, ss, h, Re.Trees.append(Ss.Call.trees(Sa.Now.on(c, Sa.Rows.role(b, rs))), Wo.Leaves(ms)), vs, h2)) ->
  Site(Sa.Role{x, gs, b, s, cs, q}, run, i, c, rs, t, o, ms, n, vs, h2):
  (kp, (more, (tight, all))) = back
  site.at(x, gs, b, s, cs, q, run, i, c, rs, t, h, ss, o, ms, n, en, l, suits, at, fine, zero, good, talks, has, vs, h2, kp, more, tight, parts(Ss.Call.trees(Sa.Now.on(c, Sa.Rows.role(b, rs))), l, ms, vs, h2, all))

# a function that a word names runs as the jump to it
def word.jump(+d: Nt.Fun, +q: Nat, +ws: T.Mem(), +s: Nt.State, +fs: Cl.Funs(), +find: {Nt.Fun.find(fs, Do.Fun.name(d)) == Some{d} : Maybe<&2, Nt.Fun>}, +len: {Nat.is_eq(Do.Fun.takes(d), Nv.Wds.length(ws)) == True{} : Bool}) ->
  {Gc.Wd.run(q, Nt.Wd.hdr{0n, Do.Fun.name(d)}, ws, s, fs) == Gc.Fn.run(q, Do.Fun.name(d), ws, s, fs) : Nt.Res}:
  Equal.trans(Nt.Res, Gc.Wd.run(q, Nt.Wd.hdr{0n, Do.Fun.name(d)}, ws, s, fs), Nt.Ins.run(q, Do.Fun.body(d), ws, s, fs), Gc.Fn.run(q, Do.Fun.name(d), ws, s, fs), Ge.named.goto(Nt.Fun.find(fs, Do.Fun.name(d)), d, q, ws, s, fs, find, len),
    Equal.sym(Nt.Res, Gc.Fn.run(q, Do.Fun.name(d), ws, s, fs), Nt.Ins.run(q, Do.Fun.body(d), ws, s, fs), Gt.fun.code(d, q, ws, s, fs, find, len)))

def up.two(+n: Nat, +x: Nat) -> Gc.Le(3n+n, Nat.add(x, 3n+n)):
  L.le.up(x, 3n+n)

# The offer
# ---------

# with room
def now(+y0: Rt.Layout, +fine: Gc.Layout.fine(Sl.Layout.role(y0)), +after: Gc.Le(40n, Rt.Layout.start(Sl.Layout.role(y0))), +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cl.Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +front: Ks.Front(Sl.Layout.role(y0), Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count())), +pays: Py.Pays, +pf: Oo.Fine(pays), +ns: Nm.Names, +us: List<&2, B.Func>, +asks: Ch.Asks(y0, pays, b, gs),
  +y2: S.Bytes(), +i2: S.Bytes(), +us2: List<&2, S.Bytes()>, +pt: Nat, +pm: Nat, +pk: Maybe<&2, Fl.Val>, +pj: S.Bytes(), +pu: List<&2, S.Bytes()>, +pa: List<&2, S.Bytes()>,
  +e: Ss.Call, +fk: Nt.Fn, +vs: Fl.Val, +name: U32, +mask: U32, +g: Nt.Fn, +path: Pa.Path, +kr: Nat, +real: Pa.Offer, +held: Sa.Held.fine(cs, Ro.Run{q, y2, i2, us2}, Fl.Frame{fk, vs}, Sa.Held{g, path, kr, real, Th.Mine{Nx.Offer(fk, vs, mask), Th.Now.open{}}}), +ends: Ss.T(Sa.Call.ends_with_frames(e)), +rs: List<&2, Sa.Row>,
  +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Ro.Table(Pa.Offer), +rest: List<&2, S.Bytes()>, +asked: List<&2, S.Bytes()>, +n: Nat, +few: Gc.Le(1n+n, Ma.Args.most()),
  +bs0: Nat, +nf: Ns.Names.fine(ns), +ens: Sb.Has.ensure(Sl.Layout.role(y0), gs), +fd: Fo.Found(b, bs0, Sl.Layout.role(y0), pays, Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count()), Bl.Block.funs(Ma.Code.block(b), ns, Bl.No()), gs), +c129: Gc.Le(129n, U32.to_nat(Sl.Slots.count())), +ef: {B.Names.fn(Ns.Names.of(ns, us), name) == Some{fk} : Maybe<&2, Nt.Fn>}, +fv: Gc.Le(Fl.Val.length(vs), 31n), isr: Ro.Offer.is_real(Ro.Run{q, y2, i2, us2}, Nx.Offer(fk, vs, mask)), right: Th.Mines.right(Ro.Run{q, y2, i2, us2}, Sa.Rows.mines(rs)), +ws: T.Mem(), +ew: {Nv.Wds.length(ws) == n : Nat}, +m: T.Mem(), +r: Gc.Regs, +ge: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), +runs: Sa.Main.runs(Sa.Role{Ss.Fix{Sl.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count())}, cs, q}, Ro.Run{q, y2, i2, us2}, Sa.Place{pt, pm, pk, pj, pu, pa}, Sa.Now.call{e}, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Ss.Go.jump{Ss.Call.fn(e)}, ws, Ss.Here{m, r, ge, new, old}), +room: Gc.Le(Nat.add(2n+n, Gc.Regs.hp(r)), Hp.Regs.lim(r)), +fu: Nat) ->
  St.Main.next(Ns.Names.of(ns, us), Sa.Role{Ss.Fix{Sl.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count())}, cs, q}, Ro.Run{q, y2, i2, us2}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, St.Offers.far(Sa.Place{pt, pm, pk, pj, pu, pa}), Offer.steps(max, U32.to_nat(Sl.Slots.count()), ns), fu, Gc.Fn.run(fu, Nt.Fn.rt{Ma.Code.offer(b, n, bs0)}, List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), R.St(m, r, ge), gs)):
  Nl.later(Ns.Names.of(ns, us), Sa.Role{Ss.Fix{Sl.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count())}, cs, q}, Ro.Run{q, y2, i2, us2}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, St.Offers.far(Sa.Place{pt, pm, pk, pj, pu, pa}), 1n+Rm.Need(max, U32.to_nat(Sl.Slots.count()), ns), Offer.steps(max, U32.to_nat(Sl.Slots.count()), ns), 0n, fu, Gc.Fn.run(fu, Nt.Fn.rt{Ma.Code.offer(b, n, bs0)}, List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), R.St(m, r, ge), gs), K.le.trans(1n+Rm.Need(max, U32.to_nat(Sl.Slots.count()), ns), 3n+Rm.Need(max, U32.to_nat(Sl.Slots.count()), ns), Offer.steps(max, U32.to_nat(Sl.Slots.count()), ns), L.le.up(2n, 1n+Rm.Need(max, U32.to_nat(Sl.Slots.count()), ns)), up.two(Rm.Need(max, U32.to_nat(Sl.Slots.count()), ns), Gc.Steps(max))),
    Ol.room.next(Sl.Layout.role(y0), fine, after, max, st, ps, gs, b, Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count()), cs, q, front, pays, pf, ns, us, y2, i2, us2, pt, pm, pk, pj, pu, pa, e, fk, vs, name, mask, g, path, kr, real, held, ends, rs, got, sent, lent, wait, open, work, rest, asked, ws, n, ew, few, m, r, ge, new, old, runs, room, bs0, nf, ens, fd, c129, ef, fv, isr, right, fu, runs))

# after a collection: it goes on with q steps
def again(+y0: Rt.Layout, +fine: Gc.Layout.fine(Sl.Layout.role(y0)), +after: Gc.Le(40n, Rt.Layout.start(Sl.Layout.role(y0))), +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cl.Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +front: Ks.Front(Sl.Layout.role(y0), Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count())), +pays: Py.Pays, +pf: Oo.Fine(pays), +ns: Nm.Names, +us: List<&2, B.Func>, +asks: Ch.Asks(y0, pays, b, gs),
  +y2: S.Bytes(), +i2: S.Bytes(), +us2: List<&2, S.Bytes()>, +pt: Nat, +pm: Nat, +pk: Maybe<&2, Fl.Val>, +pj: S.Bytes(), +pu: List<&2, S.Bytes()>, +pa: List<&2, S.Bytes()>,
  +e: Ss.Call, +fk: Nt.Fn, +vs: Fl.Val, +name: U32, +mask: U32, +g: Nt.Fn, +path: Pa.Path, +kr: Nat, +real: Pa.Offer, +held: Sa.Held.fine(cs, Ro.Run{q, y2, i2, us2}, Fl.Frame{fk, vs}, Sa.Held{g, path, kr, real, Th.Mine{Nx.Offer(fk, vs, mask), Th.Now.open{}}}), +ends: Ss.T(Sa.Call.ends_with_frames(e)), +rs: List<&2, Sa.Row>,
  +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Ro.Table(Pa.Offer), +rest: List<&2, S.Bytes()>, +asked: List<&2, S.Bytes()>, +n: Nat, +few: Gc.Le(1n+n, Ma.Args.most()),
  +bs0: Nat, +nf: Ns.Names.fine(ns), +ens: Sb.Has.ensure(Sl.Layout.role(y0), gs), +fd: Fo.Found(b, bs0, Sl.Layout.role(y0), pays, Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count()), Bl.Block.funs(Ma.Code.block(b), ns, Bl.No()), gs), +c129: Gc.Le(129n, U32.to_nat(Sl.Slots.count())), +ef: {B.Names.fn(Ns.Names.of(ns, us), name) == Some{fk} : Maybe<&2, Nt.Fn>}, +fv: Gc.Le(Fl.Val.length(vs), 31n), isr: Ro.Offer.is_real(Ro.Run{q, y2, i2, us2}, Nx.Offer(fk, vs, mask)), right: Th.Mines.right(Ro.Run{q, y2, i2, us2}, Sa.Rows.mines(rs)), +q9: Nat, +res: Nt.Res, +us9: T.Mem(), h: Ss.Here, run: {res == Ss.Go.run(q9, Ss.Go.goto{Nt.Wd.hdr{0n, Nt.Fn.rt{Ma.Code.offer(b, n, bs0)}}}, us9, Ss.Here.state(h), gs) : Nt.Res}, room: Ss.Here.room(h, 2n+n), site: Site(Sa.Role{Ss.Fix{Sl.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count())}, cs, q}, Ro.Run{q, y2, i2, us2}, Sa.Place{pt, pm, pk, pj, pu, pa}, Sa.Now.call{e}, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Ss.Go.jump{Ss.Call.fn(e)}, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g), n, us9, h)) -> St.Main.next(Ns.Names.of(ns, us), Sa.Role{Ss.Fix{Sl.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count())}, cs, q}, Ro.Run{q, y2, i2, us2}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, St.Offers.far(Sa.Place{pt, pm, pk, pj, pu, pa}), Offer.steps(max, U32.to_nat(Sl.Slots.count()), ns), 2n+q9, res):
  match h run room site:
    case Ss.Here{+m, +r, +ge, +new, +old} +run +room Tuple{+ws, Tuple{+e9, Tuple{+ew, +runs}}}:
      +ls = List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g))
      +er = {Equal.trans(Nt.Res, res, Gc.Wd.run(q9, Nt.Wd.hdr{0n, Nt.Fn.rt{Ma.Code.offer(b, n, bs0)}}, ls, R.St(m, r, ge), gs), Gc.Fn.run(q9, Nt.Fn.rt{Ma.Code.offer(b, n, bs0)}, List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), R.St(m, r, ge), gs), (%e9 : {res == Gc.Wd.run(q9, Nt.Wd.hdr{0n, Nt.Fn.rt{Ma.Code.offer(b, n, bs0)}}, _, R.St(m, r, ge), gs) : Nt.Res}; run),
        word.jump(Ma.Fun.offer(b, bs0, Sl.Layout.role(y0), pays, n), q9, ls, R.St(m, r, ge), gs, Fo.found.offer(b, bs0, Sl.Layout.role(y0), pays, Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count()), Bl.Block.funs(Ma.Code.block(b), ns, Bl.No()), gs, n, few, fd), (%Equal.sym(Nat, Nv.Wds.length(List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g))), 4n+n, Sw.words.len(ws, n, ew, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)) : {Nat.is_eq(4n+n, _) == True{} : Bool}; K.eq.refl(4n+n)))) : {res == Gc.Fn.run(q9, Nt.Fn.rt{Ma.Code.offer(b, n, bs0)}, List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), R.St(m, r, ge), gs) : Nt.Res}}
      %Equal.sym(Nt.Res, res, Gc.Fn.run(q9, Nt.Fn.rt{Ma.Code.offer(b, n, bs0)}, List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), R.St(m, r, ge), gs), er) : St.Main.next(Ns.Names.of(ns, us), Sa.Role{Ss.Fix{Sl.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count())}, cs, q}, Ro.Run{q, y2, i2, us2}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, St.Offers.far(Sa.Place{pt, pm, pk, pj, pu, pa}), Offer.steps(max, U32.to_nat(Sl.Slots.count()), ns), 2n+q9, _)
      Nl.later(Ns.Names.of(ns, us), Sa.Role{Ss.Fix{Sl.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count())}, cs, q}, Ro.Run{q, y2, i2, us2}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, St.Offers.far(Sa.Place{pt, pm, pk, pj, pu, pa}), 1n+Rm.Need(max, U32.to_nat(Sl.Slots.count()), ns), Offer.steps(max, U32.to_nat(Sl.Slots.count()), ns), 2n, q9, Gc.Fn.run(q9, Nt.Fn.rt{Ma.Code.offer(b, n, bs0)}, List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), R.St(m, r, ge), gs), up.two(Rm.Need(max, U32.to_nat(Sl.Slots.count()), ns), Gc.Steps(max)),
        Ol.room.next(Sl.Layout.role(y0), fine, after, max, st, ps, gs, b, Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count()), cs, q, front, pays, pf, ns, us, y2, i2, us2, pt, pm, pk, pj, pu, pa, e, fk, vs, name, mask, g, path, kr, real, held, ends, rs, got, sent, lent, wait, open, work, rest, asked, ws, n, ew, few, m, r, ge, new, old, runs, Ge.room.to(r, 2n+n, room), bs0, nf, ens, fd, c129, ef, fv, isr, right, q9, runs))

# what a run of Rt.collect with p steps comes to
def comes(+y0: Rt.Layout, +fine: Gc.Layout.fine(Sl.Layout.role(y0)), +after: Gc.Le(40n, Rt.Layout.start(Sl.Layout.role(y0))), +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cl.Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +front: Ks.Front(Sl.Layout.role(y0), Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count())), +pays: Py.Pays, +pf: Oo.Fine(pays), +ns: Nm.Names, +us: List<&2, B.Func>, +asks: Ch.Asks(y0, pays, b, gs),
  +y2: S.Bytes(), +i2: S.Bytes(), +us2: List<&2, S.Bytes()>, +pt: Nat, +pm: Nat, +pk: Maybe<&2, Fl.Val>, +pj: S.Bytes(), +pu: List<&2, S.Bytes()>, +pa: List<&2, S.Bytes()>,
  +e: Ss.Call, +fk: Nt.Fn, +vs: Fl.Val, +name: U32, +mask: U32, +g: Nt.Fn, +path: Pa.Path, +kr: Nat, +real: Pa.Offer, +held: Sa.Held.fine(cs, Ro.Run{q, y2, i2, us2}, Fl.Frame{fk, vs}, Sa.Held{g, path, kr, real, Th.Mine{Nx.Offer(fk, vs, mask), Th.Now.open{}}}), +ends: Ss.T(Sa.Call.ends_with_frames(e)), +rs: List<&2, Sa.Row>,
  +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Ro.Table(Pa.Offer), +rest: List<&2, S.Bytes()>, +asked: List<&2, S.Bytes()>, +n: Nat, +few: Gc.Le(1n+n, Ma.Args.most()),
  +bs0: Nat, +nf: Ns.Names.fine(ns), +ens: Sb.Has.ensure(Sl.Layout.role(y0), gs), +fd: Fo.Found(b, bs0, Sl.Layout.role(y0), pays, Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count()), Bl.Block.funs(Ma.Code.block(b), ns, Bl.No()), gs), +c129: Gc.Le(129n, U32.to_nat(Sl.Slots.count())), +ef: {B.Names.fn(Ns.Names.of(ns, us), name) == Some{fk} : Maybe<&2, Nt.Fn>}, +fv: Gc.Le(Fl.Val.length(vs), 31n), isr: Ro.Offer.is_real(Ro.Run{q, y2, i2, us2}, Nx.Offer(fk, vs, mask)), right: Th.Mines.right(Ro.Run{q, y2, i2, us2}, Sa.Rows.mines(rs)), +p: Nat, +res: Nt.Res, h: Ch.Asked(o9 => vs9 => h9 => Site(Sa.Role{Ss.Fix{Sl.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count())}, cs, q}, Ro.Run{q, y2, i2, us2}, Sa.Place{pt, pm, pk, pj, pu, pa}, Sa.Now.call{e}, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Ss.Go.jump{Ss.Call.fn(e)}, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g), n, vs9, h9), max, gs, Nt.Fn.rt{Ma.Code.offer(b, n, bs0)}, 2n+n, p, res)) -> St.Main.next(Ns.Names.of(ns, us), Sa.Role{Ss.Fix{Sl.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count())}, cs, q}, Ro.Run{q, y2, i2, us2}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, St.Offers.far(Sa.Place{pt, pm, pk, pj, pu, pa}), Offer.steps(max, U32.to_nat(Sl.Slots.count()), ns), 1n+p, res):
  match h:
    case Inl{short}:
      Inl{Inl{Inr{Nl.more(Gc.Steps(max), Offer.steps(max, U32.to_nat(Sl.Slots.count()), ns), 1n, p, res, (%K.add.comm(3n+Rm.Need(max, U32.to_nat(Sl.Slots.count()), ns), Gc.Steps(max)) : Gc.Le(1n+Gc.Steps(max), _); L.le.up(2n+Rm.Need(max, U32.to_nat(Sl.Slots.count()), ns), Gc.Steps(max))), short)}}}
    case Inr{Inl{Tuple{+z, +e9}}}:
      Inl{Inr{Inl{Inl{(z, e9)}}}}
    case Inr{Inr{Tuple{+q9, Tuple{+us9, Tuple{+h9, Tuple{+ep, Tuple{+run, Tuple{+room, +site}}}}}}}}:
      %Equal.sym(Nat, p, 1n+q9, ep) : St.Main.next(Ns.Names.of(ns, us), Sa.Role{Ss.Fix{Sl.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count())}, cs, q}, Ro.Run{q, y2, i2, us2}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, St.Offers.far(Sa.Place{pt, pm, pk, pj, pu, pa}), Offer.steps(max, U32.to_nat(Sl.Slots.count()), ns), 1n+_, res)
      again(y0, fine, after, max, st, ps, gs, b, cs, q, front, pays, pf, ns, us, asks, y2, i2, us2, pt, pm, pk, pj, pu, pa, e, fk, vs, name, mask, g, path, kr, real, held, ends, rs, got, sent, lent, wait, open, work, rest, asked, n, few, bs0, nf, ens, fd, c129, ef, fv, isr, right, q9, res, us9, h9, run, room, site)

# The words of the function
# -------------------------

def more.name(name: U32, +m: T.Mem(), +new: Lv.Spots(), +old: Lv.Spots()) -> Ah.Holds(Gc.Tree.leaf{S.Wd.u32(name)}, m, new, old, S.Wd.u32(name)):
  match name:
    case U32{+w}:
      Inl{({==}, {==})}

def more.pure(name: U32) -> {Gc.Wd.is_arr(S.Wd.u32(name)) == False{} : Bool}:
  match name:
    case U32{+w}:
      {==}

def more.all(+n: Nat, +f: Nt.Fn, +name: U32, +mask: U32, +g: Nt.Fn, +m: T.Mem(), +new: Lv.Spots(), +old: Lv.Spots()) -> Ah.Holds.all(Wo.Leaves(Sw.More(n, f, S.Wd.u32(name), S.Wd.u32(mask), g)), m, new, old, Sw.More(n, f, S.Wd.u32(name), S.Wd.u32(mask), g)):
  (Inl{({==}, {==})}, (more.name(name, m, new, old), (more.name(mask, m, new, old), (Inl{({==}, {==})}, Unit{}))))

# the code of a function that asks for room, after the test
def inner(f: Nt.Fun) -> Nt.Ins:
  match f:
    case Nt.Fun{_, _, Nt.Ins.if{_, _, _, _, c}}:
      c
    case _:
      Nt.Ins.trap{}

def few.ask(+n: Nat, +few: Gc.Le(1n+n, Ma.Args.most())) -> Gc.Le(2n+n, U32.to_nat(Gc.Ask.most())):
  K.le.trans(2n+n, U32.to_nat(25), U32.to_nat(Gc.Ask.most()), few, Gn.lit.le(25, Gc.Ask.most(), {==}))

def few.words(+n: Nat, +few: Gc.Le(1n+n, Ma.Args.most())) -> Gc.Le(4n+n, U32.to_nat(40)):
  K.le.trans(4n+n, 27n, U32.to_nat(40), few, {==})

# Without room
# ------------

def far.at(+y0: Rt.Layout, +fine: Gc.Layout.fine(Sl.Layout.role(y0)), +after: Gc.Le(40n, Rt.Layout.start(Sl.Layout.role(y0))), +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cl.Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +front: Ks.Front(Sl.Layout.role(y0), Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count())), +pays: Py.Pays, +pf: Oo.Fine(pays), +ns: Nm.Names, +us: List<&2, B.Func>, +asks: Ch.Asks(y0, pays, b, gs),
  +y2: S.Bytes(), +i2: S.Bytes(), +us2: List<&2, S.Bytes()>, +pt: Nat, +pm: Nat, +pk: Maybe<&2, Fl.Val>, +pj: S.Bytes(), +pu: List<&2, S.Bytes()>, +pa: List<&2, S.Bytes()>,
  +e: Ss.Call, +fk: Nt.Fn, +vs: Fl.Val, +name: U32, +mask: U32, +g: Nt.Fn, +path: Pa.Path, +kr: Nat, +real: Pa.Offer, +held: Sa.Held.fine(cs, Ro.Run{q, y2, i2, us2}, Fl.Frame{fk, vs}, Sa.Held{g, path, kr, real, Th.Mine{Nx.Offer(fk, vs, mask), Th.Now.open{}}}), +ends: Ss.T(Sa.Call.ends_with_frames(e)), +rs: List<&2, Sa.Row>,
  +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Ro.Table(Pa.Offer), +rest: List<&2, S.Bytes()>, +asked: List<&2, S.Bytes()>, +n: Nat, +few: Gc.Le(1n+n, Ma.Args.most()),
  +bs0: Nat, +nf: Ns.Names.fine(ns), +ens: Sb.Has.ensure(Sl.Layout.role(y0), gs), +fd: Fo.Found(b, bs0, Sl.Layout.role(y0), pays, Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count()), Bl.Block.funs(Ma.Code.block(b), ns, Bl.No()), gs), +c129: Gc.Le(129n, U32.to_nat(Sl.Slots.count())), +ef: {B.Names.fn(Ns.Names.of(ns, us), name) == Some{fk} : Maybe<&2, Nt.Fn>}, +fv: Gc.Le(Fl.Val.length(vs), 31n), isr: Ro.Offer.is_real(Ro.Run{q, y2, i2, us2}, Nx.Offer(fk, vs, mask)), right: Th.Mines.right(Ro.Run{q, y2, i2, us2}, Sa.Rows.mines(rs)), +ws: T.Mem(), +ew: {Nv.Wds.length(ws) == n : Nat}, +m: T.Mem(), +r: Gc.Regs, +ge: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), +at: Sa.Run.at(Ro.Run{q, y2, i2, us2}, Sa.Place{pt, pm, pk, pj, pu, pa}, Ss.Call.step(Fs.Prog.blocks(q), Sa.Now.on(Sa.Now.call{e}, Sa.Rows.real(Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs})))), +fines: Sa.Rows.fine(cs, Ro.Run{q, y2, i2, us2}, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs}), +zero: Sa.Low.at(Ss.Here{m, r, ge, new, old}, Ma.Rest.at(), 0n), +suits: Gc.And({Ss.Go.fn(Ss.Go.jump{Ss.Call.fn(e)}) == Some{Ss.Call.fn(Sa.Now.on(Sa.Now.call{e}, Sa.Rows.role(b, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs})))} : Maybe<&2, Nt.Fn>}, Ss.T(Ss.Go.suits(Ss.Go.jump{Ss.Call.fn(e)}, Sa.Now.on(Sa.Now.call{e}, Sa.Rows.role(b, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs}))))), +live: Hp.Live(Sl.Layout.role(y0), Gc.Lim.none{}, max, r, ge, new, old), +flats: Ah.Flats(m, max), +all: Ah.Holds.all(Ss.Call.trees(Sa.Now.on(Sa.Now.call{e}, Sa.Rows.role(b, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs}))), m, new, old, ws), +good: Ss.T(Ss.Call.is_good(Sa.Now.on(Sa.Now.call{e}, Sa.Rows.role(b, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs})))), +talks: Sa.Main.talks(Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Sa.Place{pt, pm, pk, pj, pu, pa}), +ss: Th.Seens(), +keeps: Ch.Keeps(Sl.Slots.of(y0), ss, Ss.Here{m, r, ge, new, old}), +has: Ch.Knows(Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs}, ss, Ss.Here{m, r, ge, new, old}), +p: Nat, +count: {Gc.Tree.count(Re.Trees.append(Ss.Call.trees(Sa.Now.on(Sa.Now.call{e}, Sa.Rows.role(b, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs}))), Wo.Leaves(Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)))) == 4n+n : Nat}, +own: {Gc.Tree.count(Ss.Call.trees(Sa.Now.on(Sa.Now.call{e}, Sa.Rows.role(b, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs})))) == n : Nat}) -> St.Main.next(Ns.Names.of(ns, us), Sa.Role{Ss.Fix{Sl.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count())}, cs, q}, Ro.Run{q, y2, i2, us2}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, St.Offers.far(Sa.Place{pt, pm, pk, pj, pu, pa}), Offer.steps(max, U32.to_nat(Sl.Slots.count()), ns), 1n+p, Gc.Fn.run(p, Nt.Fn.rt{Sel.Rt.collect(4n+n)}, List.append(&2, Nt.Wd, List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), [Nt.Wd.num{2n+n}, Nt.Wd.hdr{0n, Nt.Fn.rt{Ma.Code.offer(b, n, bs0)}}]), R.St(m, r, ge), gs)):
  +zs = Ss.Call.trees(Sa.Now.on(Sa.Now.call{e}, Sa.Rows.role(b, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs})))
  +l = {Wo.is.list(zs, m, new, old, ws, all) : Wo.Is.list(zs)}
  %count : St.Main.next(Ns.Names.of(ns, us), Sa.Role{Ss.Fix{Sl.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count())}, cs, q}, Ro.Run{q, y2, i2, us2}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, St.Offers.far(Sa.Place{pt, pm, pk, pj, pu, pa}), Offer.steps(max, U32.to_nat(Sl.Slots.count()), ns), 1n+p, Gc.Fn.run(p, Nt.Fn.rt{Sel.Rt.collect(_)}, List.append(&2, Nt.Wd, List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), [Nt.Wd.num{2n+n}, Nt.Wd.hdr{0n, Nt.Fn.rt{Ma.Code.offer(b, n, bs0)}}]), R.St(m, r, ge), gs))
  comes(y0, fine, after, max, st, ps, gs, b, cs, q, front, pays, pf, ns, us, asks, y2, i2, us2, pt, pm, pk, pj, pu, pa, e, fk, vs, name, mask, g, path, kr, real, held, ends, rs, got, sent, lent, wait, open, work, rest, asked, n, few, bs0, nf, ens, fd, c129, ef, fv, isr, right, p, Gc.Fn.run(p, Nt.Fn.rt{Sel.Rt.collect(Gc.Tree.count(Re.Trees.append(Ss.Call.trees(Sa.Now.on(Sa.Now.call{e}, Sa.Rows.role(b, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs}))), Wo.Leaves(Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)))))}, List.append(&2, Nt.Wd, List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), [Nt.Wd.num{2n+n}, Nt.Wd.hdr{0n, Nt.Fn.rt{Ma.Code.offer(b, n, bs0)}}]), R.St(m, r, ge), gs),
    Ch.asked(o9 => vs9 => h9 => Site(Sa.Role{Ss.Fix{Sl.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count())}, cs, q}, Ro.Run{q, y2, i2, us2}, Sa.Place{pt, pm, pk, pj, pu, pa}, Sa.Now.call{e}, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Ss.Go.jump{Ss.Call.fn(e)}, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g), n, vs9, h9), y0, pays, max, st, ps, gs, b, asks, ss, Ss.Here{m, r, ge, new, old}, keeps, (live, flats), List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), Re.Trees.append(Ss.Call.trees(Sa.Now.on(Sa.Now.call{e}, Sa.Rows.role(b, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs}))), Wo.Leaves(Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g))), Wo.pure(zs, Wo.Leaves(Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), l, Pu.call(Sa.Now.on(Sa.Now.call{e}, Sa.Rows.role(b, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs}))), ({==}, (more.pure(name), (more.pure(mask), ({==}, Unit{}))))),
      Wo.join(zs, Wo.Leaves(Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), m, new, old, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g), all, more.all(n, Ss.Call.fn(e), name, mask, g, m, new, old)), (%Equal.sym(Nat, Gc.Tree.count(Re.Trees.append(Ss.Call.trees(Sa.Now.on(Sa.Now.call{e}, Sa.Rows.role(b, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs}))), Wo.Leaves(Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)))), 4n+n, count) : Gc.Le(_, U32.to_nat(40)); few.words(n, few)), 2n+n, few.ask(n, few), Nt.Fn.rt{Ma.Code.offer(b, n, bs0)}, p,
      +vs9 => +h9 => back => site.of(Ss.Fix{Sl.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots.of(y0), cs, q, Ro.Run{q, y2, i2, us2}, Sa.Place{pt, pm, pk, pj, pu, pa}, Sa.Now.call{e}, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Ss.Here{m, r, ge, new, old}, ss, Ss.Go.jump{Ss.Call.fn(e)}, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g), n, own, l, suits, at, fines, zero, good, talks, has, vs9, h9, back)))

def far(+y0: Rt.Layout, +fine: Gc.Layout.fine(Sl.Layout.role(y0)), +after: Gc.Le(40n, Rt.Layout.start(Sl.Layout.role(y0))), +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cl.Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +front: Ks.Front(Sl.Layout.role(y0), Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count())), +pays: Py.Pays, +pf: Oo.Fine(pays), +ns: Nm.Names, +us: List<&2, B.Func>, +asks: Ch.Asks(y0, pays, b, gs),
  +y2: S.Bytes(), +i2: S.Bytes(), +us2: List<&2, S.Bytes()>, +pt: Nat, +pm: Nat, +pk: Maybe<&2, Fl.Val>, +pj: S.Bytes(), +pu: List<&2, S.Bytes()>, +pa: List<&2, S.Bytes()>,
  +e: Ss.Call, +fk: Nt.Fn, +vs: Fl.Val, +name: U32, +mask: U32, +g: Nt.Fn, +path: Pa.Path, +kr: Nat, +real: Pa.Offer, +held: Sa.Held.fine(cs, Ro.Run{q, y2, i2, us2}, Fl.Frame{fk, vs}, Sa.Held{g, path, kr, real, Th.Mine{Nx.Offer(fk, vs, mask), Th.Now.open{}}}), +ends: Ss.T(Sa.Call.ends_with_frames(e)), +rs: List<&2, Sa.Row>,
  +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Ro.Table(Pa.Offer), +rest: List<&2, S.Bytes()>, +asked: List<&2, S.Bytes()>, +n: Nat, +few: Gc.Le(1n+n, Ma.Args.most()),
  +bs0: Nat, +nf: Ns.Names.fine(ns), +ens: Sb.Has.ensure(Sl.Layout.role(y0), gs), +fd: Fo.Found(b, bs0, Sl.Layout.role(y0), pays, Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count()), Bl.Block.funs(Ma.Code.block(b), ns, Bl.No()), gs), +c129: Gc.Le(129n, U32.to_nat(Sl.Slots.count())), +ef: {B.Names.fn(Ns.Names.of(ns, us), name) == Some{fk} : Maybe<&2, Nt.Fn>}, +fv: Gc.Le(Fl.Val.length(vs), 31n), isr: Ro.Offer.is_real(Ro.Run{q, y2, i2, us2}, Nx.Offer(fk, vs, mask)), right: Th.Mines.right(Ro.Run{q, y2, i2, us2}, Sa.Rows.mines(rs)), +ws: T.Mem(), +ew: {Nv.Wds.length(ws) == n : Nat}, +m: T.Mem(), +r: Gc.Regs, +ge: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), +at: Sa.Run.at(Ro.Run{q, y2, i2, us2}, Sa.Place{pt, pm, pk, pj, pu, pa}, Ss.Call.step(Fs.Prog.blocks(q), Sa.Now.on(Sa.Now.call{e}, Sa.Rows.real(Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs})))), +fines: Sa.Rows.fine(cs, Ro.Run{q, y2, i2, us2}, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs}), +zero: Sa.Low.at(Ss.Here{m, r, ge, new, old}, Ma.Rest.at(), 0n), +suits: Gc.And({Ss.Go.fn(Ss.Go.jump{Ss.Call.fn(e)}) == Some{Ss.Call.fn(Sa.Now.on(Sa.Now.call{e}, Sa.Rows.role(b, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs})))} : Maybe<&2, Nt.Fn>}, Ss.T(Ss.Go.suits(Ss.Go.jump{Ss.Call.fn(e)}, Sa.Now.on(Sa.Now.call{e}, Sa.Rows.role(b, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs}))))), +live: Hp.Live(Sl.Layout.role(y0), Gc.Lim.none{}, max, r, ge, new, old), +flats: Ah.Flats(m, max), +all: Ah.Holds.all(Ss.Call.trees(Sa.Now.on(Sa.Now.call{e}, Sa.Rows.role(b, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs}))), m, new, old, ws), +good: Ss.T(Ss.Call.is_good(Sa.Now.on(Sa.Now.call{e}, Sa.Rows.role(b, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs})))), +talks: Sa.Main.talks(Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Sa.Place{pt, pm, pk, pj, pu, pa}), +ss: Th.Seens(), +keeps: Ch.Keeps(Sl.Slots.of(y0), ss, Ss.Here{m, r, ge, new, old}), +has: Ch.Knows(Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs}, ss, Ss.Here{m, r, ge, new, old}), +fits: {Nt.Nat.fits(Nat.add(2n+n, Gc.Regs.hp(r))) == True{} : Bool}, +lt: Gc.Le(1n+Hp.Regs.lim(r), Nat.add(2n+n, Gc.Regs.hp(r))), fu: Nat) -> St.Main.next(Ns.Names.of(ns, us), Sa.Role{Ss.Fix{Sl.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count())}, cs, q}, Ro.Run{q, y2, i2, us2}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, St.Offers.far(Sa.Place{pt, pm, pk, pj, pu, pa}), Offer.steps(max, U32.to_nat(Sl.Slots.count()), ns), fu, Gc.Fn.run(fu, Nt.Fn.rt{Ma.Code.offer(b, n, bs0)}, List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), R.St(m, r, ge), gs)):
  match fu:
    case 0n:
      Inl{Inl{Inr{(Ge.body.ask(0n, 1n+n, Nt.Fn.rt{Ma.Code.offer(b, n, bs0)}, 4n+n, inner(Ma.Fun.offer(b, bs0, Sl.Layout.role(y0), pays, n)), List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), Sw.words.len(ws, n, ew, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g), m, r, ge, gs, Fo.found.offer(b, bs0, Sl.Layout.role(y0), pays, Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count()), Bl.Block.funs(Ma.Code.block(b), ns, Bl.No()), gs, n, few, fd), fits, lt), {==})}}}
    case 1n+(+p):
      +zs = Ss.Call.trees(Sa.Now.on(Sa.Now.call{e}, Sa.Rows.role(b, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs})))
      +own = {Equal.trans(Nat, Gc.Tree.count(zs), Nv.Wds.length(ws), n, Equal.sym(Nat, Nv.Wds.length(ws), Gc.Tree.count(zs), Cp.all.count(zs, m, new, old, ws, all)), ew) : {Gc.Tree.count(zs) == n : Nat}}
      +count = {Equal.trans(Nat, Gc.Tree.count(Re.Trees.append(Ss.Call.trees(Sa.Now.on(Sa.Now.call{e}, Sa.Rows.role(b, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs}))), Wo.Leaves(Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)))), Nv.Wds.length(List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g))), 4n+n, Equal.sym(Nat, Nv.Wds.length(List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g))), Gc.Tree.count(Re.Trees.append(Ss.Call.trees(Sa.Now.on(Sa.Now.call{e}, Sa.Rows.role(b, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs}))), Wo.Leaves(Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)))), Cp.all.count(Re.Trees.append(Ss.Call.trees(Sa.Now.on(Sa.Now.call{e}, Sa.Rows.role(b, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs}))), Wo.Leaves(Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g))), m, new, old, List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), Wo.join(zs, Wo.Leaves(Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), m, new, old, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g), all, more.all(n, Ss.Call.fn(e), name, mask, g, m, new, old)))), Sw.words.len(ws, n, ew, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)) : {Gc.Tree.count(Re.Trees.append(Ss.Call.trees(Sa.Now.on(Sa.Now.call{e}, Sa.Rows.role(b, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs}))), Wo.Leaves(Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)))) == 4n+n : Nat}}
      %Equal.sym(Nt.Res, Gc.Fn.run(1n+p, Nt.Fn.rt{Ma.Code.offer(b, n, bs0)}, List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), R.St(m, r, ge), gs), Gc.Fn.run(p, Nt.Fn.rt{Sel.Rt.collect(4n+n)}, List.append(&2, Nt.Wd, List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), [Nt.Wd.num{2n+n}, Nt.Wd.hdr{0n, Nt.Fn.rt{Ma.Code.offer(b, n, bs0)}}]), R.St(m, r, ge), gs), Ge.fun.ask(p, 1n+n, Nt.Fn.rt{Ma.Code.offer(b, n, bs0)}, 4n+n, inner(Ma.Fun.offer(b, bs0, Sl.Layout.role(y0), pays, n)), List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), Sw.words.len(ws, n, ew, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g), m, r, ge, gs, Fo.found.offer(b, bs0, Sl.Layout.role(y0), pays, Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count()), Bl.Block.funs(Ma.Code.block(b), ns, Bl.No()), gs, n, few, fd), fits, lt)) : St.Main.next(Ns.Names.of(ns, us), Sa.Role{Ss.Fix{Sl.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count())}, cs, q}, Ro.Run{q, y2, i2, us2}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, St.Offers.far(Sa.Place{pt, pm, pk, pj, pu, pa}), Offer.steps(max, U32.to_nat(Sl.Slots.count()), ns), 1n+p, _)
      far.at(y0, fine, after, max, st, ps, gs, b, cs, q, front, pays, pf, ns, us, asks, y2, i2, us2, pt, pm, pk, pj, pu, pa, e, fk, vs, name, mask, g, path, kr, real, held, ends, rs, got, sent, lent, wait, open, work, rest, asked, n, few, bs0, nf, ens, fd, c129, ef, fv, isr, right, ws, ew, m, r, ge, new, old, at, fines, zero, suits, live, flats, all, good, talks, ss, keeps, has, p, count, own)

# With room or without
# --------------------

def asks.fine(-y: Rt.Layout, -pays: Py.Pays, -b: Nat, -gs: Cl.Funs(), h: Ch.Asks(y, pays, b, gs)) -> Gc.Layout.fine(Sl.Layout.role(y)):
  (_, (f, _)) = h
  f

def far.parts(+y0: Rt.Layout, +fine: Gc.Layout.fine(Sl.Layout.role(y0)), +after: Gc.Le(40n, Rt.Layout.start(Sl.Layout.role(y0))), +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cl.Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +front: Ks.Front(Sl.Layout.role(y0), Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count())), +pays: Py.Pays, +pf: Oo.Fine(pays), +ns: Nm.Names, +us: List<&2, B.Func>, +asks: Ch.Asks(y0, pays, b, gs),
  +y2: S.Bytes(), +i2: S.Bytes(), +us2: List<&2, S.Bytes()>, +pt: Nat, +pm: Nat, +pk: Maybe<&2, Fl.Val>, +pj: S.Bytes(), +pu: List<&2, S.Bytes()>, +pa: List<&2, S.Bytes()>,
  +e: Ss.Call, +fk: Nt.Fn, +vs: Fl.Val, +name: U32, +mask: U32, +g: Nt.Fn, +path: Pa.Path, +kr: Nat, +real: Pa.Offer, +held: Sa.Held.fine(cs, Ro.Run{q, y2, i2, us2}, Fl.Frame{fk, vs}, Sa.Held{g, path, kr, real, Th.Mine{Nx.Offer(fk, vs, mask), Th.Now.open{}}}), +ends: Ss.T(Sa.Call.ends_with_frames(e)), +rs: List<&2, Sa.Row>,
  +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Ro.Table(Pa.Offer), +rest: List<&2, S.Bytes()>, +asked: List<&2, S.Bytes()>, +n: Nat, +few: Gc.Le(1n+n, Ma.Args.most()),
  +bs0: Nat, +nf: Ns.Names.fine(ns), +ens: Sb.Has.ensure(Sl.Layout.role(y0), gs), +fd: Fo.Found(b, bs0, Sl.Layout.role(y0), pays, Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count()), Bl.Block.funs(Ma.Code.block(b), ns, Bl.No()), gs), +c129: Gc.Le(129n, U32.to_nat(Sl.Slots.count())), +ef: {B.Names.fn(Ns.Names.of(ns, us), name) == Some{fk} : Maybe<&2, Nt.Fn>}, +fv: Gc.Le(Fl.Val.length(vs), 31n), isr: Ro.Offer.is_real(Ro.Run{q, y2, i2, us2}, Nx.Offer(fk, vs, mask)), right: Th.Mines.right(Ro.Run{q, y2, i2, us2}, Sa.Rows.mines(rs)), +ws: T.Mem(), +ew: {Nv.Wds.length(ws) == n : Nat}, +m: T.Mem(), +r: Gc.Regs, +ge: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), +runs: Sa.Main.runs(Sa.Role{Ss.Fix{Sl.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count())}, cs, q}, Ro.Run{q, y2, i2, us2}, Sa.Place{pt, pm, pk, pj, pu, pa}, Sa.Now.call{e}, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Ss.Go.jump{Ss.Call.fn(e)}, ws, Ss.Here{m, r, ge, new, old}), +fits: {Nt.Nat.fits(Nat.add(2n+n, Gc.Regs.hp(r))) == True{} : Bool}, +lt: Gc.Le(1n+Hp.Regs.lim(r), Nat.add(2n+n, Gc.Regs.hp(r))), +fu: Nat, h: Sa.Main.runs(Sa.Role{Ss.Fix{Sl.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count())}, cs, q}, Ro.Run{q, y2, i2, us2}, Sa.Place{pt, pm, pk, pj, pu, pa}, Sa.Now.call{e}, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Ss.Go.jump{Ss.Call.fn(e)}, ws, Ss.Here{m, r, ge, new, old}), kp: Hp.Ex(Th.Seens(), ss => Gc.And(Ch.Keeps(Sl.Slots.of(y0), ss, Ss.Here{m, r, ge, new, old}), Ch.Knows(Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs}, ss, Ss.Here{m, r, ge, new, old})))) -> St.Main.next(Ns.Names.of(ns, us), Sa.Role{Ss.Fix{Sl.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count())}, cs, q}, Ro.Run{q, y2, i2, us2}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, St.Offers.far(Sa.Place{pt, pm, pk, pj, pu, pa}), Offer.steps(max, U32.to_nat(Sl.Slots.count()), ns), fu, Gc.Fn.run(fu, Nt.Fn.rt{Ma.Code.offer(b, n, bs0)}, List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), R.St(m, r, ge), gs)):
  match h kp:
    case Tuple{+at, Tuple{+fines, Tuple{_, Tuple{Tuple{_, +zero}, Tuple{Tuple{+suits, Tuple{Tuple{Tuple{+live, +flats}, _}, Tuple{+all, +good}}}, +talks}}}}} Tuple{+ss, Tuple{+keeps, +has}}:
      far(y0, fine, after, max, st, ps, gs, b, cs, q, front, pays, pf, ns, us, asks, y2, i2, us2, pt, pm, pk, pj, pu, pa, e, fk, vs, name, mask, g, path, kr, real, held, ends, rs, got, sent, lent, wait, open, work, rest, asked, n, few, bs0, nf, ens, fd, c129, ef, fv, isr, right, ws, ew, m, r, ge, new, old, at, fines, zero, suits, live, flats, all, good, talks, ss, keeps, has, fits, lt, fu)

def runs.fits(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +n: Nat, +few: Gc.Le(1n+n, Ma.Args.most()), +max: Nat, +m: T.Mem(), +r: Gc.Regs, +ge: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), +live: Hp.Live(y, Gc.Lim.none{}, max, r, ge, new, old)) -> {Nt.Nat.fits(Nat.add(2n+n, Gc.Regs.hp(r))) == True{} : Bool}:
  Ge.ask.fits(y, fine, Gc.Lim.none{}, max, r, ge, new, old, live, 1n+n, few.ask(n, few))

def any.if(+y0: Rt.Layout, +fine: Gc.Layout.fine(Sl.Layout.role(y0)), +after: Gc.Le(40n, Rt.Layout.start(Sl.Layout.role(y0))), +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cl.Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +front: Ks.Front(Sl.Layout.role(y0), Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count())), +pays: Py.Pays, +pf: Oo.Fine(pays), +ns: Nm.Names, +us: List<&2, B.Func>, +asks: Ch.Asks(y0, pays, b, gs),
  +y2: S.Bytes(), +i2: S.Bytes(), +us2: List<&2, S.Bytes()>, +pt: Nat, +pm: Nat, +pk: Maybe<&2, Fl.Val>, +pj: S.Bytes(), +pu: List<&2, S.Bytes()>, +pa: List<&2, S.Bytes()>,
  +e: Ss.Call, +fk: Nt.Fn, +vs: Fl.Val, +name: U32, +mask: U32, +g: Nt.Fn, +path: Pa.Path, +kr: Nat, +real: Pa.Offer, +held: Sa.Held.fine(cs, Ro.Run{q, y2, i2, us2}, Fl.Frame{fk, vs}, Sa.Held{g, path, kr, real, Th.Mine{Nx.Offer(fk, vs, mask), Th.Now.open{}}}), +ends: Ss.T(Sa.Call.ends_with_frames(e)), +rs: List<&2, Sa.Row>,
  +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Ro.Table(Pa.Offer), +rest: List<&2, S.Bytes()>, +asked: List<&2, S.Bytes()>, +n: Nat, +few: Gc.Le(1n+n, Ma.Args.most()),
  +bs0: Nat, +nf: Ns.Names.fine(ns), +ens: Sb.Has.ensure(Sl.Layout.role(y0), gs), +fd: Fo.Found(b, bs0, Sl.Layout.role(y0), pays, Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count()), Bl.Block.funs(Ma.Code.block(b), ns, Bl.No()), gs), +c129: Gc.Le(129n, U32.to_nat(Sl.Slots.count())), +ef: {B.Names.fn(Ns.Names.of(ns, us), name) == Some{fk} : Maybe<&2, Nt.Fn>}, +fv: Gc.Le(Fl.Val.length(vs), 31n), isr: Ro.Offer.is_real(Ro.Run{q, y2, i2, us2}, Nx.Offer(fk, vs, mask)), right: Th.Mines.right(Ro.Run{q, y2, i2, us2}, Sa.Rows.mines(rs)), +ws: T.Mem(), +ew: {Nv.Wds.length(ws) == n : Nat}, +m: T.Mem(), +r: Gc.Regs, +ge: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), +runs: Sa.Main.runs(Sa.Role{Ss.Fix{Sl.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count())}, cs, q}, Ro.Run{q, y2, i2, us2}, Sa.Place{pt, pm, pk, pj, pu, pa}, Sa.Now.call{e}, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Ss.Go.jump{Ss.Call.fn(e)}, ws, Ss.Here{m, r, ge, new, old}), +live: Hp.Live(Sl.Layout.role(y0), Gc.Lim.none{}, max, r, ge, new, old), +fu: Nat, kp: Hp.Ex(Th.Seens(), ss => Gc.And(Ch.Keeps(Sl.Slots.of(y0), ss, Ss.Here{m, r, ge, new, old}), Ch.Knows(Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs}, ss, Ss.Here{m, r, ge, new, old}))), t: Bool, +et: {Nat.is_lt(Hp.Regs.lim(r), Nat.add(2n+n, Gc.Regs.hp(r))) == t : Bool}) -> St.Main.next(Ns.Names.of(ns, us), Sa.Role{Ss.Fix{Sl.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count())}, cs, q}, Ro.Run{q, y2, i2, us2}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, St.Offers.far(Sa.Place{pt, pm, pk, pj, pu, pa}), Offer.steps(max, U32.to_nat(Sl.Slots.count()), ns), fu, Gc.Fn.run(fu, Nt.Fn.rt{Ma.Code.offer(b, n, bs0)}, List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), R.St(m, r, ge), gs)):
  match t:
    case True{}:
      far.parts(y0, fine, after, max, st, ps, gs, b, cs, q, front, pays, pf, ns, us, asks, y2, i2, us2, pt, pm, pk, pj, pu, pa, e, fk, vs, name, mask, g, path, kr, real, held, ends, rs, got, sent, lent, wait, open, work, rest, asked, n, few, bs0, nf, ens, fd, c129, ef, fv, isr, right, ws, ew, m, r, ge, new, old, runs, runs.fits(Sl.Layout.role(y0), fine, n, few, max, m, r, ge, new, old, live), K.lt.le(Hp.Regs.lim(r), Nat.add(2n+n, Gc.Regs.hp(r)), et), fu, runs, kp)
    case False{}:
      now(y0, fine, after, max, st, ps, gs, b, cs, q, front, pays, pf, ns, us, asks, y2, i2, us2, pt, pm, pk, pj, pu, pa, e, fk, vs, name, mask, g, path, kr, real, held, ends, rs, got, sent, lent, wait, open, work, rest, asked, n, few, bs0, nf, ens, fd, c129, ef, fv, isr, right, ws, ew, m, r, ge, new, old, runs, K.lt.not(Hp.Regs.lim(r), Nat.add(2n+n, Gc.Regs.hp(r)), et), fu)

def any.live(+y0: Rt.Layout, +fine: Gc.Layout.fine(Sl.Layout.role(y0)), +after: Gc.Le(40n, Rt.Layout.start(Sl.Layout.role(y0))), +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cl.Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +front: Ks.Front(Sl.Layout.role(y0), Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count())), +pays: Py.Pays, +pf: Oo.Fine(pays), +ns: Nm.Names, +us: List<&2, B.Func>, +asks: Ch.Asks(y0, pays, b, gs),
  +y2: S.Bytes(), +i2: S.Bytes(), +us2: List<&2, S.Bytes()>, +pt: Nat, +pm: Nat, +pk: Maybe<&2, Fl.Val>, +pj: S.Bytes(), +pu: List<&2, S.Bytes()>, +pa: List<&2, S.Bytes()>,
  +e: Ss.Call, +fk: Nt.Fn, +vs: Fl.Val, +name: U32, +mask: U32, +g: Nt.Fn, +path: Pa.Path, +kr: Nat, +real: Pa.Offer, +held: Sa.Held.fine(cs, Ro.Run{q, y2, i2, us2}, Fl.Frame{fk, vs}, Sa.Held{g, path, kr, real, Th.Mine{Nx.Offer(fk, vs, mask), Th.Now.open{}}}), +ends: Ss.T(Sa.Call.ends_with_frames(e)), +rs: List<&2, Sa.Row>,
  +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Ro.Table(Pa.Offer), +rest: List<&2, S.Bytes()>, +asked: List<&2, S.Bytes()>, +n: Nat, +few: Gc.Le(1n+n, Ma.Args.most()),
  +bs0: Nat, +nf: Ns.Names.fine(ns), +ens: Sb.Has.ensure(Sl.Layout.role(y0), gs), +fd: Fo.Found(b, bs0, Sl.Layout.role(y0), pays, Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count()), Bl.Block.funs(Ma.Code.block(b), ns, Bl.No()), gs), +c129: Gc.Le(129n, U32.to_nat(Sl.Slots.count())), +ef: {B.Names.fn(Ns.Names.of(ns, us), name) == Some{fk} : Maybe<&2, Nt.Fn>}, +fv: Gc.Le(Fl.Val.length(vs), 31n), isr: Ro.Offer.is_real(Ro.Run{q, y2, i2, us2}, Nx.Offer(fk, vs, mask)), right: Th.Mines.right(Ro.Run{q, y2, i2, us2}, Sa.Rows.mines(rs)), +ws: T.Mem(), +ew: {Nv.Wds.length(ws) == n : Nat}, +m: T.Mem(), +r: Gc.Regs, +ge: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), +runs: Sa.Main.runs(Sa.Role{Ss.Fix{Sl.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count())}, cs, q}, Ro.Run{q, y2, i2, us2}, Sa.Place{pt, pm, pk, pj, pu, pa}, Sa.Now.call{e}, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Ss.Go.jump{Ss.Call.fn(e)}, ws, Ss.Here{m, r, ge, new, old}), +fu: Nat, h: Sa.Main.runs(Sa.Role{Ss.Fix{Sl.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count())}, cs, q}, Ro.Run{q, y2, i2, us2}, Sa.Place{pt, pm, pk, pj, pu, pa}, Sa.Now.call{e}, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Ss.Go.jump{Ss.Call.fn(e)}, ws, Ss.Here{m, r, ge, new, old})) -> St.Main.next(Ns.Names.of(ns, us), Sa.Role{Ss.Fix{Sl.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count())}, cs, q}, Ro.Run{q, y2, i2, us2}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, St.Offers.far(Sa.Place{pt, pm, pk, pj, pu, pa}), Offer.steps(max, U32.to_nat(Sl.Slots.count()), ns), fu, Gc.Fn.run(fu, Nt.Fn.rt{Ma.Code.offer(b, n, bs0)}, List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), R.St(m, r, ge), gs)):
  (_, (_, (keeps, (_, ((_, ((((+live, _), _), _))), _))))) = h
  any.if(y0, fine, after, max, st, ps, gs, b, cs, q, front, pays, pf, ns, us, asks, y2, i2, us2, pt, pm, pk, pj, pu, pa, e, fk, vs, name, mask, g, path, kr, real, held, ends, rs, got, sent, lent, wait, open, work, rest, asked, n, few, bs0, nf, ens, fd, c129, ef, fv, isr, right, ws, ew, m, r, ge, new, old, runs, live, fu, Ch.main.in(Ss.Fix{Sl.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots.of(y0), cs, q, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Ss.Here{m, r, ge, new, old}, keeps), Nat.is_lt(Hp.Regs.lim(r), Nat.add(2n+n, Gc.Regs.hp(r))), {==})

# FACT: what an offer of a call of n words comes to with fu steps
def any(+y0: Rt.Layout, +fine: Gc.Layout.fine(Sl.Layout.role(y0)), +after: Gc.Le(40n, Rt.Layout.start(Sl.Layout.role(y0))), +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cl.Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +front: Ks.Front(Sl.Layout.role(y0), Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count())), +pays: Py.Pays, +pf: Oo.Fine(pays), +ns: Nm.Names, +us: List<&2, B.Func>, +asks: Ch.Asks(y0, pays, b, gs),
  +y2: S.Bytes(), +i2: S.Bytes(), +us2: List<&2, S.Bytes()>, +pt: Nat, +pm: Nat, +pk: Maybe<&2, Fl.Val>, +pj: S.Bytes(), +pu: List<&2, S.Bytes()>, +pa: List<&2, S.Bytes()>,
  +e: Ss.Call, +fk: Nt.Fn, +vs: Fl.Val, +name: U32, +mask: U32, +g: Nt.Fn, +path: Pa.Path, +kr: Nat, +real: Pa.Offer, +held: Sa.Held.fine(cs, Ro.Run{q, y2, i2, us2}, Fl.Frame{fk, vs}, Sa.Held{g, path, kr, real, Th.Mine{Nx.Offer(fk, vs, mask), Th.Now.open{}}}), +ends: Ss.T(Sa.Call.ends_with_frames(e)), +rs: List<&2, Sa.Row>,
  +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Ro.Table(Pa.Offer), +rest: List<&2, S.Bytes()>, +asked: List<&2, S.Bytes()>, +n: Nat, +few: Gc.Le(1n+n, Ma.Args.most()),
  +bs0: Nat, +nf: Ns.Names.fine(ns), +ens: Sb.Has.ensure(Sl.Layout.role(y0), gs), +fd: Fo.Found(b, bs0, Sl.Layout.role(y0), pays, Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count()), Bl.Block.funs(Ma.Code.block(b), ns, Bl.No()), gs), +c129: Gc.Le(129n, U32.to_nat(Sl.Slots.count())), +ef: {B.Names.fn(Ns.Names.of(ns, us), name) == Some{fk} : Maybe<&2, Nt.Fn>}, +fv: Gc.Le(Fl.Val.length(vs), 31n), isr: Ro.Offer.is_real(Ro.Run{q, y2, i2, us2}, Nx.Offer(fk, vs, mask)), right: Th.Mines.right(Ro.Run{q, y2, i2, us2}, Sa.Rows.mines(rs)), +ws: T.Mem(), +ew: {Nv.Wds.length(ws) == n : Nat}, +m: T.Mem(), +r: Gc.Regs, +ge: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), +runs: Sa.Main.runs(Sa.Role{Ss.Fix{Sl.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count())}, cs, q}, Ro.Run{q, y2, i2, us2}, Sa.Place{pt, pm, pk, pj, pu, pa}, Sa.Now.call{e}, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Ss.Go.jump{Ss.Call.fn(e)}, ws, Ss.Here{m, r, ge, new, old}), +fu: Nat) -> St.Main.next(Ns.Names.of(ns, us), Sa.Role{Ss.Fix{Sl.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count())}, cs, q}, Ro.Run{q, y2, i2, us2}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, St.Offers.far(Sa.Place{pt, pm, pk, pj, pu, pa}), Offer.steps(max, U32.to_nat(Sl.Slots.count()), ns), fu, Gc.Fn.run(fu, Nt.Fn.rt{Ma.Code.offer(b, n, bs0)}, List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), R.St(m, r, ge), gs)):
  any.live(y0, fine, after, max, st, ps, gs, b, cs, q, front, pays, pf, ns, us, asks, y2, i2, us2, pt, pm, pk, pj, pu, pa, e, fk, vs, name, mask, g, path, kr, real, held, ends, rs, got, sent, lent, wait, open, work, rest, asked, n, few, bs0, nf, ens, fd, c129, ef, fv, isr, right, ws, ew, m, r, ge, new, old, runs, fu, runs)
