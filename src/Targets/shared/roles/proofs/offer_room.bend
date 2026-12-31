# roles: an offer of a main, with any number of steps
# ===================================================
#
# Offer.law of steps.bend, for a call that has room for its cell. offer_whole.bend has the run with enough steps. With fewer, the run gives the same, or it
# has too few (tail_run.bend).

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


# Small facts
# -----------

def has.word(t: Ro.Talk, +ms: List<&2, Th.Mine>, +ss: Th.Seens(), +m: T.Mem(), h: Th.Main.has(t, ms, ss, m)) -> {Nt.Mem.get(m, 26n) == Nt.Wd.num{1n+List.length(&2, Th.Mine, ms)} : Nt.Wd}:
  match t h:
    case Ro.Talk{_, _, _, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{e, _}}}:
      e

# Three ends
# ----------

# a run that is the return of w in the state s, or that has too few steps
def Rets(+bd: Nat, +fu: Nat, +z: Nt.Res, +w: Nt.Wd, +s: Nt.State) -> Data:
  Gc.Alt(Gc.And({z == Nt.Res.more{} : Nt.Res}, Gc.Lt(fu, bd)), {z == Nt.Res.ret{w, s} : Nt.Res})

# a run that is the goto of x with fewer steps, or that has too few
def Goes(+bd: Nat, +fu: Nat, +z: Nt.Res, +gs: Cl.Funs(), +x: Nt.Wd, +us: T.Mem(), +s: Nt.State) -> Data:
  Gc.Alt(Gc.And({z == Nt.Res.more{} : Nt.Res}, Gc.Lt(fu, bd)), Hp.Ex(Nat, f => Gc.And({z == Gc.Wd.run(f, x, us, s, gs) : Nt.Res}, St.Fuel(bd, fu, f))))

def memory.next(+bn: B.Names, +r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +a: St.Far, +bd: Nat, +fu: Nat, +z: Nt.Res, +s: Nt.State, o: Rets(bd, fu, z, Nt.Status.memory(), s)) -> St.Main.next(bn, r, run, t, a, bd, fu, z):
  match o:
    case Inl{short}:
      Inl{Inl{Inr{short}}}
    case Inr{+e}:
      Inl{Inr{Inl{Inl{(s, e)}}}}

def off.next(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +after: Gc.Le(40n, Rt.Layout.start(y)), +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cl.Funs(), +b: Nat, +a: Nat, +c: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +front: Ks.Front(y, a, c), +pays: Py.Pays, +pf: Oo.Fine(pays), +ns: Nm.Names, +us: List<&2, B.Func>,
  +y2: S.Bytes(), +i2: S.Bytes(), +us2: List<&2, S.Bytes()>, +pt: Nat, +pm: Nat, +pk: Maybe<&2, Fl.Val>, +pj: S.Bytes(), +pu: List<&2, S.Bytes()>, +pa: List<&2, S.Bytes()>,
  +e: Ss.Call, +fk: Nt.Fn, +vs: Fl.Val, +name: U32, +mask: U32, +g: Nt.Fn, +path: Pa.Path, +kr: Nat, +real: Pa.Offer, +held: Sa.Held.fine(cs, Ro.Run{q, y2, i2, us2}, Fl.Frame{fk, vs}, Sa.Held{g, path, kr, real, Th.Mine{Nx.Offer(fk, vs, mask), Th.Now.open{}}}), +ends: Ss.T(Sa.Call.ends_with_frames(e)), +rs: List<&2, Sa.Row>,
  +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Ro.Table(Pa.Offer), +rest: List<&2, S.Bytes()>, +asked: List<&2, S.Bytes()>,
  +ws: T.Mem(), +n: Nat, +ew: {Nv.Wds.length(ws) == n : Nat}, +few: Gc.Le(1n+n, Ma.Args.most()), +m: T.Mem(), +r: Gc.Regs, +ge: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(),
  +runs: Sa.Main.runs(Sa.Role{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{a, c}, cs, q}, Ro.Run{q, y2, i2, us2}, Sa.Place{pt, pm, pk, pj, pu, pa}, Sa.Now.call{e}, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Ss.Go.jump{Ss.Call.fn(e)}, ws, Ss.Here{m, r, ge, new, old}), +mb: T.Mem(), +r1: Gc.Regs, +i: Hp.Eng, +new2: Lv.Spots(), +old2: Lv.Spots(), +live2: Hp.Live(y, Gc.Lim.none{}, max, r1, i, new2, old2), +spans: Sa.Spans.at(Ss.Here{mb, r1, i, new2, old2}), +same: Bs.Same.below(Rt.Layout.start(y), m, mb), +keeps: Ah.Keeps(m, new, old, mb, new2, old2), +room: Gc.Le(Gc.Regs.hp(r1), Hp.Regs.lim(r1)), +d: Nat, +dm: Gc.Le(d, Oo.Far()),
  +bd: Nat, +fu: Nat, +z: Nt.Res, right: Th.Mines.right(Ro.Run{q, y2, i2, us2}, Sa.Rows.mines(rs)), o: Goes(bd, fu, z, gs, Nt.Wd.hdr{2n+n, Ss.Call.fn(e)}, ws, R.St(Oo.Mem(pays, mb, r1, d), Oo.Regs(pays, r1, d), i))) -> St.Main.next(Ns.Names.of(ns, us), Sa.Role{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{a, c}, cs, q}, Ro.Run{q, y2, i2, us2}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, St.Offers.far(Sa.Place{pt, pm, pk, pj, pu, pa}), bd, fu, z):
  match o:
    case Inl{short}:
      Inl{Inl{Inr{short}}}
    case Inr{Tuple{+f, Tuple{+ez, +fuel}}}:
      Inr{Inl{Nx.goes.next(y, fine, after, max, st, ps, gs, b, a, c, cs, q, front, pays, pf, ns, us, y2, i2, us2, pt, pm, pk, pj, pu, pa, e, fk, vs, name, mask, g, path, kr, real, held, ends, rs, got, sent, lent, wait, open, work, rest, asked, ws, n, ew, few, m, r, ge, new, old, runs, mb, r1, i, new2, old2, live2, spans, same, keeps, room, d, dm, bd, fu, z, f, ez, fuel, right)}}

def said.next(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +after: Gc.Le(40n, Rt.Layout.start(y)), +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cl.Funs(), +b: Nat, +a: Nat, +c: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +front: Ks.Front(y, a, c), +pays: Py.Pays, +pf: Oo.Fine(pays), +ns: Nm.Names, +us: List<&2, B.Func>,
  +y2: S.Bytes(), +i2: S.Bytes(), +us2: List<&2, S.Bytes()>, +pt: Nat, +pm: Nat, +pk: Maybe<&2, Fl.Val>, +pj: S.Bytes(), +pu: List<&2, S.Bytes()>, +pa: List<&2, S.Bytes()>,
  +e: Ss.Call, +fk: Nt.Fn, +vs: Fl.Val, +name: U32, +mask: U32, +g: Nt.Fn, +path: Pa.Path, +kr: Nat, +real: Pa.Offer, +held: Sa.Held.fine(cs, Ro.Run{q, y2, i2, us2}, Fl.Frame{fk, vs}, Sa.Held{g, path, kr, real, Th.Mine{Nx.Offer(fk, vs, mask), Th.Now.open{}}}), +ends: Ss.T(Sa.Call.ends_with_frames(e)), +rs: List<&2, Sa.Row>,
  +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Ro.Table(Pa.Offer), +rest: List<&2, S.Bytes()>, +asked: List<&2, S.Bytes()>,
  +ws: T.Mem(), +n: Nat, +ew: {Nv.Wds.length(ws) == n : Nat}, +few: Gc.Le(1n+n, Ma.Args.most()), +m: T.Mem(), +r: Gc.Regs, +ge: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(),
  +ss: Th.Seens(), +xs: T.Slots(), +tab: Th.Table(ss, xs, m, new, old, a, c), +has: Th.Main.has(Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Sa.Rows.mines(rs), ss, m), +bot: Ah.Holds(Re.Frames.tree(Nil{}), m, new, old, Ts.Turn.frame()), +freeAt: Sa.Free.at(Ss.Here{m, r, ge, new, old}), +flats: Ah.Flats(m, max), +rf: Sa.Rows.fine(cs, Ro.Run{q, y2, i2, us2}, rs), +ra: Sa.Run.at(Ro.Run{q, y2, i2, us2}, Sa.Place{pt, pm, pk, pj, pu, pa}, Ss.Call.step(Fs.Prog.blocks(q), Sa.Call.on(e, Con{Fl.Frame{fk, vs}, Sa.Rows.real(rs)}))), +good: Ss.T(Ss.Call.is_good(Sa.Call.on(e, Con{Fl.Frame{fk, vs}, Sa.Rows.role(b, rs)}))), +all: Ah.Holds.all(Ss.Call.trees(Sa.Call.on(e, Con{Fl.Frame{fk, vs}, Sa.Rows.role(b, rs)})), m, new, old, ws), +talks: Sa.Main.talks(Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Sa.Place{pt, pm, pk, pj, pu, pa}), +mb: T.Mem(), +r1: Gc.Regs, +i: Hp.Eng, +new2: Lv.Spots(), +old2: Lv.Spots(), +live2: Hp.Live(y, Gc.Lim.none{}, max, r1, i, new2, old2), +spans: Sa.Spans.at(Ss.Here{mb, r1, i, new2, old2}), +same: Bs.Same.below(Rt.Layout.start(y), m, mb), +keeps: Ah.Keeps(m, new, old, mb, new2, old2), +w: Nt.Wd, +cell: Ah.Holds(Gc.Tree.cell{Nt.Cell.frame{}, False{}, Ot.Cell.tree(n, e, g, Con{Fl.Frame{fk, vs}, Sa.Rows.role(b, rs)})}, mb, new2, old2, w), +p: Nat, +free: Gc.Le(Hp.Regs.free(y, r1), p), +ps2: Gc.Le(Rt.Layout.start(y), p),
  +bs: S.Bytes(), +kw: Nat, +j: Nat, +ft: Gc.Le(Ot.Ticket(rs), Ma.Open.most()), +hi: Gc.Le(1n+Nat.mul(2n, Ot.Ticket(rs)), c), +far: R.Far(j, T.Len(xs), Nat.mul(2n, Ot.Ticket(rs))),
  +bd: Nat, +fu: Nat, +z: Nt.Res, +says: Sb.Says(Os.Tell(Ot.Ticket(rs), p, By.len(bs)), Ss.Here.state(Ss.Here{Ot.Final(mb, p, S.Plus(bs, Ro.Tell.bytes(Os.Tell(Ot.Ticket(rs), p, By.len(bs)))), j, a, c, xs, Ot.Ticket(rs), Nt.Wd.slot{Nat.add(kw, p), By.len(Ro.Tell.bytes(Os.Tell(Ot.Ticket(rs), p, By.len(bs))))}), Hp.Regs.keep(r1, w), i, new2, old2})), +bw: By.words(bs, Ot.Final(mb, p, S.Plus(bs, Ro.Tell.bytes(Os.Tell(Ot.Ticket(rs), p, By.len(bs)))), j, a, c, xs, Ot.Ticket(rs), Nt.Wd.slot{Nat.add(kw, p), By.len(Ro.Tell.bytes(Os.Tell(Ot.Ticket(rs), p, By.len(bs))))}), p), +bi: Sk.In(p, By.len(bs), Nat.mul(Hp.Eng.pages(i), Nt.Page.words())),
  +item: {B.Body.is(Ns.Names.of(ns, us), Nil{}, bs) == Some{B.Item.call{Nx.Offer(fk, vs, mask)}} : Maybe<&2, B.Item>}, isr: Ro.Offer.is_real(Ro.Run{q, y2, i2, us2}, Nx.Offer(fk, vs, mask)), right: Th.Mines.right(Ro.Run{q, y2, i2, us2}, Sa.Rows.mines(rs)), o: Rets(bd, fu, z, Nt.Status.more(), Ss.Here.state(Ss.Here{Ot.Final(mb, p, S.Plus(bs, Ro.Tell.bytes(Os.Tell(Ot.Ticket(rs), p, By.len(bs)))), j, a, c, xs, Ot.Ticket(rs), Nt.Wd.slot{Nat.add(kw, p), By.len(Ro.Tell.bytes(Os.Tell(Ot.Ticket(rs), p, By.len(bs))))}), Hp.Regs.keep(r1, w), i, new2, old2}))) -> St.Main.next(Ns.Names.of(ns, us), Sa.Role{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{a, c}, cs, q}, Ro.Run{q, y2, i2, us2}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, St.Offers.far(Sa.Place{pt, pm, pk, pj, pu, pa}), bd, fu, z):
  match o:
    case Inl{short}:
      Inl{Inl{Inr{short}}}
    case Inr{+ez}:
      Inl{Inr{Inr{Inr{Nx.made.next(y, fine, after, max, st, ps, gs, b, a, c, cs, q, front, pays, pf, ns, us, y2, i2, us2, pt, pm, pk, pj, pu, pa, e, fk, vs, name, mask, g, path, kr, real, held, ends, rs, got, sent, lent, wait, open, work, rest, asked, ws, n, ew, few, m, r, ge, new, old, ss, xs, tab, has, bot, freeAt, flats, rf, ra, good, all, talks, mb, r1, i, new2, old2, live2, spans, same, keeps, w, cell, p, free, ps2, bs, kw, j, ft, hi, far, z, ez, says, bw, bi, item, isr, right)}}}}

# All of them
# -----------

def free.ended(+y: Rt.Layout, r: Gc.Regs, +a: Nat) -> {Hp.Regs.free(y, Hp.Regs.ended(r, a)) == Hp.Regs.free(y, r) : Nat}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

def ended.room(r: Gc.Regs, +x: Nat, +end: Nat, h: Gc.Le(x, Hp.Regs.lim(r))) -> Gc.Le(Gc.Regs.hp(Hp.Regs.ended(Hp.Regs.at(r, x), end)), Hp.Regs.lim(Hp.Regs.ended(Hp.Regs.at(r, x), end))):
  match r h:
    case Gc.Regs{_, _, _, _, _, _, _, _} h:
      h

# LEMMA: what the runs of Fun.offer come to, z with fu steps and run with more
def fork.next(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +after: Gc.Le(40n, Rt.Layout.start(y)), +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cl.Funs(), +b: Nat, +a: Nat, +c: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +front: Ks.Front(y, a, c), +pays: Py.Pays, +pf: Oo.Fine(pays), +ns: Nm.Names, +us: List<&2, B.Func>,
  +y2: S.Bytes(), +i2: S.Bytes(), +us2: List<&2, S.Bytes()>, +pt: Nat, +pm: Nat, +pk: Maybe<&2, Fl.Val>, +pj: S.Bytes(), +pu: List<&2, S.Bytes()>, +pa: List<&2, S.Bytes()>,
  +e: Ss.Call, +fk: Nt.Fn, +vs: Fl.Val, +name: U32, +mask: U32, +g: Nt.Fn, +path: Pa.Path, +kr: Nat, +real: Pa.Offer, +held: Sa.Held.fine(cs, Ro.Run{q, y2, i2, us2}, Fl.Frame{fk, vs}, Sa.Held{g, path, kr, real, Th.Mine{Nx.Offer(fk, vs, mask), Th.Now.open{}}}), +ends: Ss.T(Sa.Call.ends_with_frames(e)), +rs: List<&2, Sa.Row>,
  +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Ro.Table(Pa.Offer), +rest: List<&2, S.Bytes()>, +asked: List<&2, S.Bytes()>,
  +ws: T.Mem(), +n: Nat, +ew: {Nv.Wds.length(ws) == n : Nat}, +few: Gc.Le(1n+n, Ma.Args.most()), +m: T.Mem(), +r: Gc.Regs, +ge: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(),
  +ss: Th.Seens(), +xs: T.Slots(), +tab: Th.Table(ss, xs, m, new, old, a, c), +has: Th.Main.has(Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Sa.Rows.mines(rs), ss, m), +bot: Ah.Holds(Re.Frames.tree(Nil{}), m, new, old, Ts.Turn.frame()), +freeAt: Sa.Free.at(Ss.Here{m, r, ge, new, old}), +flats: Ah.Flats(m, max), +rf: Sa.Rows.fine(cs, Ro.Run{q, y2, i2, us2}, rs), +ra: Sa.Run.at(Ro.Run{q, y2, i2, us2}, Sa.Place{pt, pm, pk, pj, pu, pa}, Ss.Call.step(Fs.Prog.blocks(q), Sa.Call.on(e, Con{Fl.Frame{fk, vs}, Sa.Rows.real(rs)}))), +good: Ss.T(Ss.Call.is_good(Sa.Call.on(e, Con{Fl.Frame{fk, vs}, Sa.Rows.role(b, rs)}))), +all: Ah.Holds.all(Ss.Call.trees(Sa.Call.on(e, Con{Fl.Frame{fk, vs}, Sa.Rows.role(b, rs)})), m, new, old, ws), +talks: Sa.Main.talks(Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Sa.Place{pt, pm, pk, pj, pu, pa}), +runs: Sa.Main.runs(Sa.Role{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{a, c}, cs, q}, Ro.Run{q, y2, i2, us2}, Sa.Place{pt, pm, pk, pj, pu, pa}, Sa.Now.call{e}, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Ss.Go.jump{Ss.Call.fn(e)}, ws, Ss.Here{m, r, ge, new, old}), +spans0: Sa.Spans.at(Ss.Here{m, r, ge, new, old}), +k1: Ah.Keeps(m, new, old, Op.Mem(n, Ss.Call.fn(e), g, ws, m, r), W.New(y, n, r, new), W.Old(y, n, r, old)), +c1: Ah.Holds(Gc.Tree.cell{Nt.Cell.frame{}, False{}, Ot.Cell.tree(n, e, g, Con{Fl.Frame{fk, vs}, Sa.Rows.role(b, rs)})}, Op.Mem(n, Ss.Call.fn(e), g, ws, m, r), W.New(y, n, r, new), W.Old(y, n, r, old), Op.Ptr(Gc.Regs.hp(r))), +room: Gc.Le(Nat.add(2n+n, Gc.Regs.hp(r)), Hp.Regs.lim(r)), +hs: Gc.Le(Rt.Layout.start(y), Gc.Regs.hp(r)), +ps3: Gc.Le(Rt.Layout.start(y), Hp.Regs.free(y, Op.Regs(n, r))), +d: Nat, +dm: Gc.Le(d, Oo.Far()),
  +j: Nat, +ft: Gc.Le(Ot.Ticket(rs), Ma.Open.most()), +hi: Gc.Le(1n+Nat.mul(2n, Ot.Ticket(rs)), c), +far: R.Far(j, T.Len(xs), Nat.mul(2n, Ot.Ticket(rs))), +bd: Nat, +fu: Nat, +z: Nt.Res, +run: Nt.Res, +qq: Nat, -Lo: Nt.Wd -> T.Mem() -> Nt.State -> Data,
  conv: @+x: Nt.Wd -> @+us: T.Mem() -> @+s: Nt.State -> {run == Gc.Wd.run(qq, x, us, s, gs) : Nt.Res} -> Lo(x)(us)(s) -> Goes(bd, fu, z, gs, x, us, s), retc: @+w: Nt.Wd -> @+s: Nt.State -> {run == Nt.Res.ret{w, s} : Nt.Res} -> Rets(bd, fu, z, w, s),
  isr: Ro.Offer.is_real(Ro.Run{q, y2, i2, us2}, Nx.Offer(fk, vs, mask)), right: Th.Mines.right(Ro.Run{q, y2, i2, us2}, Sa.Rows.mines(rs)), h: Or.Offers(y, Gc.Lim.none{}, max, pays, d, n, ws, Ss.Call.fn(e), Ns.Names.of(ns, us), Some{Oi.Call(fk, vs, mask)}, Op.Mem(n, Ss.Call.fn(e), g, ws, m, r), Hp.Regs.free(y, Op.Regs(n, r)), Ot.Ticket(rs), Op.Ptr(Gc.Regs.hp(r)), Op.Regs(n, r), W.New(y, n, r, new), W.Old(y, n, r, old), j, a, c, xs, qq, gs, run, Lo)) -> St.Main.next(Ns.Names.of(ns, us), Sa.Role{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{a, c}, cs, q}, Ro.Run{q, y2, i2, us2}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, St.Offers.far(Sa.Place{pt, pm, pk, pj, pu, pa}), bd, fu, z):
  match h:
    case Inl{Tuple{_, Tuple{+s, +er}}}:
      memory.next(Ns.Names.of(ns, us), Sa.Role{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{a, c}, cs, q}, Ro.Run{q, y2, i2, us2}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, St.Offers.far(Sa.Place{pt, pm, pk, pj, pu, pa}), bd, fu, z, s, retc(Nt.Status.memory(), s, er))
    case Inr{Tuple{+i, Tuple{+end, Tuple{+mb, Tuple{Tuple{+live2, +up}, Tuple{Tuple{+sb, +kb}, Inl{Tuple{+er, lo}}}}}}}}:
      +x = Nat.add(2n+n, Gc.Regs.hp(r))
      +start = Rt.Layout.start(y)
      +p = Hp.Regs.free(y, Op.Regs(n, r))
      +m1 = Op.Mem(n, Ss.Call.fn(e), g, ws, m, r)
      +r2 = Hp.Regs.ended(Op.Regs(n, r), end)
      +new2 = W.New(y, n, r, new)
      +old2 = W.Old(y, n, r, old)
      off.next(y, fine, after, max, st, ps, gs, b, a, c, cs, q, front, pays, pf, ns, us, y2, i2, us2, pt, pm, pk, pj, pu, pa, e, fk, vs, name, mask, g, path, kr, real, held, ends, rs, got, sent, lent, wait, open, work, rest, asked, ws, n, ew, few, m, r, ge, new, old, runs, mb, r2, i, new2, old2, live2, Ks.spans.grow(m, mb, r, x, end, ge, i, new, old, new2, old2, up, spans0),
        Om.below.trans(start, m, m1, mb, W.Same.cell(Op.Cell(n, Ss.Call.fn(e), g, ws), m, Gc.Regs.hp(r), start, hs), Om.below.less(start, p, m1, mb, ps3, sb)), Ah.keeps.trans(m, new, old, m1, new2, old2, mb, new2, old2, k1, kb), ended.room(r, x, end, room), d, dm, bd, fu, z, right,
        conv(Nt.Wd.hdr{2n+n, Ss.Call.fn(e)}, ws, R.St(Oo.Mem(pays, mb, r2, d), Oo.Regs(pays, r2, d), i), er, lo))
    case Inr{Tuple{+i, Tuple{+end, Tuple{+mb, Tuple{Tuple{+live2, +up}, Tuple{Tuple{+sb, +kb}, Inr{Tuple{+bs, Tuple{+kw, Tuple{+er, Tuple{Tuple{+says, Tuple{+bw, +bi}}, Tuple{_, +item}}}}}}}}}}}}:
      +x = Nat.add(2n+n, Gc.Regs.hp(r))
      +start = Rt.Layout.start(y)
      +p = Hp.Regs.free(y, Op.Regs(n, r))
      +m1 = Op.Mem(n, Ss.Call.fn(e), g, ws, m, r)
      +r1 = Hp.Regs.ended(Op.Regs(n, r), end)
      +new2 = W.New(y, n, r, new)
      +old2 = W.Old(y, n, r, old)
      +w = Op.Ptr(Gc.Regs.hp(r))
      said.next(y, fine, after, max, st, ps, gs, b, a, c, cs, q, front, pays, pf, ns, us, y2, i2, us2, pt, pm, pk, pj, pu, pa, e, fk, vs, name, mask, g, path, kr, real, held, ends, rs, got, sent, lent, wait, open, work, rest, asked, ws, n, ew, few, m, r, ge, new, old, ss, xs, tab, has, bot, freeAt, flats, rf, ra, good, all, talks, mb, r1, i, new2, old2, live2, Ks.spans.grow(m, mb, r, x, end, ge, i, new, old, new2, old2, up, spans0),
        Om.below.trans(start, m, m1, mb, W.Same.cell(Op.Cell(n, Ss.Call.fn(e), g, ws), m, Gc.Regs.hp(r), start, hs), Om.below.less(start, p, m1, mb, ps3, sb)), Ah.keeps.trans(m, new, old, m1, new2, old2, mb, new2, old2, k1, kb), w,
        Ah.keep(Gc.Tree.cell{Nt.Cell.frame{}, False{}, Ot.Cell.tree(n, e, g, Con{Fl.Frame{fk, vs}, Sa.Rows.role(b, rs)})}, m1, new2, old2, mb, new2, old2, kb, w, c1), p, (%Equal.sym(Nat, Hp.Regs.free(y, r1), p, free.ended(y, Op.Regs(n, r), end)) : Gc.Le(_, p); K.le.refl(p)), ps3,
        bs, kw, j, ft, hi, far, bd, fu, z, says, bw, bi, item, isr, right,
        retc(Nt.Status.more(), Ss.Here.state(Ss.Here{Ot.Final(mb, p, S.Plus(bs, Ro.Tell.bytes(Os.Tell(Ot.Ticket(rs), p, By.len(bs)))), j, a, c, xs, Ot.Ticket(rs), Nt.Wd.slot{Nat.add(kw, p), By.len(Ro.Tell.bytes(Os.Tell(Ot.Ticket(rs), p, By.len(bs))))}), Hp.Regs.keep(r1, w), i, new2, old2}), er))

# With enough steps
# -----------------

# the longest loop of an offer goes over the words of its block, the labels of the program, the pages or the slots
def Need(+max: Nat, +c: Nat, +ns: Nm.Names) -> Nat:
  Nat.add(Bs.Steps(1056n, ns), Nat.add(2n+max, 2n+c))

def steps.sum(+v: Nat, +most: Nat, +hv: Gc.Le(v, 31n), +hm: Gc.Le(most, 1024n)) -> Gc.Le(Nat.add(1n+v, most), 1056n):
  L.lin([v, most], L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.C{1056n}, [L.F{L.V{0n}, L.C{31n}}, L.F{L.V{1n}, L.C{1024n}}], (hv, (hm, Unit{})), {==})

def holds.leaf(+w: Nt.Wd, +m: T.Mem(), +new: Lv.Spots(), +old: Lv.Spots(), h: Gc.Holds(Gc.Tree.leaf{w}, m, new, old, w)) -> Ah.Holds(Gc.Tree.leaf{w}, m, new, old, w):
  Inl{h}

# LEMMA: offer_whole.bend for this main
def forked(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +after: Gc.Le(40n, Rt.Layout.start(y)), +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cl.Funs(), +b: Nat, +a: Nat, +c: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +front: Ks.Front(y, a, c), +pays: Py.Pays, +pf: Oo.Fine(pays), +ns: Nm.Names, +us: List<&2, B.Func>,
  +y2: S.Bytes(), +i2: S.Bytes(), +us2: List<&2, S.Bytes()>, +pt: Nat, +pm: Nat, +pk: Maybe<&2, Fl.Val>, +pj: S.Bytes(), +pu: List<&2, S.Bytes()>, +pa: List<&2, S.Bytes()>,
  +e: Ss.Call, +fk: Nt.Fn, +vs: Fl.Val, +name: U32, +mask: U32, +g: Nt.Fn, +path: Pa.Path, +kr: Nat, +real: Pa.Offer, +held: Sa.Held.fine(cs, Ro.Run{q, y2, i2, us2}, Fl.Frame{fk, vs}, Sa.Held{g, path, kr, real, Th.Mine{Nx.Offer(fk, vs, mask), Th.Now.open{}}}), +ends: Ss.T(Sa.Call.ends_with_frames(e)), +rs: List<&2, Sa.Row>,
  +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Ro.Table(Pa.Offer), +rest: List<&2, S.Bytes()>, +asked: List<&2, S.Bytes()>,
  +ws: T.Mem(), +n: Nat, +ew: {Nv.Wds.length(ws) == n : Nat}, +few: Gc.Le(1n+n, Ma.Args.most()), +m: T.Mem(), +r: Gc.Regs, +ge: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(),
  +ss: Th.Seens(), +xs: T.Slots(), +tab: Th.Table(ss, xs, m, new, old, a, c), +has: Th.Main.has(Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Sa.Rows.mines(rs), ss, m), +bot: Ah.Holds(Re.Frames.tree(Nil{}), m, new, old, Ts.Turn.frame()), +freeAt: Sa.Free.at(Ss.Here{m, r, ge, new, old}), +flats: Ah.Flats(m, max), +rf: Sa.Rows.fine(cs, Ro.Run{q, y2, i2, us2}, rs), +ra: Sa.Run.at(Ro.Run{q, y2, i2, us2}, Sa.Place{pt, pm, pk, pj, pu, pa}, Ss.Call.step(Fs.Prog.blocks(q), Sa.Call.on(e, Con{Fl.Frame{fk, vs}, Sa.Rows.real(rs)}))), +good: Ss.T(Ss.Call.is_good(Sa.Call.on(e, Con{Fl.Frame{fk, vs}, Sa.Rows.role(b, rs)}))), +all: Ah.Holds.all(Ss.Call.trees(Sa.Call.on(e, Con{Fl.Frame{fk, vs}, Sa.Rows.role(b, rs)})), m, new, old, ws), +talks: Sa.Main.talks(Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Sa.Place{pt, pm, pk, pj, pu, pa}), +runs: Sa.Main.runs(Sa.Role{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{a, c}, cs, q}, Ro.Run{q, y2, i2, us2}, Sa.Place{pt, pm, pk, pj, pu, pa}, Sa.Now.call{e}, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Ss.Go.jump{Ss.Call.fn(e)}, ws, Ss.Here{m, r, ge, new, old}), +spans0: Sa.Spans.at(Ss.Here{m, r, ge, new, old}), +k1: Ah.Keeps(m, new, old, Op.Mem(n, Ss.Call.fn(e), g, ws, m, r), W.New(y, n, r, new), W.Old(y, n, r, old)), +c1: Ah.Holds(Gc.Tree.cell{Nt.Cell.frame{}, False{}, Ot.Cell.tree(n, e, g, Con{Fl.Frame{fk, vs}, Sa.Rows.role(b, rs)})}, Op.Mem(n, Ss.Call.fn(e), g, ws, m, r), W.New(y, n, r, new), W.Old(y, n, r, old), Op.Ptr(Gc.Regs.hp(r))), +room: Gc.Le(Nat.add(2n+n, Gc.Regs.hp(r)), Hp.Regs.lim(r)), +hs: Gc.Le(Rt.Layout.start(y), Gc.Regs.hp(r)), +ps3: Gc.Le(Rt.Layout.start(y), Hp.Regs.free(y, Op.Regs(n, r))), +d: Nat, +dm: Gc.Le(d, Oo.Far()), +j: Nat, +ft: Gc.Le(Ot.Ticket(rs), Ma.Open.most()), +hi: Gc.Le(1n+Nat.mul(2n, Ot.Ticket(rs)), c), +far: R.Far(j, T.Len(xs), Nat.mul(2n, Ot.Ticket(rs))),
  +bs0: Nat, +nf: Ns.Names.fine(ns), +ens: Sb.Has.ensure(y, gs), +fd: Fo.Found(b, bs0, y, pays, a, c, Bl.Block.funs(Ma.Code.block(b), ns, Bl.No()), gs), +c129: Gc.Le(129n, c), +ef: {B.Names.fn(Ns.Names.of(ns, us), name) == Some{fk} : Maybe<&2, Nt.Fn>}, +fv: Gc.Le(Fl.Val.length(vs), 31n), +k: Nt.Wd, +ik: Of.Is(ws, Nat.sub(Nv.Wds.length(ws), 1n), k), +hold: Ah.Holds(Re.Frames.tree(Con{Fl.Frame{fk, vs}, Sa.Rows.role(b, rs)}), m, new, old, k), +live0: Hp.Live(y, Gc.Lim.none{}, max, r, ge, new, old), +hd: {Nt.Mem.get(m, 25n) == Nt.Wd.num{d} : Nt.Wd}, +most: Nat, +hm: {Nt.Mem.get(m, 38n) == Nt.Wd.num{most} : Nt.Wd}, +mm: Gc.Le(most, Ma.Offer.words()), +jc: Gc.Le(j, c), +qn: Nat, +qs: Gc.Le(Need(max, c, ns), qn), -Lo: Nt.Wd -> T.Mem() -> Nt.State -> Data, goto: @+z1: Nt.Res -> @+d9: Do.Does(Do.Fun.body(Ma.Fun.offer(b, bs0, y, pays, n)), qn, List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), R.St(m, r, ge), gs, z1) -> @+x9: Nt.Wd -> @+us9: T.Mem() -> @+t9: Nt.State -> Tr.Ends(Do.Fun.body(Ma.Fun.offer(b, bs0, y, pays, n)), qn, List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), R.St(m, r, ge), gs, z1, d9, x9, us9, t9) -> Lo(x9)(us9)(t9)) ->
  Or.Offers(y, Gc.Lim.none{}, max, pays, d, n, ws, Ss.Call.fn(e), Ns.Names.of(ns, us), Some{Oi.Call(fk, vs, mask)}, Op.Mem(n, Ss.Call.fn(e), g, ws, m, r), Hp.Regs.free(y, Op.Regs(n, r)), Ot.Ticket(rs), Op.Ptr(Gc.Regs.hp(r)), Op.Regs(n, r), W.New(y, n, r, new), W.Old(y, n, r, old), j, a, c, xs, qn, gs, Gc.Fn.run(1n+qn, Nt.Fn.rt{Ma.Code.offer(b, n, bs0)}, List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), R.St(m, r, ge), gs), Lo):
  +st1 = Bs.Steps(1056n, ns)
  +start = Rt.Layout.start(y)
  +la = {L.fst(Gc.Le(39n, a), Gc.And(Gc.Le(Nat.add(c, Nat.add(a, c)), start), Gc.Le(start, Rt.Layout.old(y))), front) : Gc.Le(39n, a)}
  +past = {L.fst(Gc.Le(Nat.add(c, Nat.add(a, c)), start), Gc.Le(start, Rt.Layout.old(y)), L.snd(Gc.Le(39n, a), Gc.And(Gc.Le(Nat.add(c, Nat.add(a, c)), start), Gc.Le(start, Rt.Layout.old(y))), front)) : Gc.Le(Nat.add(c, Nat.add(a, c)), start)}
  +tb = {L.fst(T.Table(xs, m, a, c), Gc.And(Th.Gaps(xs, m, Nat.add(a, c)), Th.Seens.held(ss, xs, m, new, old)), tab) : T.Table(xs, m, a, c)}
  +q2 = {K.le.trans(2n+max, Need(max, c, ns), qn, K.le.trans(2n+max, Nat.add(2n+max, 2n+c), Need(max, c, ns), K.le.add(2n+max, 2n+c), L.le.up(st1, Nat.add(2n+max, 2n+c))), qs) : Gc.Le(2n+max, qn)}
  +q3 = {K.le.trans(2n+c, Need(max, c, ns), qn, K.le.trans(2n+c, Nat.add(2n+max, 2n+c), Need(max, c, ns), L.le.up(2n+max, 2n+c), L.le.up(st1, Nat.add(2n+max, 2n+c))), qs) : Gc.Le(2n+c, qn)}
  +q1 = {K.le.trans(st1, Need(max, c, ns), qn, K.le.add(st1, Nat.add(2n+max, 2n+c)), qs) : Gc.Le(st1, qn)}
  +fs1 = {Con{Fl.Frame{fk, vs}, Sa.Rows.role(b, rs)} : List<&2, Fl.Frame>}
  W.offer.fork(y, fine, after, Gc.Lim.none{}, max, b, bs0, gs, ns, Bl.No(), Fo.found.blocks(b, bs0, y, pays, a, c, Bl.Block.funs(Ma.Code.block(b), ns, Bl.No()), gs, fd), nf, us, pays, d, n, ws, k, Ss.Call.fn(e), name, mask, g, vs, fk, Sa.Rows.role(b, rs), ef, fv,
    K.and.l(Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(Sa.Rows.role(b, rs)), Cf.on.frames(e, fs1, ends, good)), List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), ew, Sw.call.has(ws, n, ew, k, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g, ik), Sw.words.len(ws, n, ew, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g), K.le.trans(n, 1n+n, 24n, L.le.up(1n, n), few),
    m, r, ge, new, old, live0, Ot.Cell.tree(n, e, g, fs1), (Inl{({==}, {==})}, (Inl{({==}, {==})}, all)), hold, room, Ot.Ticket(rs), ft, qn, a, c, xs, j, tb, Fo.found.offer(b, bs0, y, pays, a, c, Bl.Block.funs(Ma.Code.block(b), ns, Bl.No()), gs, n, few, fd), ens, Fo.found.put(b, bs0, y, pays, a, c, Bl.Block.funs(Ma.Code.block(b), ns, Bl.No()), gs, fd), Fo.found.levels(b, bs0, y, pays, a, c, Bl.Block.funs(Ma.Code.block(b), ns, Bl.No()), gs, fd), Fo.found.write(b, bs0, y, pays, a, c, Bl.Block.funs(Ma.Code.block(b), ns, Bl.No()), gs, fd), K.le.trans(32n, 39n, a, {==}, la), past, hi, far,
    has.word(Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Sa.Rows.mines(rs), ss, m, has), hd, dm, pf, most, hm, mm, Inl{{==}}, K.le.trans(1n+j, 2n+c, qn, K.le.trans(1n+j, 1n+c, 2n+c, jc, L.le.up(1n, 1n+c)), q3),
    K.le.trans(Bs.Steps(Nat.add(1n+Fl.Val.length(vs), most), ns), st1, qn, Pl.steps.le(Nat.add(1n+Fl.Val.length(vs), most), 1056n, Ns.Names.count(ns), steps.sum(Fl.Val.length(vs), most, fv, mm)), q1), K.le.trans(33n, st1, qn, {==}, q1), q2, Lo, goto)

# FACT: with enough steps
def enough.next(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +after: Gc.Le(40n, Rt.Layout.start(y)), +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cl.Funs(), +b: Nat, +a: Nat, +c: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +front: Ks.Front(y, a, c), +pays: Py.Pays, +pf: Oo.Fine(pays), +ns: Nm.Names, +us: List<&2, B.Func>,
  +y2: S.Bytes(), +i2: S.Bytes(), +us2: List<&2, S.Bytes()>, +pt: Nat, +pm: Nat, +pk: Maybe<&2, Fl.Val>, +pj: S.Bytes(), +pu: List<&2, S.Bytes()>, +pa: List<&2, S.Bytes()>,
  +e: Ss.Call, +fk: Nt.Fn, +vs: Fl.Val, +name: U32, +mask: U32, +g: Nt.Fn, +path: Pa.Path, +kr: Nat, +real: Pa.Offer, +held: Sa.Held.fine(cs, Ro.Run{q, y2, i2, us2}, Fl.Frame{fk, vs}, Sa.Held{g, path, kr, real, Th.Mine{Nx.Offer(fk, vs, mask), Th.Now.open{}}}), +ends: Ss.T(Sa.Call.ends_with_frames(e)), +rs: List<&2, Sa.Row>,
  +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Ro.Table(Pa.Offer), +rest: List<&2, S.Bytes()>, +asked: List<&2, S.Bytes()>,
  +ws: T.Mem(), +n: Nat, +ew: {Nv.Wds.length(ws) == n : Nat}, +few: Gc.Le(1n+n, Ma.Args.most()), +m: T.Mem(), +r: Gc.Regs, +ge: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(),
  +ss: Th.Seens(), +xs: T.Slots(), +tab: Th.Table(ss, xs, m, new, old, a, c), +has: Th.Main.has(Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Sa.Rows.mines(rs), ss, m), +bot: Ah.Holds(Re.Frames.tree(Nil{}), m, new, old, Ts.Turn.frame()), +freeAt: Sa.Free.at(Ss.Here{m, r, ge, new, old}), +flats: Ah.Flats(m, max), +rf: Sa.Rows.fine(cs, Ro.Run{q, y2, i2, us2}, rs), +ra: Sa.Run.at(Ro.Run{q, y2, i2, us2}, Sa.Place{pt, pm, pk, pj, pu, pa}, Ss.Call.step(Fs.Prog.blocks(q), Sa.Call.on(e, Con{Fl.Frame{fk, vs}, Sa.Rows.real(rs)}))), +good: Ss.T(Ss.Call.is_good(Sa.Call.on(e, Con{Fl.Frame{fk, vs}, Sa.Rows.role(b, rs)}))), +all: Ah.Holds.all(Ss.Call.trees(Sa.Call.on(e, Con{Fl.Frame{fk, vs}, Sa.Rows.role(b, rs)})), m, new, old, ws), +talks: Sa.Main.talks(Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Sa.Place{pt, pm, pk, pj, pu, pa}), +runs: Sa.Main.runs(Sa.Role{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{a, c}, cs, q}, Ro.Run{q, y2, i2, us2}, Sa.Place{pt, pm, pk, pj, pu, pa}, Sa.Now.call{e}, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Ss.Go.jump{Ss.Call.fn(e)}, ws, Ss.Here{m, r, ge, new, old}), +spans0: Sa.Spans.at(Ss.Here{m, r, ge, new, old}), +k1: Ah.Keeps(m, new, old, Op.Mem(n, Ss.Call.fn(e), g, ws, m, r), W.New(y, n, r, new), W.Old(y, n, r, old)), +c1: Ah.Holds(Gc.Tree.cell{Nt.Cell.frame{}, False{}, Ot.Cell.tree(n, e, g, Con{Fl.Frame{fk, vs}, Sa.Rows.role(b, rs)})}, Op.Mem(n, Ss.Call.fn(e), g, ws, m, r), W.New(y, n, r, new), W.Old(y, n, r, old), Op.Ptr(Gc.Regs.hp(r))), +room: Gc.Le(Nat.add(2n+n, Gc.Regs.hp(r)), Hp.Regs.lim(r)), +hs: Gc.Le(Rt.Layout.start(y), Gc.Regs.hp(r)), +ps3: Gc.Le(Rt.Layout.start(y), Hp.Regs.free(y, Op.Regs(n, r))), +d: Nat, +dm: Gc.Le(d, Oo.Far()), +j: Nat, +ft: Gc.Le(Ot.Ticket(rs), Ma.Open.most()), +hi: Gc.Le(1n+Nat.mul(2n, Ot.Ticket(rs)), c), +far: R.Far(j, T.Len(xs), Nat.mul(2n, Ot.Ticket(rs))),
  +bs0: Nat, +nf: Ns.Names.fine(ns), +ens: Sb.Has.ensure(y, gs), +fd: Fo.Found(b, bs0, y, pays, a, c, Bl.Block.funs(Ma.Code.block(b), ns, Bl.No()), gs), +c129: Gc.Le(129n, c), +ef: {B.Names.fn(Ns.Names.of(ns, us), name) == Some{fk} : Maybe<&2, Nt.Fn>}, +fv: Gc.Le(Fl.Val.length(vs), 31n), +k: Nt.Wd, +ik: Of.Is(ws, Nat.sub(Nv.Wds.length(ws), 1n), k), +hold: Ah.Holds(Re.Frames.tree(Con{Fl.Frame{fk, vs}, Sa.Rows.role(b, rs)}), m, new, old, k), +live0: Hp.Live(y, Gc.Lim.none{}, max, r, ge, new, old), +hd: {Nt.Mem.get(m, 25n) == Nt.Wd.num{d} : Nt.Wd}, +most: Nat, +hm: {Nt.Mem.get(m, 38n) == Nt.Wd.num{most} : Nt.Wd}, +mm: Gc.Le(most, Ma.Offer.words()), +jc: Gc.Le(j, c), +qn: Nat, +qs: Gc.Le(Need(max, c, ns), qn), isr: Ro.Offer.is_real(Ro.Run{q, y2, i2, us2}, Nx.Offer(fk, vs, mask)), right: Th.Mines.right(Ro.Run{q, y2, i2, us2}, Sa.Rows.mines(rs))) -> St.Main.next(Ns.Names.of(ns, us), Sa.Role{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{a, c}, cs, q}, Ro.Run{q, y2, i2, us2}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, St.Offers.far(Sa.Place{pt, pm, pk, pj, pu, pa}), 1n+Need(max, c, ns), 1n+qn, Gc.Fn.run(1n+qn, Nt.Fn.rt{Ma.Code.offer(b, n, bs0)}, List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), R.St(m, r, ge), gs)):
  fork.next(y, fine, after, max, st, ps, gs, b, a, c, cs, q, front, pays, pf, ns, us, y2, i2, us2, pt, pm, pk, pj, pu, pa, e, fk, vs, name, mask, g, path, kr, real, held, ends, rs, got, sent, lent, wait, open, work, rest, asked, ws, n, ew, few, m, r, ge, new, old, ss, xs, tab, has, bot, freeAt, flats, rf, ra, good, all, talks, runs, spans0, k1, c1, room, hs, ps3, d, dm, j, ft, hi, far, 1n+Need(max, c, ns), 1n+qn, Gc.Fn.run(1n+qn, Nt.Fn.rt{Ma.Code.offer(b, n, bs0)}, List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), R.St(m, r, ge), gs), Gc.Fn.run(1n+qn, Nt.Fn.rt{Ma.Code.offer(b, n, bs0)}, List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), R.St(m, r, ge), gs), qn, _ => _ => _ => Unit,
    +x => +us1 => +s => er => _ => Inr{(qn, (er, (K.lt.next(qn), L.le.up(Need(max, c, ns), qn))))}, +w => +s => er => Inr{er}, isr, right,
    forked(y, fine, after, max, st, ps, gs, b, a, c, cs, q, front, pays, pf, ns, us, y2, i2, us2, pt, pm, pk, pj, pu, pa, e, fk, vs, name, mask, g, path, kr, real, held, ends, rs, got, sent, lent, wait, open, work, rest, asked, ws, n, ew, few, m, r, ge, new, old, ss, xs, tab, has, bot, freeAt, flats, rf, ra, good, all, talks, runs, spans0, k1, c1, room, hs, ps3, d, dm, j, ft, hi, far, bs0, nf, ens, fd, c129, ef, fv, k, ik, hold, live0, hd, most, hm, mm, jc, qn, qs, _ => _ => _ => Unit, +z1 => +d9 => +x9 => +us9 => +t9 => h9 => Unit{}))

# With fewer
# ----------

def ret.less(+bd: Nat, +fu: Nat, +z: Nt.Res, +run: Nt.Res, +w: Nt.Wd, +s: Nt.State, +lt: Gc.Lt(fu, bd), +er: {run == Nt.Res.ret{w, s} : Nt.Res}, o: Gc.Alt({z == Nt.Res.more{} : Nt.Res}, {run == z : Nt.Res})) -> Rets(bd, fu, z, w, s):
  match o:
    case Inl{e}:
      Inl{(e, lt)}
    case Inr{+e}:
      Inr{Equal.trans(Nt.Res, z, run, Nt.Res.ret{w, s}, Equal.sym(Nt.Res, run, z, e), er)}

def goes.less(+bd: Nat, +q: Nat, +z: Nt.Res, +gs: Cl.Funs(), +x: Nt.Wd, +us: T.Mem(), +s: Nt.State, +lt: Gc.Lt(1n+q, 1n+bd), o: Tr.Tail(z, q, x, us, s, gs)) -> Goes(1n+bd, 1n+q, z, gs, x, us, s):
  match o:
    case Inl{e}:
      Inl{(e, lt)}
    case Inr{e}:
      Inr{(q, (e, (K.lt.next(q), L.le.up(bd, q))))}

# FACT: with too few steps for one of the loops, but one
def few.next(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +after: Gc.Le(40n, Rt.Layout.start(y)), +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cl.Funs(), +b: Nat, +a: Nat, +c: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +front: Ks.Front(y, a, c), +pays: Py.Pays, +pf: Oo.Fine(pays), +ns: Nm.Names, +us: List<&2, B.Func>,
  +y2: S.Bytes(), +i2: S.Bytes(), +us2: List<&2, S.Bytes()>, +pt: Nat, +pm: Nat, +pk: Maybe<&2, Fl.Val>, +pj: S.Bytes(), +pu: List<&2, S.Bytes()>, +pa: List<&2, S.Bytes()>,
  +e: Ss.Call, +fk: Nt.Fn, +vs: Fl.Val, +name: U32, +mask: U32, +g: Nt.Fn, +path: Pa.Path, +kr: Nat, +real: Pa.Offer, +held: Sa.Held.fine(cs, Ro.Run{q, y2, i2, us2}, Fl.Frame{fk, vs}, Sa.Held{g, path, kr, real, Th.Mine{Nx.Offer(fk, vs, mask), Th.Now.open{}}}), +ends: Ss.T(Sa.Call.ends_with_frames(e)), +rs: List<&2, Sa.Row>,
  +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Ro.Table(Pa.Offer), +rest: List<&2, S.Bytes()>, +asked: List<&2, S.Bytes()>,
  +ws: T.Mem(), +n: Nat, +ew: {Nv.Wds.length(ws) == n : Nat}, +few: Gc.Le(1n+n, Ma.Args.most()), +m: T.Mem(), +r: Gc.Regs, +ge: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(),
  +ss: Th.Seens(), +xs: T.Slots(), +tab: Th.Table(ss, xs, m, new, old, a, c), +has: Th.Main.has(Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Sa.Rows.mines(rs), ss, m), +bot: Ah.Holds(Re.Frames.tree(Nil{}), m, new, old, Ts.Turn.frame()), +freeAt: Sa.Free.at(Ss.Here{m, r, ge, new, old}), +flats: Ah.Flats(m, max), +rf: Sa.Rows.fine(cs, Ro.Run{q, y2, i2, us2}, rs), +ra: Sa.Run.at(Ro.Run{q, y2, i2, us2}, Sa.Place{pt, pm, pk, pj, pu, pa}, Ss.Call.step(Fs.Prog.blocks(q), Sa.Call.on(e, Con{Fl.Frame{fk, vs}, Sa.Rows.real(rs)}))), +good: Ss.T(Ss.Call.is_good(Sa.Call.on(e, Con{Fl.Frame{fk, vs}, Sa.Rows.role(b, rs)}))), +all: Ah.Holds.all(Ss.Call.trees(Sa.Call.on(e, Con{Fl.Frame{fk, vs}, Sa.Rows.role(b, rs)})), m, new, old, ws), +talks: Sa.Main.talks(Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Sa.Place{pt, pm, pk, pj, pu, pa}), +runs: Sa.Main.runs(Sa.Role{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{a, c}, cs, q}, Ro.Run{q, y2, i2, us2}, Sa.Place{pt, pm, pk, pj, pu, pa}, Sa.Now.call{e}, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Ss.Go.jump{Ss.Call.fn(e)}, ws, Ss.Here{m, r, ge, new, old}), +spans0: Sa.Spans.at(Ss.Here{m, r, ge, new, old}), +k1: Ah.Keeps(m, new, old, Op.Mem(n, Ss.Call.fn(e), g, ws, m, r), W.New(y, n, r, new), W.Old(y, n, r, old)), +c1: Ah.Holds(Gc.Tree.cell{Nt.Cell.frame{}, False{}, Ot.Cell.tree(n, e, g, Con{Fl.Frame{fk, vs}, Sa.Rows.role(b, rs)})}, Op.Mem(n, Ss.Call.fn(e), g, ws, m, r), W.New(y, n, r, new), W.Old(y, n, r, old), Op.Ptr(Gc.Regs.hp(r))), +room: Gc.Le(Nat.add(2n+n, Gc.Regs.hp(r)), Hp.Regs.lim(r)), +hs: Gc.Le(Rt.Layout.start(y), Gc.Regs.hp(r)), +ps3: Gc.Le(Rt.Layout.start(y), Hp.Regs.free(y, Op.Regs(n, r))), +d: Nat, +dm: Gc.Le(d, Oo.Far()), +j: Nat, +ft: Gc.Le(Ot.Ticket(rs), Ma.Open.most()), +hi: Gc.Le(1n+Nat.mul(2n, Ot.Ticket(rs)), c), +far: R.Far(j, T.Len(xs), Nat.mul(2n, Ot.Ticket(rs))),
  +bs0: Nat, +nf: Ns.Names.fine(ns), +ens: Sb.Has.ensure(y, gs), +fd: Fo.Found(b, bs0, y, pays, a, c, Bl.Block.funs(Ma.Code.block(b), ns, Bl.No()), gs), +c129: Gc.Le(129n, c), +ef: {B.Names.fn(Ns.Names.of(ns, us), name) == Some{fk} : Maybe<&2, Nt.Fn>}, +fv: Gc.Le(Fl.Val.length(vs), 31n), +k: Nt.Wd, +ik: Of.Is(ws, Nat.sub(Nv.Wds.length(ws), 1n), k), +hold: Ah.Holds(Re.Frames.tree(Con{Fl.Frame{fk, vs}, Sa.Rows.role(b, rs)}), m, new, old, k), +live0: Hp.Live(y, Gc.Lim.none{}, max, r, ge, new, old), +hd: {Nt.Mem.get(m, 25n) == Nt.Wd.num{d} : Nt.Wd}, +most: Nat, +hm: {Nt.Mem.get(m, 38n) == Nt.Wd.num{most} : Nt.Wd}, +mm: Gc.Le(most, Ma.Offer.words()), +jc: Gc.Le(j, c), +qn: Nat, +lt: Gc.Lt(qn, Need(max, c, ns)), isr: Ro.Offer.is_real(Ro.Run{q, y2, i2, us2}, Nx.Offer(fk, vs, mask)), right: Th.Mines.right(Ro.Run{q, y2, i2, us2}, Sa.Rows.mines(rs))) -> St.Main.next(Ns.Names.of(ns, us), Sa.Role{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{a, c}, cs, q}, Ro.Run{q, y2, i2, us2}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, St.Offers.far(Sa.Place{pt, pm, pk, pj, pu, pa}), 1n+Need(max, c, ns), 1n+qn, Gc.Fn.run(1n+qn, Nt.Fn.rt{Ma.Code.offer(b, n, bs0)}, List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), R.St(m, r, ge), gs)):
  +bd = Need(max, c, ns)
  +q9 = Nat.add(bd, qn)
  +z = Gc.Fn.run(1n+qn, Nt.Fn.rt{Ma.Code.offer(b, n, bs0)}, List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), R.St(m, r, ge), gs)
  fork.next(y, fine, after, max, st, ps, gs, b, a, c, cs, q, front, pays, pf, ns, us, y2, i2, us2, pt, pm, pk, pj, pu, pa, e, fk, vs, name, mask, g, path, kr, real, held, ends, rs, got, sent, lent, wait, open, work, rest, asked, ws, n, ew, few, m, r, ge, new, old, ss, xs, tab, has, bot, freeAt, flats, rf, ra, good, all, talks, runs, spans0, k1, c1, room, hs, ps3, d, dm, j, ft, hi, far, 1n+bd, 1n+qn, z, Gc.Fn.run(1n+q9, Nt.Fn.rt{Ma.Code.offer(b, n, bs0)}, List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), R.St(m, r, ge), gs), q9, x9 => us9 => t9 => Tr.Tail(Gc.Fn.run(1n+qn, Nt.Fn.rt{Ma.Code.offer(b, n, bs0)}, List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), R.St(m, r, ge), gs), qn, x9, us9, t9, gs),
    +x => +us1 => +s => _ => lo => goes.less(bd, qn, z, gs, x, us1, s, lt, lo), +w => +s => +er => ret.less(1n+bd, 1n+qn, z, Gc.Fn.run(1n+q9, Nt.Fn.rt{Ma.Code.offer(b, n, bs0)}, List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), R.St(m, r, ge), gs), w, s, lt, er,
      (%K.add.succ(bd, qn) : Gc.Alt({z == Nt.Res.more{} : Nt.Res}, {Gc.Fn.run(_, Nt.Fn.rt{Ma.Code.offer(b, n, bs0)}, List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), R.St(m, r, ge), gs) == z : Nt.Res}); Tr.fn.more(1n+qn, bd, Nt.Fn.rt{Ma.Code.offer(b, n, bs0)}, List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), R.St(m, r, ge), gs))), isr, right,
    forked(y, fine, after, max, st, ps, gs, b, a, c, cs, q, front, pays, pf, ns, us, y2, i2, us2, pt, pm, pk, pj, pu, pa, e, fk, vs, name, mask, g, path, kr, real, held, ends, rs, got, sent, lent, wait, open, work, rest, asked, ws, n, ew, few, m, r, ge, new, old, ss, xs, tab, has, bot, freeAt, flats, rf, ra, good, all, talks, runs, spans0, k1, c1, room, hs, ps3, d, dm, j, ft, hi, far, bs0, nf, ens, fd, c129, ef, fv, k, ik, hold, live0, hd, most, hm, mm, jc, q9, K.le.add(bd, qn), x9 => us9 => t9 => Tr.Tail(Gc.Fn.run(1n+qn, Nt.Fn.rt{Ma.Code.offer(b, n, bs0)}, List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), R.St(m, r, ge), gs), qn, x9, us9, t9, gs),
      +z1 => +d9 => +x9 => +us9 => +t9 => h9 => Tr.fun.tail(Ma.Fun.offer(b, bs0, y, pays, n), bd, qn, List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), R.St(m, r, ge), gs, z1, Fo.found.offer(b, bs0, y, pays, a, c, Bl.Block.funs(Ma.Code.block(b), ns, Bl.No()), gs, n, few, fd), (%Equal.sym(Nat, Nv.Wds.length(List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g))), 4n+n, Sw.words.len(ws, n, ew, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)) : {Nat.is_eq(4n+n, _) == True{} : Bool}; K.eq.refl(4n+n)), d9, x9, us9, t9, h9)))

# FACT: with none
def zero.next(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +after: Gc.Le(40n, Rt.Layout.start(y)), +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cl.Funs(), +b: Nat, +a: Nat, +c: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +front: Ks.Front(y, a, c), +pays: Py.Pays, +pf: Oo.Fine(pays), +ns: Nm.Names, +us: List<&2, B.Func>,
  +y2: S.Bytes(), +i2: S.Bytes(), +us2: List<&2, S.Bytes()>, +pt: Nat, +pm: Nat, +pk: Maybe<&2, Fl.Val>, +pj: S.Bytes(), +pu: List<&2, S.Bytes()>, +pa: List<&2, S.Bytes()>,
  +e: Ss.Call, +fk: Nt.Fn, +vs: Fl.Val, +name: U32, +mask: U32, +g: Nt.Fn, +path: Pa.Path, +kr: Nat, +real: Pa.Offer, +held: Sa.Held.fine(cs, Ro.Run{q, y2, i2, us2}, Fl.Frame{fk, vs}, Sa.Held{g, path, kr, real, Th.Mine{Nx.Offer(fk, vs, mask), Th.Now.open{}}}), +ends: Ss.T(Sa.Call.ends_with_frames(e)), +rs: List<&2, Sa.Row>,
  +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Ro.Table(Pa.Offer), +rest: List<&2, S.Bytes()>, +asked: List<&2, S.Bytes()>,
  +ws: T.Mem(), +n: Nat, +ew: {Nv.Wds.length(ws) == n : Nat}, +few: Gc.Le(1n+n, Ma.Args.most()), +m: T.Mem(), +r: Gc.Regs, +ge: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(),
  +ss: Th.Seens(), +xs: T.Slots(), +tab: Th.Table(ss, xs, m, new, old, a, c), +has: Th.Main.has(Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Sa.Rows.mines(rs), ss, m), +bot: Ah.Holds(Re.Frames.tree(Nil{}), m, new, old, Ts.Turn.frame()), +freeAt: Sa.Free.at(Ss.Here{m, r, ge, new, old}), +flats: Ah.Flats(m, max), +rf: Sa.Rows.fine(cs, Ro.Run{q, y2, i2, us2}, rs), +ra: Sa.Run.at(Ro.Run{q, y2, i2, us2}, Sa.Place{pt, pm, pk, pj, pu, pa}, Ss.Call.step(Fs.Prog.blocks(q), Sa.Call.on(e, Con{Fl.Frame{fk, vs}, Sa.Rows.real(rs)}))), +good: Ss.T(Ss.Call.is_good(Sa.Call.on(e, Con{Fl.Frame{fk, vs}, Sa.Rows.role(b, rs)}))), +all: Ah.Holds.all(Ss.Call.trees(Sa.Call.on(e, Con{Fl.Frame{fk, vs}, Sa.Rows.role(b, rs)})), m, new, old, ws), +talks: Sa.Main.talks(Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Sa.Place{pt, pm, pk, pj, pu, pa}), +runs: Sa.Main.runs(Sa.Role{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{a, c}, cs, q}, Ro.Run{q, y2, i2, us2}, Sa.Place{pt, pm, pk, pj, pu, pa}, Sa.Now.call{e}, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Ss.Go.jump{Ss.Call.fn(e)}, ws, Ss.Here{m, r, ge, new, old}), +spans0: Sa.Spans.at(Ss.Here{m, r, ge, new, old}), +k1: Ah.Keeps(m, new, old, Op.Mem(n, Ss.Call.fn(e), g, ws, m, r), W.New(y, n, r, new), W.Old(y, n, r, old)), +c1: Ah.Holds(Gc.Tree.cell{Nt.Cell.frame{}, False{}, Ot.Cell.tree(n, e, g, Con{Fl.Frame{fk, vs}, Sa.Rows.role(b, rs)})}, Op.Mem(n, Ss.Call.fn(e), g, ws, m, r), W.New(y, n, r, new), W.Old(y, n, r, old), Op.Ptr(Gc.Regs.hp(r))), +room: Gc.Le(Nat.add(2n+n, Gc.Regs.hp(r)), Hp.Regs.lim(r)), +hs: Gc.Le(Rt.Layout.start(y), Gc.Regs.hp(r)), +ps3: Gc.Le(Rt.Layout.start(y), Hp.Regs.free(y, Op.Regs(n, r))), +d: Nat, +dm: Gc.Le(d, Oo.Far()), +j: Nat, +ft: Gc.Le(Ot.Ticket(rs), Ma.Open.most()), +hi: Gc.Le(1n+Nat.mul(2n, Ot.Ticket(rs)), c), +far: R.Far(j, T.Len(xs), Nat.mul(2n, Ot.Ticket(rs))),
  +bs0: Nat, +nf: Ns.Names.fine(ns), +ens: Sb.Has.ensure(y, gs), +fd: Fo.Found(b, bs0, y, pays, a, c, Bl.Block.funs(Ma.Code.block(b), ns, Bl.No()), gs), +c129: Gc.Le(129n, c), +ef: {B.Names.fn(Ns.Names.of(ns, us), name) == Some{fk} : Maybe<&2, Nt.Fn>}, +fv: Gc.Le(Fl.Val.length(vs), 31n), +k: Nt.Wd, +ik: Of.Is(ws, Nat.sub(Nv.Wds.length(ws), 1n), k), +hold: Ah.Holds(Re.Frames.tree(Con{Fl.Frame{fk, vs}, Sa.Rows.role(b, rs)}), m, new, old, k), +live0: Hp.Live(y, Gc.Lim.none{}, max, r, ge, new, old), +hd: {Nt.Mem.get(m, 25n) == Nt.Wd.num{d} : Nt.Wd}, +most: Nat, +hm: {Nt.Mem.get(m, 38n) == Nt.Wd.num{most} : Nt.Wd}, +mm: Gc.Le(most, Ma.Offer.words()), +jc: Gc.Le(j, c), isr: Ro.Offer.is_real(Ro.Run{q, y2, i2, us2}, Nx.Offer(fk, vs, mask)), right: Th.Mines.right(Ro.Run{q, y2, i2, us2}, Sa.Rows.mines(rs))) -> St.Main.next(Ns.Names.of(ns, us), Sa.Role{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{a, c}, cs, q}, Ro.Run{q, y2, i2, us2}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, St.Offers.far(Sa.Place{pt, pm, pk, pj, pu, pa}), 1n+Need(max, c, ns), 0n, Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.offer(b, n, bs0)}, List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), R.St(m, r, ge), gs)):
  +bd = Need(max, c, ns)
  +z = Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.offer(b, n, bs0)}, List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), R.St(m, r, ge), gs)
  fork.next(y, fine, after, max, st, ps, gs, b, a, c, cs, q, front, pays, pf, ns, us, y2, i2, us2, pt, pm, pk, pj, pu, pa, e, fk, vs, name, mask, g, path, kr, real, held, ends, rs, got, sent, lent, wait, open, work, rest, asked, ws, n, ew, few, m, r, ge, new, old, ss, xs, tab, has, bot, freeAt, flats, rf, ra, good, all, talks, runs, spans0, k1, c1, room, hs, ps3, d, dm, j, ft, hi, far, 1n+bd, 0n, z, Gc.Fn.run(1n+bd, Nt.Fn.rt{Ma.Code.offer(b, n, bs0)}, List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), R.St(m, r, ge), gs), bd, _ => _ => _ => {Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.offer(b, n, bs0)}, List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), R.St(m, r, ge), gs) == Nt.Res.more{} : Nt.Res},
    +x => +us1 => +s => _ => lo => Inl{(lo, {==})}, +w => +s => +er => ret.less(1n+bd, 0n, z, Gc.Fn.run(1n+bd, Nt.Fn.rt{Ma.Code.offer(b, n, bs0)}, List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), R.St(m, r, ge), gs), w, s, {==}, er,
      (%K.add.zero(1n+bd) : Gc.Alt({z == Nt.Res.more{} : Nt.Res}, {Gc.Fn.run(_, Nt.Fn.rt{Ma.Code.offer(b, n, bs0)}, List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), R.St(m, r, ge), gs) == z : Nt.Res}); Tr.fn.more(0n, 1n+bd, Nt.Fn.rt{Ma.Code.offer(b, n, bs0)}, List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), R.St(m, r, ge), gs))), isr, right,
    forked(y, fine, after, max, st, ps, gs, b, a, c, cs, q, front, pays, pf, ns, us, y2, i2, us2, pt, pm, pk, pj, pu, pa, e, fk, vs, name, mask, g, path, kr, real, held, ends, rs, got, sent, lent, wait, open, work, rest, asked, ws, n, ew, few, m, r, ge, new, old, ss, xs, tab, has, bot, freeAt, flats, rf, ra, good, all, talks, runs, spans0, k1, c1, room, hs, ps3, d, dm, j, ft, hi, far, bs0, nf, ens, fd, c129, ef, fv, k, ik, hold, live0, hd, most, hm, mm, jc, bd, K.le.refl(bd), _ => _ => _ => {Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.offer(b, n, bs0)}, List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), R.St(m, r, ge), gs) == Nt.Res.more{} : Nt.Res},
      +z1 => +d9 => +x9 => +us9 => +t9 => h9 => Tr.fun.zero(Ma.Fun.offer(b, bs0, y, pays, n), bd, List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), R.St(m, r, ge), gs, z1, Fo.found.offer(b, bs0, y, pays, a, c, Bl.Block.funs(Ma.Code.block(b), ns, Bl.No()), gs, n, few, fd), (%Equal.sym(Nat, Nv.Wds.length(List.append(&2, Nt.Wd, ws, Sw.More(n, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g))), 4n+n, Sw.words.len(ws, n, ew, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)) : {Nat.is_eq(4n+n, _) == True{} : Bool}; K.eq.refl(4n+n)), d9, x9, us9, t9, h9)))
