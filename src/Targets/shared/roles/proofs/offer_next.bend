# roles: what an offer of a main comes to
# =======================================
#
# Offer.law of steps.bend, for a call that has room for its cell: main goes on with the call, or the step ends with the message of the offer. Also with
# too few steps.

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
import ./now_placed.bend as Np
import ./keep_state.bend as Ks
import ./off_state.bend as Of
import ./offer_state.bend as Ot
import ./read_cell.bend as Rc

# the offer that the block says: a list of one value is this value
def Offer(+f: Nt.Fn, +vs: Fl.Val, +mask: U32) -> Pa.Offer:
  Pa.Offer{f, Oi.Values(vs, mask, 1n, Fl.Val.nil{}), Con{0n, Oi.Holes(vs, mask, 1n, Nil{})}}

# The talk
# --------

def row.none(b: Bool, +j: U32, +x: Ro.Open, +rest: Ro.Table(Ro.Open), +k: U32, +e: {U32.is_eq(j, k) == b : Bool}, +ne: {U32.is_eq(j, k) == False{} : Bool}, h: {Ro.Table.get(~Ro.Open, rest, k) == None{} : Maybe<&2, Ro.Open>}) -> {Ro.Table.get(~Ro.Open, Con{Ro.Row{j, x}, rest}, k) == None{} : Maybe<&2, Ro.Open>}:
  %Equal.sym(Bool, U32.is_eq(j, k), False{}, ne) : {Bool.pick(Maybe<&2, Ro.Open>, _, Some{x}, Ro.Table.get(~Ro.Open, rest, k)) == None{} : Maybe<&2, Ro.Open>}
  h

# a ticket past all others has no offer
def below.none(open: Ro.Table(Ro.Open), +n: Nat, +few: Gc.Le(1n+n, 64n), h: Th.Opens.below(open, n)) -> {Ro.Table.get(~Ro.Open, open, U32.from_nat(1n+n)) == None{} : Maybe<&2, Ro.Open>}:
  match open h:
    case Nil{} _:
      {==}
    case Con{Ro.Row{+j, +x}, +rest} Tuple{Tuple{_, +le}, h}:
      +k = U32.from_nat(1n+n)
      row.none(U32.is_eq(j, k), j, x, rest, k, {==}, (%Equal.sym(Bool, U32.is_eq(j, k), Nat.is_eq(U32.to_nat(j), U32.to_nat(k)), Na.eq.to(j, k)) : {_ == False{} : Bool};
        %Equal.sym(Nat, U32.to_nat(k), 1n+n, To.ticket.back(1n+n, few)) : {Nat.is_eq(U32.to_nat(j), _) == False{} : Bool}; Me.ne.lt(U32.to_nat(j), 1n+n, le)), below.none(rest, n, few, h))

def Talk.open(t: Ro.Talk) -> Ro.Table(Ro.Open):
  match t:
    case Ro.Talk{_, _, _, _, open, _, _, _}:
      open

def ticket.none(t: Ro.Talk, +ms: List<&2, Th.Mine>, +ss: Th.Seens(), +m: T.Mem(), +few: Gc.Le(1n+List.length(&2, Th.Mine, ms), Ma.Open.most()), h: Th.Main.has(t, ms, ss, m)) -> {Ro.Table.get(~Ro.Open, Talk.open(t), U32.from_nat(1n+List.length(&2, Th.Mine, ms))) == None{} : Maybe<&2, Ro.Open>}:
  match t h:
    case Ro.Talk{_, _, _, _, +open, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, below}}}}:
      below.none(open, List.length(&2, Th.Mine, ms), few, below)

def offer.at(+sent: Ro.Blocks(), +o: Pa.Offer) -> {Ro.Item.offer(Ro.Table.get(~B.Item, Ro.Table.put(~B.Item, sent, 0, B.Item.call{o}), 0)) == Some{o} : Maybe<&2, Pa.Offer>}:
  %Equal.sym(Maybe<&2, B.Item>, Ro.Table.get(~B.Item, Ro.Table.put(~B.Item, sent, 0, B.Item.call{o}), 0), Some{B.Item.call{o}}, To.put.at(~B.Item, sent, 0, B.Item.call{o})) : {Ro.Item.offer(_) == Some{o} : Maybe<&2, Pa.Offer>}
  {==}


# The call goes on
# ----------------

# FACT: main goes on with its call, with f steps
def goes.next(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +after: Gc.Le(40n, Rt.Layout.start(y)), +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cl.Funs(), +b: Nat, +a: Nat, +c: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +front: Ks.Front(y, a, c), +pays: Py.Pays, +pf: Oo.Fine(pays), +ns: Nm.Names, +us: List<&2, B.Func>,
  +y2: S.Bytes(), +i2: S.Bytes(), +us2: List<&2, S.Bytes()>, +pt: Nat, +pm: Nat, +pk: Maybe<&2, Fl.Val>, +pj: S.Bytes(), +pu: List<&2, S.Bytes()>, +pa: List<&2, S.Bytes()>,
  +e: Ss.Call, +fk: Nt.Fn, +vs: Fl.Val, +name: U32, +mask: U32, +g: Nt.Fn, +path: Pa.Path, +kr: Nat, +real: Pa.Offer, +held: Sa.Held.fine(cs, Ro.Run{q, y2, i2, us2}, Fl.Frame{fk, vs}, Sa.Held{g, path, kr, real, Th.Mine{Offer(fk, vs, mask), Th.Now.open{}}}), +ends: Ss.T(Sa.Call.ends_with_frames(e)), +rs: List<&2, Sa.Row>,
  +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Ro.Table(Pa.Offer), +rest: List<&2, S.Bytes()>, +asked: List<&2, S.Bytes()>,
  +ws: T.Mem(), +n: Nat, +ew: {Nv.Wds.length(ws) == n : Nat}, +few: Gc.Le(1n+n, Ma.Args.most()), +m: T.Mem(), +r: Gc.Regs, +ge: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(),
  +runs: Sa.Main.runs(Sa.Role{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{a, c}, cs, q}, Ro.Run{q, y2, i2, us2}, Sa.Place{pt, pm, pk, pj, pu, pa}, Sa.Now.call{e}, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Ss.Go.jump{Ss.Call.fn(e)}, ws, Ss.Here{m, r, ge, new, old}), +mb: T.Mem(), +r1: Gc.Regs, +i: Hp.Eng, +new2: Lv.Spots(), +old2: Lv.Spots(), +live2: Hp.Live(y, Gc.Lim.none{}, max, r1, i, new2, old2), +spans: Sa.Spans.at(Ss.Here{mb, r1, i, new2, old2}), +same: Bs.Same.below(Rt.Layout.start(y), m, mb), +keeps: Ah.Keeps(m, new, old, mb, new2, old2), +room: Gc.Le(Gc.Regs.hp(r1), Hp.Regs.lim(r1)), +d: Nat, +dm: Gc.Le(d, Oo.Far()),
  +bd: Nat, +fu: Nat, +z: Nt.Res, +f: Nat, +ez: {z == Gc.Wd.run(f, Nt.Wd.hdr{2n+n, Ss.Call.fn(e)}, ws, R.St(Oo.Mem(pays, mb, r1, d), Oo.Regs(pays, r1, d), i), gs) : Nt.Res}, +fuel: St.Fuel(bd, fu, f), right: Th.Mines.right(Ro.Run{q, y2, i2, us2}, Sa.Rows.mines(rs))) -> St.Main.goes(Sa.Role{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{a, c}, cs, q}, Ro.Run{q, y2, i2, us2}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, St.Offers.far(Sa.Place{pt, pm, pk, pj, pu, pa}), bd, fu, z):
  (Sa.Place{pt, pm, pk, pj, pu, pa}, (Sa.Now.call{e}, (Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs}, (Ss.Go.goto{Nt.Wd.hdr{2n+n, Ss.Call.fn(e)}}, (ws, (Ss.Here{Oo.Mem(pays, mb, r1, d), Oo.Regs(pays, r1, d), i, new2, old2}, (f, (ez, (fuel, (Inr{({==}, Inr{({==}, {==})})}, (
    Of.off.runs(y, Gc.Lim.none{}, max, st, ps, gs, b, a, c, cs, q, front, pays, pf, Ro.Run{q, y2, i2, us2}, Sa.Place{pt, pm, pk, pj, pu, pa}, e, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, ws, 2n+n, d, dm, m, r, ge, new, old, mb, r1, i, new2, old2, live2, room, spans, same, keeps, runs), (Np.placed.ends(e, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs}, ends), right))))))))))))

# The message
# -----------

# FACT: the step ends with the offer, and the message is right
def made.next(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +after: Gc.Le(40n, Rt.Layout.start(y)), +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cl.Funs(), +b: Nat, +a: Nat, +c: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +front: Ks.Front(y, a, c), +pays: Py.Pays, +pf: Oo.Fine(pays), +ns: Nm.Names, +us: List<&2, B.Func>,
  +y2: S.Bytes(), +i2: S.Bytes(), +us2: List<&2, S.Bytes()>, +pt: Nat, +pm: Nat, +pk: Maybe<&2, Fl.Val>, +pj: S.Bytes(), +pu: List<&2, S.Bytes()>, +pa: List<&2, S.Bytes()>,
  +e: Ss.Call, +fk: Nt.Fn, +vs: Fl.Val, +name: U32, +mask: U32, +g: Nt.Fn, +path: Pa.Path, +kr: Nat, +real: Pa.Offer, +held: Sa.Held.fine(cs, Ro.Run{q, y2, i2, us2}, Fl.Frame{fk, vs}, Sa.Held{g, path, kr, real, Th.Mine{Offer(fk, vs, mask), Th.Now.open{}}}), +ends: Ss.T(Sa.Call.ends_with_frames(e)), +rs: List<&2, Sa.Row>,
  +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Ro.Table(Pa.Offer), +rest: List<&2, S.Bytes()>, +asked: List<&2, S.Bytes()>,
  +ws: T.Mem(), +n: Nat, +ew: {Nv.Wds.length(ws) == n : Nat}, +few: Gc.Le(1n+n, Ma.Args.most()), +m: T.Mem(), +r: Gc.Regs, +ge: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(),
  +ss: Th.Seens(), +xs: T.Slots(), +tab: Th.Table(ss, xs, m, new, old, a, c), +has: Th.Main.has(Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Sa.Rows.mines(rs), ss, m), +bot: Ah.Holds(Re.Frames.tree(Nil{}), m, new, old, Ts.Turn.frame()), +freeAt: Sa.Free.at(Ss.Here{m, r, ge, new, old}), +flats: Ah.Flats(m, max), +rf: Sa.Rows.fine(cs, Ro.Run{q, y2, i2, us2}, rs), +ra: Sa.Run.at(Ro.Run{q, y2, i2, us2}, Sa.Place{pt, pm, pk, pj, pu, pa}, Ss.Call.step(Fs.Prog.blocks(q), Sa.Call.on(e, Con{Fl.Frame{fk, vs}, Sa.Rows.real(rs)}))), +good: Ss.T(Ss.Call.is_good(Sa.Call.on(e, Con{Fl.Frame{fk, vs}, Sa.Rows.role(b, rs)}))), +all: Ah.Holds.all(Ss.Call.trees(Sa.Call.on(e, Con{Fl.Frame{fk, vs}, Sa.Rows.role(b, rs)})), m, new, old, ws), +talks: Sa.Main.talks(Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Sa.Place{pt, pm, pk, pj, pu, pa}), +mb: T.Mem(), +r1: Gc.Regs, +i: Hp.Eng, +new2: Lv.Spots(), +old2: Lv.Spots(), +live2: Hp.Live(y, Gc.Lim.none{}, max, r1, i, new2, old2), +spans: Sa.Spans.at(Ss.Here{mb, r1, i, new2, old2}), +same: Bs.Same.below(Rt.Layout.start(y), m, mb), +keeps: Ah.Keeps(m, new, old, mb, new2, old2), +w: Nt.Wd, +cell: Ah.Holds(Gc.Tree.cell{Nt.Cell.frame{}, False{}, Ot.Cell.tree(n, e, g, Con{Fl.Frame{fk, vs}, Sa.Rows.role(b, rs)})}, mb, new2, old2, w), +p: Nat, +free: Gc.Le(Hp.Regs.free(y, r1), p), +ps2: Gc.Le(Rt.Layout.start(y), p),
  +bs: S.Bytes(), +kw: Nat, +j: Nat, +ft: Gc.Le(Ot.Ticket(rs), Ma.Open.most()), +hi: Gc.Le(1n+Nat.mul(2n, Ot.Ticket(rs)), c), +far: R.Far(j, T.Len(xs), Nat.mul(2n, Ot.Ticket(rs))),
  +z: Nt.Res, +ez: {z == Nt.Res.ret{Nt.Status.more(), Ss.Here.state(Ss.Here{Ot.Final(mb, p, S.Plus(bs, Ro.Tell.bytes(Os.Tell(Ot.Ticket(rs), p, By.len(bs)))), j, a, c, xs, Ot.Ticket(rs), Nt.Wd.slot{Nat.add(kw, p), By.len(Ro.Tell.bytes(Os.Tell(Ot.Ticket(rs), p, By.len(bs))))}), Hp.Regs.keep(r1, w), i, new2, old2})} : Nt.Res}, +says: Sb.Says(Os.Tell(Ot.Ticket(rs), p, By.len(bs)), Ss.Here.state(Ss.Here{Ot.Final(mb, p, S.Plus(bs, Ro.Tell.bytes(Os.Tell(Ot.Ticket(rs), p, By.len(bs)))), j, a, c, xs, Ot.Ticket(rs), Nt.Wd.slot{Nat.add(kw, p), By.len(Ro.Tell.bytes(Os.Tell(Ot.Ticket(rs), p, By.len(bs))))}), Hp.Regs.keep(r1, w), i, new2, old2})), +bw: By.words(bs, Ot.Final(mb, p, S.Plus(bs, Ro.Tell.bytes(Os.Tell(Ot.Ticket(rs), p, By.len(bs)))), j, a, c, xs, Ot.Ticket(rs), Nt.Wd.slot{Nat.add(kw, p), By.len(Ro.Tell.bytes(Os.Tell(Ot.Ticket(rs), p, By.len(bs))))}), p), +bi: Sk.In(p, By.len(bs), Nat.mul(Hp.Eng.pages(i), Nt.Page.words())),
  +item: {B.Body.is(Ns.Names.of(ns, us), Nil{}, bs) == Some{B.Item.call{Offer(fk, vs, mask)}} : Maybe<&2, B.Item>}, isr: Ro.Offer.is_real(Ro.Run{q, y2, i2, us2}, Offer(fk, vs, mask)), right: Th.Mines.right(Ro.Run{q, y2, i2, us2}, Sa.Rows.mines(rs))) -> St.Main.tells(Ns.Names.of(ns, us), Sa.Role{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{a, c}, cs, q}, Ro.Run{q, y2, i2, us2}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, St.Offers.far(Sa.Place{pt, pm, pk, pj, pu, pa}), z):
  +pages = Hp.Eng.pages(i)
  (Os.Tell(Ot.Ticket(rs), p, By.len(bs)), (Ss.Here{Ot.Final(mb, p, S.Plus(bs, Ro.Tell.bytes(Os.Tell(Ot.Ticket(rs), p, By.len(bs)))), j, a, c, xs, Ot.Ticket(rs), Nt.Wd.slot{Nat.add(kw, p), By.len(Ro.Tell.bytes(Os.Tell(Ot.Ticket(rs), p, By.len(bs))))}), Hp.Regs.keep(r1, w), i, new2, old2}, ((ez, (says, {==})),
    +prog => (Ro.Sent{Ro.Table.put(~B.Item, sent, 0, B.Item.call{Offer(fk, vs, mask)}), Con{Ro.Spot{Nat.mul(8n, p), By.len(bs)}, lent}}, (Rc.entry.read(Nil{}, Ns.Names.of(ns, us), Sa.Cell{prog, Ss.Here.state(Ss.Here{Ot.Final(mb, p, S.Plus(bs, Ro.Tell.bytes(Os.Tell(Ot.Ticket(rs), p, By.len(bs)))), j, a, c, xs, Ot.Ticket(rs), Nt.Wd.slot{Nat.add(kw, p), By.len(Ro.Tell.bytes(Os.Tell(Ot.Ticket(rs), p, By.len(bs))))}), Hp.Regs.keep(r1, w), i, new2, old2})}, sent, lent, Nat.mul(8n, p), By.len(bs), 0, bs, B.Item.call{Offer(fk, vs, mask)}, Rc.cell.read(bs, p, prog, Ot.Final(mb, p, S.Plus(bs, Ro.Tell.bytes(Os.Tell(Ot.Ticket(rs), p, By.len(bs)))), j, a, c, xs, Ot.Ticket(rs), Nt.Wd.slot{Nat.add(kw, p), By.len(Ro.Tell.bytes(Os.Tell(Ot.Ticket(rs), p, By.len(bs))))}), Hp.Regs.keep(r1, w), i, bw, bi), K.eq.refl(By.len(bs)), item),
      ({==}, (ticket.none(Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Sa.Rows.mines(rs), ss, m, ft, has), (Offer(fk, vs, mask), (offer.at(sent, Offer(fk, vs, mask)), (isr,
        (Sa.Place{pt, pm, pk, pj, pu, pa}, (Sa.Rest.offered{e}, (Con{Sa.Row{Fl.Frame{fk, vs}, Some{Sa.Held{g, path, kr, real, Th.Mine{Offer(fk, vs, mask), Th.Now.open{}}}}}, rs}, (Inr{({==}, Inr{({==}, {==})})}, (
          ({==}, Ot.made.rests(y, fine, Gc.Lim.none{}, max, st, ps, gs, b, a, c, cs, q, front, y2, i2, us2, pt, pm, pk, pj, pu, pa, e, Fl.Frame{fk, vs}, g, path, kr, real, Offer(fk, vs, mask), held, ends, rs, got, sent, lent, Ro.Table.put(~B.Item, sent, 0, B.Item.call{Offer(fk, vs, mask)}), Con{Ro.Spot{Nat.mul(8n, p), By.len(bs)}, lent}, wait, open, work, rest, asked, ws, n, ew, few, m, r, ge, new, old, mb, r1, i, new2, old2, live2, spans, same, keeps, w, cell, p, free, ps2,
            S.Plus(bs, Ro.Tell.bytes(Os.Tell(Ot.Ticket(rs), p, By.len(bs)))), j, ft, hi, Nt.Wd.slot{Nat.add(kw, p), By.len(Ro.Tell.bytes(Os.Tell(Ot.Ticket(rs), p, By.len(bs))))}, ss, xs, tab, far, has, bot, freeAt, flats, rf, ra, good, all, talks)), right)))))))))))))))
