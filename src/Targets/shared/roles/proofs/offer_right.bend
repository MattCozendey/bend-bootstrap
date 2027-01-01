# roles: Offer.law of steps.bend
# ==============================
#
# FACT offer: a main that comes to an offer ends the step with the note of it, or goes on without one. kinds, safe: Kinds.law and Safe.law of steps.bend.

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
import ../../../../Compiler/Runtime/proofs/gc_num.bend as Gn
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Select/impl.bend as Sel
import ../../../Pair/tuning.bend as Tu
import ../../../Wasm/tuning.bend as Tune
import ../../../Spirv/tuning.bend as Stu
import ../../target.bend as Tg
import ../collect.bend as Co
import ./collect_here.bend as Ch
import ./collect_room.bend as Cr
import ./collect_laid.bend as La
import ./collect_main.bend as Cm
import ./asks_role.bend as Ar
import ./role_fine.bend as Rf
import ./main_row_spec.bend as Ms
import ./main_end_spec.bend as Me2
import ./cut_offer.bend as Cf2
import ./stubs.bend as Sbs
import ./offer_asks.bend as As
import ./offer_sent.bend as Se
import ./kinds_left.bend as Kl


def front.of(+y: Rt.Layout, h: Cr.Laid(y)) -> Ks.Front(Sl.Layout.role(y), Rt.Layout.start(y), U32.to_nat(Sl.Slots.count())):
  (+lo, (+e, _)) = h
  (K.le.trans(39n, 40n, Rt.Layout.start(y), {==}, lo), (L.eq.le(Nat.add(U32.to_nat(Sl.Slots.count()), Nat.add(Rt.Layout.start(y), U32.to_nat(Sl.Slots.count()))), Rt.Layout.start(Sl.Layout.role(y)), e), K.le.add(Rt.Layout.start(Sl.Layout.role(y)), Rt.Layout.nursery(Sl.Layout.role(y)))))

def after.of(+y: Rt.Layout, h: Cr.Laid(y)) -> Gc.Le(40n, Rt.Layout.start(Sl.Layout.role(y))):
  (+lo, (+e, _)) = h
  %Equal.sym(Nat, Rt.Layout.start(Sl.Layout.role(y)), Nat.add(U32.to_nat(Sl.Slots.count()), Nat.add(Rt.Layout.start(y), U32.to_nat(Sl.Slots.count()))), e) : Gc.Le(40n, _)
  K.le.trans(40n, Rt.Layout.start(y), Nat.add(U32.to_nat(Sl.Slots.count()), Nat.add(Rt.Layout.start(y), U32.to_nat(Sl.Slots.count()))), lo, K.le.trans(Rt.Layout.start(y), Nat.add(Rt.Layout.start(y), U32.to_nat(Sl.Slots.count())), Nat.add(U32.to_nat(Sl.Slots.count()), Nat.add(Rt.Layout.start(y), U32.to_nat(Sl.Slots.count()))), K.le.add(Rt.Layout.start(y), U32.to_nat(Sl.Slots.count())), L.le.up(U32.to_nat(Sl.Slots.count()), Nat.add(Rt.Layout.start(y), U32.to_nat(Sl.Slots.count())))))

def asks.ensure(+y: Rt.Layout, +pays: Py.Pays, +b: Nat, +gs: Cl.Funs(), h: Ch.Asks(y, pays, b, gs)) -> Sb.Has.ensure(Sl.Layout.role(y), gs):
  (_, (_, +linked)) = h
  Cm.core.ensure(b, y, pays, gs, linked)

# LEMMA: the law for a role and a run by their parts
def parts(+y0: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cl.Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +pays: Py.Pays, +pf: Oo.Fine(pays), +ns: Nm.Names, +us: List<&2, B.Func>, +laid: Cr.Laid(y0), +asks: Ch.Asks(y0, pays, b, gs), +nf: Ns.Names.fine(ns), +own: Gc.Funs.in(Ma.Role.funs(b, Sl.Layout.role(y0), pays, Sl.Slots.of(y0), Co.Collect.funs(Ma.Code.collect(b), y0), Bl.Block.funs(Ma.Code.block(b), ns, Bl.No())), gs),
  +y2: S.Bytes(), +i2: S.Bytes(), +us2: List<&2, S.Bytes()>, +pt: Nat, +pm: Nat, +pk: Maybe<&2, Fl.Val>, +pj: S.Bytes(), +pu: List<&2, S.Bytes()>, +pa: List<&2, S.Bytes()>, +ok: {Fs.Prog.is_ok(q) == True{} : Bool},
  +e: Ss.Call, +fk: Nt.Fn, +vs: Fl.Val, +name: U32, +mask: U32, +g: Nt.Fn, +path: Pa.Path, +kr: Nat, +ends: Ss.T(Sa.Call.ends_with_frames(e)), +rs: List<&2, Sa.Row>, +fv: Gc.Le(Fl.Val.length(vs), 31n), +ef: {B.Names.fn(Ns.Names.of(ns, us), name) == Some{fk} : Maybe<&2, Nt.Fn>},
  +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Ro.Table(Pa.Offer), +rest: List<&2, S.Bytes()>, +asked: List<&2, S.Bytes()>, +ws: T.Mem(), +few: Gc.Lt(List.length(&2, Nt.Wd, ws), Ma.Args.most()), +fu: Nat, safe: Fs.Safe(q, i2, us2), +kinds: {Sa.Levels.are_kinds(vs) == True{} : Bool}, +held: Sa.Held.fine(cs, Ro.Run{q, y2, i2, us2}, Fl.Frame{fk, vs}, Sa.Held{g, path, kr, Cf2.Row.offer(fk, vs, mask), Th.Mine{Cf2.Row.offer(fk, vs, mask), Th.Now.open{}}}), right: Th.Mines.right(Ro.Run{q, y2, i2, us2}, Sa.Rows.mines(rs)), h: Ss.Here, runs: Sa.Main.runs(Sa.Role{Ss.Fix{Sl.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count())}, cs, q}, Ro.Run{q, y2, i2, us2}, Sa.Place{pt, pm, pk, pj, pu, pa}, Sa.Now.call{e}, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Ss.Go.jump{Ss.Call.fn(e)}, ws, h)) ->
  St.Main.next(Ns.Names.of(ns, us), Sa.Role{Ss.Fix{Sl.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count())}, cs, q}, Ro.Run{q, y2, i2, us2}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, St.Offers.far(Sa.Place{pt, pm, pk, pj, pu, pa}), As.Offer.steps(max, U32.to_nat(Sl.Slots.count()), ns), fu, Gc.Fn.run(fu, Nt.Fn.rt{Ma.Code.offer(b, List.length(&2, Nt.Wd, ws), List.length(&2, Nt.Fun, Bl.Block.funs(Ma.Code.block(b), ns, Bl.No())))}, List.append(&2, Nt.Wd, ws, Sw.More(List.length(&2, Nt.Wd, ws), Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), Ss.Here.state(h), gs)):
  match h runs:
    case Ss.Here{+m, +r, +ge, +new, +old} +runs:
      +bs0 = List.length(&2, Nt.Fun, Bl.Block.funs(Ma.Code.block(b), ns, Bl.No()))
      As.any(y0, As.asks.fine(y0, pays, b, gs, asks), after.of(y0, laid), max, st, ps, gs, b, cs, q, front.of(y0, laid), pays, pf, ns, us, asks, y2, i2, us2, pt, pm, pk, pj, pu, pa, e, fk, vs, name, mask, g, path, kr, Cf2.Row.offer(fk, vs, mask),
        Se.held(cs, q, y2, i2, us2, fk, vs, mask, g, path, kr, Cf2.Row.offer(fk, vs, mask), Th.Now.open{}, kinds, held), ends, rs, got, sent, lent, wait, open, work, rest, asked, List.length(&2, Nt.Wd, ws), K.lt.le(List.length(&2, Nt.Wd, ws), Ma.Args.most(), few), bs0, nf, asks.ensure(y0, pays, b, gs, asks),
        Fo.found(b, Sl.Layout.role(y0), pays, Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count()), y0, ns, bs0, {==}, gs, own), Gn.lit.le(129, Sl.Slots.count(), {==}), ef, fv, Se.real(cs, q, y2, i2, us2, fk, vs, mask, g, path, kr, Cf2.Row.offer(fk, vs, mask), Th.Now.open{}, ok, safe, kinds, held), right,
        ws, {==}, m, r, ge, new, old, runs, fu)

def four(+n: Nat) -> {Nat.sub(4n+n, 4n) == n : Nat}:
  K.sub.zero(n)

def len.of(+ws: T.Mem(), +f: Nt.Fn, +x: Nt.Wd, +y: Nt.Wd, +g: Nt.Fn, +ls: T.Mem(), +k: Nat, +els: {ls == List.append(&2, Nt.Wd, ws, Sw.More(List.length(&2, Nt.Wd, ws), f, x, y, g)) : T.Mem()}, +len: {List.length(&2, Nt.Wd, ls) == 4n+k : Nat}) -> {List.length(&2, Nt.Wd, ws) == k : Nat}:
  %four(List.length(&2, Nt.Wd, ws)) : {_ == k : Nat}
  %four(k) : {Nat.sub(4n+List.length(&2, Nt.Wd, ws), 4n) == _ : Nat}
  Equal.cong(Nat, Nat, x => Nat.sub(x, 4n), 4n+List.length(&2, Nt.Wd, ws), 4n+k, Equal.trans(Nat, 4n+List.length(&2, Nt.Wd, ws), List.length(&2, Nt.Wd, ls), 4n+k, Equal.sym(Nat, List.length(&2, Nt.Wd, ls), 4n+List.length(&2, Nt.Wd, ws), (%Equal.sym(T.Mem(), ls, List.append(&2, Nt.Wd, ws, Sw.More(List.length(&2, Nt.Wd, ws), f, x, y, g)), els) : {List.length(&2, Nt.Wd, _) == 4n+List.length(&2, Nt.Wd, ws) : Nat}; Sw.words.len(ws, List.length(&2, Nt.Wd, ws), {==}, f, x, y, g))), len))

# the premises as Offer.at has them
def site(+y0: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cl.Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +pays: Py.Pays, +pf: Oo.Fine(pays), +ns: Nm.Names, +us: List<&2, B.Func>, +laid: Cr.Laid(y0), +asks: Ch.Asks(y0, pays, b, gs), +nf: Ns.Names.fine(ns), +own: Gc.Funs.in(Ma.Role.funs(b, Sl.Layout.role(y0), pays, Sl.Slots.of(y0), Co.Collect.funs(Ma.Code.collect(b), y0), Bl.Block.funs(Ma.Code.block(b), ns, Bl.No())), gs),
  +y2: S.Bytes(), +i2: S.Bytes(), +us2: List<&2, S.Bytes()>, +pt: Nat, +pm: Nat, +pk: Maybe<&2, Fl.Val>, +pj: S.Bytes(), +pu: List<&2, S.Bytes()>, +pa: List<&2, S.Bytes()>, +ok: {Fs.Prog.is_ok(q) == True{} : Bool},
  +e: Ss.Call, +fk: Nt.Fn, +vs: Fl.Val, +name: U32, +mask: U32, +g: Nt.Fn, +path: Pa.Path, +kr: Nat, +ends: Ss.T(Sa.Call.ends_with_frames(e)), +rs: List<&2, Sa.Row>, +fv: Gc.Le(Fl.Val.length(vs), 31n), +ef: {B.Names.fn(Ns.Names.of(ns, us), name) == Some{fk} : Maybe<&2, Nt.Fn>},
  +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Ro.Table(Pa.Offer), +rest: List<&2, S.Bytes()>, +asked: List<&2, S.Bytes()>, +ws: T.Mem(), +few: Gc.Lt(List.length(&2, Nt.Wd, ws), Ma.Args.most()), +fu: Nat, safe: Fs.Safe(q, i2, us2), kinds: {Pa.Path.fork(Fs.Prog.blocks(q), path, i2, us2) == Some{Pa.Place{Fl.Frame{fk, vs}, [0n]}} : Maybe<&2, Pa.Place>} -> {Sa.Levels.are_kinds(vs) == True{} : Bool},
  +o: Pa.Offer, +eo: {o == Cf2.Row.offer(fk, vs, mask) : Pa.Offer}, +held: Sa.Held.fine(cs, Ro.Run{q, y2, i2, us2}, Fl.Frame{fk, vs}, Sa.Held{g, path, kr, o, Th.Mine{o, Th.Now.open{}}}), right: Th.Mines.right(Ro.Run{q, y2, i2, us2}, Sa.Rows.mines(rs)), +h: Ss.Here, runs: Sa.Main.runs(Sa.Role{Ss.Fix{Sl.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count())}, cs, q}, Ro.Run{q, y2, i2, us2}, Sa.Place{pt, pm, pk, pj, pu, pa}, Sa.Now.call{e}, Con{Sa.Row{Fl.Frame{fk, vs}, None{}}, rs}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Ss.Go.jump{Ss.Call.fn(e)}, ws, h), +ls: T.Mem(), +k: Nat, +els: {ls == List.append(&2, Nt.Wd, ws, Sw.More(List.length(&2, Nt.Wd, ws), Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)) : T.Mem()}, +len: {List.length(&2, Nt.Wd, ls) == 4n+k : Nat}) ->
  St.Main.next(Ns.Names.of(ns, us), Sa.Role{Ss.Fix{Sl.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count())}, cs, q}, Ro.Run{q, y2, i2, us2}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, St.Offers.far(Sa.Place{pt, pm, pk, pj, pu, pa}), As.Offer.steps(max, U32.to_nat(Sl.Slots.count()), ns), fu, Gc.Fn.run(fu, Nt.Fn.rt{Ma.Code.offer(b, k, List.length(&2, Nt.Fun, Bl.Block.funs(Ma.Code.block(b), ns, Bl.No())))}, ls, Ss.Here.state(h), gs)):
  +h2 = {(%eo : Sa.Held.fine(cs, Ro.Run{q, y2, i2, us2}, Fl.Frame{fk, vs}, Sa.Held{g, path, kr, _, Th.Mine{_, Th.Now.open{}}}); held) : Sa.Held.fine(cs, Ro.Run{q, y2, i2, us2}, Fl.Frame{fk, vs}, Sa.Held{g, path, kr, Cf2.Row.offer(fk, vs, mask), Th.Mine{Cf2.Row.offer(fk, vs, mask), Th.Now.open{}}})}
  %len.of(ws, Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g, ls, k, els, len) : St.Main.next(Ns.Names.of(ns, us), Sa.Role{Ss.Fix{Sl.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count())}, cs, q}, Ro.Run{q, y2, i2, us2}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, St.Offers.far(Sa.Place{pt, pm, pk, pj, pu, pa}), As.Offer.steps(max, U32.to_nat(Sl.Slots.count()), ns), fu, Gc.Fn.run(fu, Nt.Fn.rt{Ma.Code.offer(b, _, List.length(&2, Nt.Fun, Bl.Block.funs(Ma.Code.block(b), ns, Bl.No())))}, ls, Ss.Here.state(h), gs))
  %Equal.sym(T.Mem(), ls, List.append(&2, Nt.Wd, ws, Sw.More(List.length(&2, Nt.Wd, ws), Ss.Call.fn(e), S.Wd.u32(name), S.Wd.u32(mask), g)), els) : St.Main.next(Ns.Names.of(ns, us), Sa.Role{Ss.Fix{Sl.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, Sl.Slots{Rt.Layout.start(y0), U32.to_nat(Sl.Slots.count())}, cs, q}, Ro.Run{q, y2, i2, us2}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, St.Offers.far(Sa.Place{pt, pm, pk, pj, pu, pa}), As.Offer.steps(max, U32.to_nat(Sl.Slots.count()), ns), fu, Gc.Fn.run(fu, Nt.Fn.rt{Ma.Code.offer(b, List.length(&2, Nt.Wd, ws), List.length(&2, Nt.Fun, Bl.Block.funs(Ma.Code.block(b), ns, Bl.No())))}, _, Ss.Here.state(h), gs))
  parts(y0, max, st, ps, gs, b, cs, q, pays, pf, ns, us, laid, asks, nf, own, y2, i2, us2, pt, pm, pk, pj, pu, pa, ok, e, fk, vs, name, mask, g, path, kr, ends, rs, fv, ef, got, sent, lent, wait, open, work, rest, asked, ws, few, fu, safe, kinds(Se.fork(cs, q, y2, i2, us2, fk, vs, g, path, kr, Cf2.Row.offer(fk, vs, mask), Cf2.Row.offer(fk, vs, mask), Th.Now.open{}, h2)), h2, right, h, runs)

# The law
# -------

# steps that are enough
def Offer.count(r: Sa.Role) -> Nat:
  match r:
    case Sa.Role{Ss.Fix{_, _, +max, _, _}, _, _, Sl.Slots{_, +c}, _, +q}:
      As.Offer.steps(max, c, Nm.Prog.names(q))

# the program of the main in Flow, and the main
def Starts(~limits: Cfg.Limits, +st: List<&2, Fl.Block>) -> List<&2, Fl.Block>:
  List.append(&2, Fl.Block, Sel.Home.blocks(~limits, st), Sa.Stubs(Sbs.Next(Sel.Home.blocks(~limits, st))))

def Role(~memory: Rt.Layout, ~limits: Cfg.Limits, +q: Fs.Prog, +src: Rup.Source, +max: Nat) -> Sa.Role:
  Rf.Main.role(~memory, ~limits, q, src, Gc.Lim.none{}, max)

def good.ok(~limits: Cfg.Limits, +q: Fs.Prog, +p: S.Bytes(), +i: S.Bytes(), +rs: List<&2, S.Bytes()>, h: St.Run.good(~limits, Ro.Run{q, p, i, rs})) -> {Fs.Prog.is_ok(q) == True{} : Bool}:
  (_, (_, (_, (_, (_, (_, (ok, _))))))) = h
  ok

def levels.of(~limits: Cfg.Limits, kinds: St.Kinds.law(~limits), +q: Fs.Prog, +p: S.Bytes(), +i: S.Bytes(), +rs: List<&2, S.Bytes()>, +good: St.Run.good(~limits, Ro.Run{q, p, i, rs}), +path: Pa.Path, +f: Nt.Fn, +vs: Fl.Val,
  +fork: {Pa.Path.fork(Fs.Prog.blocks(q), path, i, rs) == Some{Pa.Place{Fl.Frame{f, vs}, [0n]}} : Maybe<&2, Pa.Place>}) -> {Sa.Levels.are_kinds(vs) == True{} : Bool}:
  (ks, _) = kinds
  Kl.whole(path, Fs.Prog.blocks(q), i, rs, f, vs, fork, ks(q)(p)(i)(rs)(good)(path)(f)(vs)([0n])(fork))

# the words of a U32 in the text of the law and here
def words.of(+ls: T.Mem(), +ws: T.Mem(), +f: Nt.Fn, name: U32, mask: U32, +g: Nt.Fn, h: {ls == List.append(&2, Nt.Wd, ws, [Nt.Wd.hdr{2n+List.length(&2, Nt.Wd, ws), f}, Bs.Wd.u32(name), Bs.Wd.u32(mask), Nt.Wd.fun{g}]) : T.Mem()}) ->
  {ls == List.append(&2, Nt.Wd, ws, Sw.More(List.length(&2, Nt.Wd, ws), f, S.Wd.u32(name), S.Wd.u32(mask), g)) : T.Mem()}:
  match name mask:
    case U32{+u} U32{+v}:
      h

# LEMMA: with the program and the role by their parts
def offer.at(~memory: Rt.Layout, ~limits: Cfg.Limits, +laid: Cr.Laid(memory), kinds: St.Kinds.law(~limits), safe: St.Safe.law(~limits), +src: Rup.Source, +max: Nat, +names: B.Names, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +p: S.Bytes(), +i: S.Bytes(), +us2: List<&2, S.Bytes()>,
  +good: St.Run.good(~limits, Ro.Run{Fs.Prog{st, ps}, p, i, us2}), +asks: Ch.Asks(memory, Tu.pays(), Rf.First(~limits, Fs.Prog{st, ps}), Rf.Src.funs(~memory, src)), built: Ms.Main.built(St.Main.made(~memory, Fs.Prog{st, ps}), names, Role(~memory, ~limits, Fs.Prog{st, ps}, src, max)),
  t: Ro.Talk, pl: Sa.Place, +d: Ss.Call, f: Fl.Frame, +rs: List<&2, Sa.Row>, +path: Pa.Path, +j: Nat, +o: Pa.Offer, +ls: T.Mem(), +h: Ss.Here, +k: Nat, +len: {List.length(&2, Nt.Wd, ls) == 4n+k : Nat},
  at: St.Offer.at(names, Role(~memory, ~limits, Fs.Prog{st, ps}, src, max), Ro.Run{Fs.Prog{st, ps}, p, i, us2}, t, pl, d, f, rs, path, j, o, ls, h), right: Th.Mines.right(Ro.Run{Fs.Prog{st, ps}, p, i, us2}, Sa.Rows.mines(rs)), +n: Nat) ->
  St.Main.next(names, Role(~memory, ~limits, Fs.Prog{st, ps}, src, max), Ro.Run{Fs.Prog{st, ps}, p, i, us2}, t, St.Offers.far(pl), Offer.count(Role(~memory, ~limits, Fs.Prog{st, ps}, src, max)), n,
    St.Offer.run(Ro.Run{Fs.Prog{st, ps}, p, i, us2}, Role(~memory, ~limits, Fs.Prog{st, ps}, src, max), k, n, ls, h)):
  match built t pl f at:
    case Tuple{_, Tuple{Tuple{_, Tuple{+nf, Tuple{+us, Tuple{+en, _}}}}, Tuple{_, Tuple{_, +own}}}} Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} Sa.Place{+pt, +pm, +pk, +pj, +pu, +pa} Fl.Frame{+fk, +vs}
        Tuple{+ws, Tuple{+name, Tuple{+mask, Tuple{+g, Tuple{+els, Tuple{Tuple{+ends, +few}, Tuple{Tuple{Tuple{+ef, +cuts}, Tuple{+eo, +held}}, +runs}}}}}}}:
      +q = {Fs.Prog{st, ps} : Fs.Prog}
      +ns = Nm.Prog.names(q)
      +ok = {good.ok(~limits, q, p, i, us2, good) : {Fs.Prog.is_ok(q) == True{} : Bool}}
      +e2 = {(%en : {B.Names.fn(_, name) == Some{fk} : Maybe<&2, Nt.Fn>}; ef) : {B.Names.fn(Ns.Names.of(ns, us), name) == Some{fk} : Maybe<&2, Nt.Fn>}}
      %Equal.sym(B.Names, names, Ns.Names.of(ns, us), en) : St.Main.next(_, Role(~memory, ~limits, q, src, max), Ro.Run{q, p, i, us2}, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, St.Offers.far(Sa.Place{pt, pm, pk, pj, pu, pa}), Offer.count(Role(~memory, ~limits, q, src, max)), n,
        St.Offer.run(Ro.Run{q, p, i, us2}, Role(~memory, ~limits, q, src, max), k, n, ls, h))
      site(memory, max, Starts(~limits, st), Rf.Homes(~limits, ps, Cu.End.value{}), Rf.Src.funs(~memory, src), Rf.First(~limits, q), Rf.Prog.cuts(q, Cu.End.value{}), q, Tu.pays(), St.pays.fine(), ns, us, laid, asks, nf, own, p, i, us2, pt, pm, pk, pj, pu, pa, ok,
        d, fk, vs, name, mask, g, path, j, ends, rs, Se.few(q, ok, fk, g, Fl.Val.length(vs), mask, cuts), e2, got, sent, lent, wait, open, work, rest, asked, ws, few, n,
        +x => w => safe(Ro.Run{q, p, i, us2})(good)((x, w)), +fork => levels.of(~limits, kinds, q, p, i, us2, good, path, fk, vs, fork), o, eo, held, right, h, runs, ls, k, words.of(ls, ws, Ss.Call.fn(d), name, mask, g, els), len)

# r is the role of the program
def offer.eq(~memory: Rt.Layout, ~limits: Cfg.Limits, +laid: Cr.Laid(memory), kinds: St.Kinds.law(~limits), safe: St.Safe.law(~limits), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, q: Fs.Prog, +p: S.Bytes(), +i: S.Bytes(), +us2: List<&2, S.Bytes()>,
  +good: St.Run.good(~limits, Ro.Run{q, p, i, us2}), +main: {Ma.Prog.main(~memory, ~limits, ~Tu.pays(), q) == Some{src} : Maybe<&2, Rup.Source>}, +er: {r == Role(~memory, ~limits, q, src, max) : Sa.Role}, +fine: Rf.Role.fine(r), +built: Ms.Main.built(St.Main.made(~memory, q), names, r),
  +t: Ro.Talk, +pl: Sa.Place, +d: Ss.Call, +f: Fl.Frame, +rs: List<&2, Sa.Row>, +path: Pa.Path, +j: Nat, +o: Pa.Offer, +ls: T.Mem(), +h: Ss.Here, +k: Nat, +len: {List.length(&2, Nt.Wd, ls) == 4n+k : Nat},
  +at: St.Offer.at(names, r, Ro.Run{q, p, i, us2}, t, pl, d, f, rs, path, j, o, ls, h), right: Th.Mines.right(Ro.Run{q, p, i, us2}, Sa.Rows.mines(rs)), +n: Nat) ->
  St.Main.next(names, r, Ro.Run{q, p, i, us2}, t, St.Offers.far(pl), Offer.count(r), n, St.Offer.run(Ro.Run{q, p, i, us2}, r, k, n, ls, h)):
  match q good main er built at right:
    case Fs.Prog{+st, +ps} +good +main +er +built +at right:
      +R = Role(~memory, ~limits, Fs.Prog{st, ps}, src, max)
      +fine2 = {(%er : Rf.Role.fine(_); fine) : Rf.Role.fine(Role(~memory, ~limits, Fs.Prog{st, ps}, src, max))}
      +built2 = {(%er : Ms.Main.built(St.Main.made(~memory, Fs.Prog{st, ps}), names, _); built) : Ms.Main.built(St.Main.made(~memory, Fs.Prog{st, ps}), names, Role(~memory, ~limits, Fs.Prog{st, ps}, src, max))}
      +at2 = {(%er : St.Offer.at(names, _, Ro.Run{Fs.Prog{st, ps}, p, i, us2}, t, pl, d, f, rs, path, j, o, ls, h); at) : St.Offer.at(names, Role(~memory, ~limits, Fs.Prog{st, ps}, src, max), Ro.Run{Fs.Prog{st, ps}, p, i, us2}, t, pl, d, f, rs, path, j, o, ls, h)}
      %Equal.sym(Sa.Role, r, R, er) : St.Main.next(names, _, Ro.Run{Fs.Prog{st, ps}, p, i, us2}, t, St.Offers.far(pl), Offer.count(_), n, St.Offer.run(Ro.Run{Fs.Prog{st, ps}, p, i, us2}, _, k, n, ls, h))
      offer.at(~memory, ~limits, laid, kinds, safe, src, max, names, st, ps, p, i, us2, good, Ar.main(~memory, ~limits, laid, Fs.Prog{st, ps}, src, main, Gc.Lim.none{}, max, fine2), built2, t, pl, d, f, rs, path, j, o, ls, h, k, len, at2, right, n)

# FACT: Offer.law of steps.bend
def offer(~memory: Rt.Layout, ~limits: Cfg.Limits, +laid: Cr.Laid(memory), kinds: St.Kinds.law(~limits), safe: St.Safe.law(~limits), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, run: Ro.Run, of: St.Main.is_of(~memory, ~limits, src, max, names, r, run),
  +t: Ro.Talk, +pl: Sa.Place, +d: Ss.Call, +f: Fl.Frame, +rs: List<&2, Sa.Row>, +path: Pa.Path, +j: Nat, +o: Pa.Offer, +ls: T.Mem(), +h: Ss.Here, +k: Nat, +len: {List.length(&2, Nt.Wd, ls) == 4n+k : Nat},
  at: St.Offer.at(names, r, run, t, pl, d, f, rs, path, j, o, ls, h), right: Th.Mines.right(run, Sa.Rows.mines(rs)), +n: Nat) ->
  St.Main.next(names, r, run, t, St.Offers.far(pl), Offer.count(r), n, St.Offer.run(run, r, k, n, ls, h)):
  match run of at right:
    case Ro.Run{+q, +p, +i, +us2} Tuple{Tuple{+good, +main}, Tuple{+er, Tuple{+fine, Tuple{+built, _}}}} +at right:
      offer.eq(~memory, ~limits, laid, kinds, safe, src, max, names, r, q, p, i, us2, good, main, er, fine, built, t, pl, d, f, rs, path, j, o, ls, h, k, len, at, right, n)

# With the numbers of the targets
# -------------------------------

def wasm(kinds: St.Kinds.law(~Tune.limits()), safe: St.Safe.law(~Tune.limits())) -> St.Offer.law(~Tune.layout(), ~Tune.limits(), ~(r => Offer.count(r))):
  +src => +max => +names => +r => +run => of => +t => +p => +d => +f => +rs => +path => +j => +o => +ls => +h => +k => +len => at => right => +n =>
    offer(~Tune.layout(), ~Tune.limits(), La.wasm(), kinds, safe, src, max, names, r, run, of, t, p, d, f, rs, path, j, o, ls, h, k, len, at, right, n)

def spirv(kinds: St.Kinds.law(~Stu.limits()), safe: St.Safe.law(~Stu.limits())) -> St.Offer.law(~Stu.layout(), ~Stu.limits(), ~(r => Offer.count(r))):
  +src => +max => +names => +r => +run => of => +t => +p => +d => +f => +rs => +path => +j => +o => +ls => +h => +k => +len => at => right => +n =>
    offer(~Stu.layout(), ~Stu.limits(), La.spirv(), kinds, safe, src, max, names, r, run, of, t, p, d, f, rs, path, j, o, ls, h, k, len, at, right, n)
