# roles: a value comes to a frame with an offer, with room or not
# ===============================================================
#
# Join.law of steps.bend for any heap. With room for the 3 words of its cell Fun.join runs (main_ways.bend). Without, it asks for it first: a
# collection of a main keeps Main.runs (collect_here.bend), and Fun.join runs again, now with room.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_num.bend as Nu
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_enter.bend as En
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../Compiler/Select/proofs/sim_begin.bend as Sbg
import ../../../Pair/body.bend as B
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../cut.bend as Cu
import ../pays.bend as Py
import ../slots.bend as Sl2
import ../main.bend as Ma
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./talk_held.bend as Th
import ./state.bend as St
import ./steps.bend as Sb
import ./main_mark.bend as Mm
import ./main_goes.bend as Mg
import ./main_rests.bend as Mr
import ./main_wait.bend as Wa
import ./main_join.bend as Jo
import ./main_joined.bend as Jd
import ./main_ways.bend as Ml
import ./work_any.bend as Any
import ./collect_role.bend as Cl
import ./collect_here.bend as Ch
import ./next_later.bend as Nl

# whether there is the room
def Join.short(h: Ss.Here) -> Bool:
  match h:
    case Ss.Here{_, +r, _, _, _}: Nat.is_lt(Hp.Regs.lim(r), 3n+Gc.Regs.hp(r))

def join.room(h: Ss.Here, e: {Join.short(h) == False{} : Bool}) -> Ss.Here.room(h, 3n):
  match h e:
    case Ss.Here{_, +r, _, _, _} e: En.room.of(r, 3n, K.lt.not(Hp.Regs.lim(r), 3n+Gc.Regs.hp(r), e))

def Found(x: Ss.Fix, +b: Nat, sl: Sl2.Slots, +gs: R.Funs()) -> Data:
  match x sl:
    case Ss.Fix{+y, _, _, _, _} Sl2.Slots{+a, +c}: Mg.Name(gs, Ma.Fun.join(b, y, Sl2.Slots{a, c}))

def found.of(x: Ss.Fix, +b: Nat, +pays: Py.Pays, sl: Sl2.Slots, +gs: R.Funs(), h: Jd.Fun.linked(x, b, pays, sl, gs)) -> Found(x, b, sl, gs):
  match x sl h:
    case Ss.Fix{_, _, _, _, _} Sl2.Slots{_, _} Tuple{a, _}: a

# FACT: without it Fun.join asks for it, in one step
def join.asks(x: Ss.Fix, +gs: R.Funs(), +b: Nat, sl: Sl2.Slots, h: Ss.Here, found: Found(x, b, sl, gs), tight: Ss.Here.tight(x, h), e: {Join.short(h) == True{} : Bool}, +ws: T.Mem(), +len: {Nv.Wds.length(ws) == 2n : Nat}, +g: Ss.Go, +names: {Ss.Go.fn(g) == Some{Nt.Fn.rt{Ma.Code.join(b)}} : Maybe<&2, Nt.Fn>}, +u: Nat) ->
  Gc.And({Ss.Go.run(1n+u, g, ws, Ss.Here.state(h), gs) == Gc.Fn.run(u, Nt.Fn.rt{Sl.Rt.collect(2n)}, Cl.Ls(ws, 3n, Nt.Fn.rt{Ma.Code.join(b)}), Ss.Here.state(h), gs) : Nt.Res}, {Ss.Go.run(0n, g, ws, Ss.Here.state(h), gs) == Nt.Res.more{} : Nt.Res}):
  match x sl h found tight e:
    case Ss.Fix{+y, +q, +max, +bl, +ps} Sl2.Slots{+a, +c} Ss.Here{+m, +r, +i, +new, +old} +found Tuple{+live, _} +e:
      +f = {Nt.Fn.rt{Ma.Code.join(b)} : Nt.Fn}
      +l0 = {Sh.live.out(y, q, max, bl, ps, m, r, i, new, old, live) : Hp.Live(y, q, max, r, i, new, old)}
      +fits = {Mm.sum.fits(y, q, max, r, i, new, old, l0, 3n, Wa.small.of(3n, 3, {==}, {==})) : Mm.Fits(3n+Gc.Regs.hp(r))}
      +body = {Do.Fun.body(Ma.Fun.join(b, y, Sl2.Slots{a, c})) : Nt.Ins}
      +lt = {K.lt.le(Hp.Regs.lim(r), 3n+Gc.Regs.hp(r), e) : Gc.Le(1n+Hp.Regs.lim(r), 3n+Gc.Regs.hp(r))}
      (Equal.trans(Nt.Res, Ss.Go.run(1n+u, g, ws, R.St(m, r, i), gs), Gc.Fn.run(1n+u, f, ws, R.St(m, r, i), gs), Gc.Fn.run(u, Nt.Fn.rt{Sl.Rt.collect(2n)}, Cl.Ls(ws, 3n, f), R.St(m, r, i), gs),
          Sbg.go.run.of(g, 1n+u, f, names, 2n, body, ws, R.St(m, r, i), gs, found, len), En.fun.ask(u, 2n, f, 2n, Jo.Join.code(b, y, a, c), ws, len, m, r, i, gs, found, fits, lt)),
        Equal.trans(Nt.Res, Ss.Go.run(0n, g, ws, R.St(m, r, i), gs), Gc.Fn.run(0n, f, ws, R.St(m, r, i), gs), Nt.Res.more{},
          Sbg.go.run.of(g, 0n, f, names, 2n, body, ws, R.St(m, r, i), gs, found, len), En.body.ask(0n, 2n, f, 2n, Jo.Join.code(b, y, a, c), ws, len, m, r, i, gs, found, fits, lt)))

# what of Main.runs says where the run is
def join.at(+names: B.Names, +y0: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +b: Nat, +pays: Py.Pays, +hp: Mm.Pays.fine(pays), +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +t: Ro.Talk, +p: St.Place, +v: Fl.Val, +fr: Fl.Frame, +cut: Nt.Fn, +path: Pa.Path, +k: Nat, +real: Pa.Offer, +o: Pa.Offer, +now: Th.Now, +rest: List<&2, St.Row>, +go: Ss.Go, +ws: T.Mem(), +h: Ss.Here, runs: St.Main.runs(Ch.Of(y0, max, st, ps, gs, b, cs, q), run, p, St.Now.give{v}, Con{St.Row{fr, Some{St.Held{cut, path, k, real, Th.Mine{o, now}}}}, rest}, t, go, ws, h)) ->
  Gc.And({Ss.Go.fn(go) == Some{Nt.Fn.rt{Ma.Code.join(b)}} : Maybe<&2, Nt.Fn>}, Gc.And(Ss.Here.tight(Ss.Fix{Sl2.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, h), Ss.Here.all(h, Re.Pair.trees(Re.Tree.of(v), Re.Frames.tree(St.Rows.role(b, Con{St.Row{fr, Some{St.Held{cut, path, k, real, Th.Mine{o, now}}}}, rest}))), ws))):
  match runs:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{+names, _}, Tuple{+tight, Tuple{+all, _}}}, _}}}}}: (names, (tight, all))

# the steps for a collection and for what comes after it
def bound.up(+c: Nat, +b0: Nat) -> Gc.Le(2n+b0, Nat.add(c, 2n+b0)):
  L.lin([c, b0], L.P{L.C{2n}, L.V{1n}}, L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}, Nil{}, Unit{}, {==})

def bound.next(+c: Nat, +b0: Nat, +u: Nat, +lt: Gc.Lt(u, c)) -> Gc.Lt(1n+u, Nat.add(c, 2n+b0)):
  K.le.lt(1n+u, Nat.add(c, 2n+b0), L.lin([c, b0, u], L.P{L.C{2n}, L.V{2n}}, L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}, [L.F{L.P{L.C{1n}, L.V{2n}}, L.V{0n}}], (K.lt.le(u, c, lt), Unit{}), {==}))

def bound.zero(+c: Nat, +b0: Nat) -> Gc.Lt(0n, Nat.add(c, 2n+b0)):
  K.le.lt(0n, Nat.add(c, 2n+b0), L.lin([c, b0], L.C{1n}, L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}, Nil{}, Unit{}, {==}))

def bound.wide(+c: Nat, +b0: Nat) -> Gc.Le(b0, Nat.add(c, 2n+b0)):
  L.lin([c, b0], L.V{1n}, L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}, Nil{}, Unit{}, {==})

# with room, with the bound of both ways
def join.roomy(+names: B.Names, +y0: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +b: Nat, +pays: Py.Pays, +hp: Mm.Pays.fine(pays), +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +t: Ro.Talk, +p: St.Place, +v: Fl.Val, +fr: Fl.Frame, +cut: Nt.Fn, +path: Pa.Path, +k: Nat, +real: Pa.Offer, +o: Pa.Offer, +now: Th.Now, +rest: List<&2, St.Row>, +asks: Ch.Asks(y0, pays, b, gs), +linked: Jd.Fun.linked(Ss.Fix{Sl2.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, b, pays, Sl2.Slots.of(y0), gs), +fine: Ss.Fix.fine(Ss.Fix{Sl2.Layout.role(y0), Gc.Lim.none{}, max, st, ps}), +in: Mr.Slots.fine(Ss.Fix{Sl2.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, Sl2.Slots.of(y0)), +same: Mr.Same(run, q), +b0: Nat, +l4: Gc.Le(4n+Sl2.Slots.most(Sl2.Slots.of(y0)), b0), +l8: Gc.Le(8n+max, b0), +go: Ss.Go, +ws: T.Mem(), +h: Ss.Here, +room: Ss.Here.room(h, 3n), +n: Nat, runs: St.Main.runs(Ch.Of(y0, max, st, ps, gs, b, cs, q), run, p, St.Now.give{v}, Con{St.Row{fr, Some{St.Held{cut, path, k, real, Th.Mine{o, now}}}}, rest}, t, go, ws, h), mr: Th.Mines.right(run, St.Rows.mines(Con{St.Row{fr, Some{St.Held{cut, path, k, real, Th.Mine{o, now}}}}, rest}))) ->
  Sb.Main.next(names, Ch.Of(y0, max, st, ps, gs, b, cs, q), run, t, Sb.Runs.far(p, St.Now.give{v}, Con{St.Row{fr, Some{St.Held{cut, path, k, real, Th.Mine{o, now}}}}, rest}), b0, n, Ss.Go.run(n, go, ws, Ss.Here.state(h), gs)):
  Ml.join(p, St.Held{cut, path, k, real, Th.Mine{o, now}}, names, Ss.Fix{Sl2.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, pays, hp, Sl2.Slots.of(y0), cs, q, run, t, v, fr, rest, go, ws, h, linked, fine, in, same, room, n, b0, l4, l8, runs, mr)

# what the collection comes to
def join.then(+names: B.Names, +y0: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +b: Nat, +pays: Py.Pays, +hp: Mm.Pays.fine(pays), +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +t: Ro.Talk, +p: St.Place, +v: Fl.Val, +fr: Fl.Frame, +cut: Nt.Fn, +path: Pa.Path, +k: Nat, +real: Pa.Offer, +o: Pa.Offer, +now: Th.Now, +rest: List<&2, St.Row>, +asks: Ch.Asks(y0, pays, b, gs), +linked: Jd.Fun.linked(Ss.Fix{Sl2.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, b, pays, Sl2.Slots.of(y0), gs), +fine: Ss.Fix.fine(Ss.Fix{Sl2.Layout.role(y0), Gc.Lim.none{}, max, st, ps}), +in: Mr.Slots.fine(Ss.Fix{Sl2.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, Sl2.Slots.of(y0)), +same: Mr.Same(run, q), +b0: Nat, +l4: Gc.Le(4n+Sl2.Slots.most(Sl2.Slots.of(y0)), b0), +l8: Gc.Le(8n+max, b0), +u: Nat, +e: Nt.Res,
  a: Ch.Asked(o2 => ws2 => h2 => St.Main.runs(Ch.Of(y0, max, st, ps, gs, b, cs, q), run, p, St.Now.give{v}, Con{St.Row{fr, Some{St.Held{cut, path, k, real, Th.Mine{o, now}}}}, rest}, t, o2, ws2, h2), max, gs, Nt.Fn.rt{Ma.Code.join(b)}, 3n, u, e), mr: Th.Mines.right(run, St.Rows.mines(Con{St.Row{fr, Some{St.Held{cut, path, k, real, Th.Mine{o, now}}}}, rest}))) ->
  Sb.Main.next(names, Ch.Of(y0, max, st, ps, gs, b, cs, q), run, t, Sb.Runs.far(p, St.Now.give{v}, Con{St.Row{fr, Some{St.Held{cut, path, k, real, Th.Mine{o, now}}}}, rest}), Nat.add(Gc.Steps(max), 2n+b0), 1n+u, e):
  match a mr:
    case Inl{Tuple{w, +lt}} _: Inl{Inl{Inr{(w, bound.next(Gc.Steps(max), b0, u, lt))}}}
    case Inr{Inl{w}} _: Inl{Inr{Inl{Inl{w}}}}
    case Inr{Inr{Tuple{+j, Tuple{+ws, Tuple{+h, Tuple{+eu, Tuple{+ee, Tuple{+room, +runs}}}}}}}} mr:
      %Equal.sym(Nat, u, 1n+j, eu) : Sb.Main.next(names, Ch.Of(y0, max, st, ps, gs, b, cs, q), run, t, Sb.Runs.far(p, St.Now.give{v}, Con{St.Row{fr, Some{St.Held{cut, path, k, real, Th.Mine{o, now}}}}, rest}), Nat.add(Gc.Steps(max), 2n+b0), 1n+_, e)
      Nl.later(names, Ch.Of(y0, max, st, ps, gs, b, cs, q), run, t, Sb.Runs.far(p, St.Now.give{v}, Con{St.Row{fr, Some{St.Held{cut, path, k, real, Th.Mine{o, now}}}}, rest}), b0, Nat.add(Gc.Steps(max), 2n+b0), 2n, j, e, bound.up(Gc.Steps(max), b0),
        (%Equal.sym(Nt.Res, e, Ss.Go.run(j, Ss.Go.goto{Nt.Wd.hdr{0n, Nt.Fn.rt{Ma.Code.join(b)}}}, ws, Ss.Here.state(h), gs), ee) : Sb.Main.next(names, Ch.Of(y0, max, st, ps, gs, b, cs, q), run, t, Sb.Runs.far(p, St.Now.give{v}, Con{St.Row{fr, Some{St.Held{cut, path, k, real, Th.Mine{o, now}}}}, rest}), b0, j, _);
          join.roomy(names, y0, max, st, ps, gs, b, pays, hp, cs, q, run, t, p, v, fr, cut, path, k, real, o, now, rest, asks, linked, fine, in, same, b0, l4, l8, Ss.Go.goto{Nt.Wd.hdr{0n, Nt.Fn.rt{Ma.Code.join(b)}}}, ws, h, room, j, runs, mr)))

def three.few() -> Gc.Le(3n, U32.to_nat(Gc.Ask.most())):
  Nu.lit.le(3, Gc.Ask.most(), {==})

def join.far(n: Nat, +names: B.Names, +y0: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +b: Nat, +pays: Py.Pays, +hp: Mm.Pays.fine(pays), +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +t: Ro.Talk, +p: St.Place, +v: Fl.Val, +fr: Fl.Frame, +cut: Nt.Fn, +path: Pa.Path, +k: Nat, +real: Pa.Offer, +o: Pa.Offer, +now: Th.Now, +rest: List<&2, St.Row>, +asks: Ch.Asks(y0, pays, b, gs), +linked: Jd.Fun.linked(Ss.Fix{Sl2.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, b, pays, Sl2.Slots.of(y0), gs), +fine: Ss.Fix.fine(Ss.Fix{Sl2.Layout.role(y0), Gc.Lim.none{}, max, st, ps}), +in: Mr.Slots.fine(Ss.Fix{Sl2.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, Sl2.Slots.of(y0)), +same: Mr.Same(run, q), +b0: Nat, +l4: Gc.Le(4n+Sl2.Slots.most(Sl2.Slots.of(y0)), b0), +l8: Gc.Le(8n+max, b0), +go: Ss.Go, +ws: T.Mem(), +h: Ss.Here, +e: {Join.short(h) == True{} : Bool}, +runs: St.Main.runs(Ch.Of(y0, max, st, ps, gs, b, cs, q), run, p, St.Now.give{v}, Con{St.Row{fr, Some{St.Held{cut, path, k, real, Th.Mine{o, now}}}}, rest}, t, go, ws, h),
  w: Gc.And({Ss.Go.fn(go) == Some{Nt.Fn.rt{Ma.Code.join(b)}} : Maybe<&2, Nt.Fn>}, Gc.And(Ss.Here.tight(Ss.Fix{Sl2.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, h), Ss.Here.all(h, Re.Pair.trees(Re.Tree.of(v), Re.Frames.tree(St.Rows.role(b, Con{St.Row{fr, Some{St.Held{cut, path, k, real, Th.Mine{o, now}}}}, rest}))), ws))), mr: Th.Mines.right(run, St.Rows.mines(Con{St.Row{fr, Some{St.Held{cut, path, k, real, Th.Mine{o, now}}}}, rest}))) ->
  Sb.Main.next(names, Ch.Of(y0, max, st, ps, gs, b, cs, q), run, t, Sb.Runs.far(p, St.Now.give{v}, Con{St.Row{fr, Some{St.Held{cut, path, k, real, Th.Mine{o, now}}}}, rest}), Nat.add(Gc.Steps(max), 2n+b0), n, Ss.Go.run(n, go, ws, Ss.Here.state(h), gs)):
  match n w mr:
    case 0n Tuple{+nm, Tuple{+ti, +all}} _:
      +len = {Any.two.len(ws, Re.Tree.of(v), Re.Frames.tree(St.Rows.role(b, Con{St.Row{fr, Some{St.Held{cut, path, k, real, Th.Mine{o, now}}}}, rest})), h, all) : {Nv.Wds.length(ws) == 2n : Nat}}
      Inl{Inl{Inr{(L.snd({Ss.Go.run(1n, go, ws, Ss.Here.state(h), gs) == Gc.Fn.run(0n, Nt.Fn.rt{Sl.Rt.collect(2n)}, Cl.Ls(ws, 3n, Nt.Fn.rt{Ma.Code.join(b)}), Ss.Here.state(h), gs) : Nt.Res}, {Ss.Go.run(0n, go, ws, Ss.Here.state(h), gs) == Nt.Res.more{} : Nt.Res}, join.asks(Ss.Fix{Sl2.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, Sl2.Slots.of(y0), h, found.of(Ss.Fix{Sl2.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, b, pays, Sl2.Slots.of(y0), gs, linked), ti, e, ws, len, go, nm, 0n)), bound.zero(Gc.Steps(max), b0))}}}
    case 1n+(+u) Tuple{+nm, Tuple{+ti, +all}} mr:
      +len = {Any.two.len(ws, Re.Tree.of(v), Re.Frames.tree(St.Rows.role(b, Con{St.Row{fr, Some{St.Held{cut, path, k, real, Th.Mine{o, now}}}}, rest})), h, all) : {Nv.Wds.length(ws) == 2n : Nat}}
      +z = {Gc.Fn.run(u, Nt.Fn.rt{Sl.Rt.collect(2n)}, Cl.Ls(ws, 3n, Nt.Fn.rt{Ma.Code.join(b)}), Ss.Here.state(h), gs) : Nt.Res}
      %Equal.sym(Nt.Res, Ss.Go.run(1n+u, go, ws, Ss.Here.state(h), gs), z, L.fst({Ss.Go.run(1n+u, go, ws, Ss.Here.state(h), gs) == z : Nt.Res}, {Ss.Go.run(0n, go, ws, Ss.Here.state(h), gs) == Nt.Res.more{} : Nt.Res}, join.asks(Ss.Fix{Sl2.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, gs, b, Sl2.Slots.of(y0), h, found.of(Ss.Fix{Sl2.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, b, pays, Sl2.Slots.of(y0), gs, linked), ti, e, ws, len, go, nm, u))) :
        Sb.Main.next(names, Ch.Of(y0, max, st, ps, gs, b, cs, q), run, t, Sb.Runs.far(p, St.Now.give{v}, Con{St.Row{fr, Some{St.Held{cut, path, k, real, Th.Mine{o, now}}}}, rest}), Nat.add(Gc.Steps(max), 2n+b0), 1n+u, _)
      join.then(names, y0, max, st, ps, gs, b, pays, hp, cs, q, run, t, p, v, fr, cut, path, k, real, o, now, rest, asks, linked, fine, in, same, b0, l4, l8, u, z, Ch.runs(y0, pays, max, st, ps, gs, b, asks, cs, q, run, p, St.Now.give{v}, Con{St.Row{fr, Some{St.Held{cut, path, k, real, Th.Mine{o, now}}}}, rest}, t, go, ws, h, runs, {==}, 3n, three.few(), u), mr)

def join.if(d: Bool, +names: B.Names, +y0: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +b: Nat, +pays: Py.Pays, +hp: Mm.Pays.fine(pays), +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +t: Ro.Talk, +p: St.Place, +v: Fl.Val, +fr: Fl.Frame, +cut: Nt.Fn, +path: Pa.Path, +k: Nat, +real: Pa.Offer, +o: Pa.Offer, +now: Th.Now, +rest: List<&2, St.Row>, +asks: Ch.Asks(y0, pays, b, gs), +linked: Jd.Fun.linked(Ss.Fix{Sl2.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, b, pays, Sl2.Slots.of(y0), gs), +fine: Ss.Fix.fine(Ss.Fix{Sl2.Layout.role(y0), Gc.Lim.none{}, max, st, ps}), +in: Mr.Slots.fine(Ss.Fix{Sl2.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, Sl2.Slots.of(y0)), +same: Mr.Same(run, q), +b0: Nat, +l4: Gc.Le(4n+Sl2.Slots.most(Sl2.Slots.of(y0)), b0), +l8: Gc.Le(8n+max, b0), +go: Ss.Go, +ws: T.Mem(), +h: Ss.Here, +n: Nat, +e: {Join.short(h) == d : Bool}, +runs: St.Main.runs(Ch.Of(y0, max, st, ps, gs, b, cs, q), run, p, St.Now.give{v}, Con{St.Row{fr, Some{St.Held{cut, path, k, real, Th.Mine{o, now}}}}, rest}, t, go, ws, h), mr: Th.Mines.right(run, St.Rows.mines(Con{St.Row{fr, Some{St.Held{cut, path, k, real, Th.Mine{o, now}}}}, rest}))) ->
  Sb.Main.next(names, Ch.Of(y0, max, st, ps, gs, b, cs, q), run, t, Sb.Runs.far(p, St.Now.give{v}, Con{St.Row{fr, Some{St.Held{cut, path, k, real, Th.Mine{o, now}}}}, rest}), Nat.add(Gc.Steps(max), 2n+b0), n, Ss.Go.run(n, go, ws, Ss.Here.state(h), gs)):
  match d:
    case True{}: join.far(n, names, y0, max, st, ps, gs, b, pays, hp, cs, q, run, t, p, v, fr, cut, path, k, real, o, now, rest, asks, linked, fine, in, same, b0, l4, l8, go, ws, h, e, runs, join.at(names, y0, max, st, ps, gs, b, pays, hp, cs, q, run, t, p, v, fr, cut, path, k, real, o, now, rest, go, ws, h, runs), mr)
    case False{}: Nl.later(names, Ch.Of(y0, max, st, ps, gs, b, cs, q), run, t, Sb.Runs.far(p, St.Now.give{v}, Con{St.Row{fr, Some{St.Held{cut, path, k, real, Th.Mine{o, now}}}}, rest}), b0, Nat.add(Gc.Steps(max), 2n+b0), 0n, n, Ss.Go.run(n, go, ws, Ss.Here.state(h), gs), bound.wide(Gc.Steps(max), b0), join.roomy(names, y0, max, st, ps, gs, b, pays, hp, cs, q, run, t, p, v, fr, cut, path, k, real, o, now, rest, asks, linked, fine, in, same, b0, l4, l8, go, ws, h, join.room(h, e), n, runs, mr))

# LEMMA: Join.law of steps.bend for the main of the layout y0
def join(+names: B.Names, +y0: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: R.Funs(), +b: Nat, +pays: Py.Pays, +hp: Mm.Pays.fine(pays), +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +t: Ro.Talk, +p: St.Place, +v: Fl.Val, +fr: Fl.Frame, h1: St.Held, +rest: List<&2, St.Row>, +asks: Ch.Asks(y0, pays, b, gs), +linked: Jd.Fun.linked(Ss.Fix{Sl2.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, b, pays, Sl2.Slots.of(y0), gs), +fine: Ss.Fix.fine(Ss.Fix{Sl2.Layout.role(y0), Gc.Lim.none{}, max, st, ps}), +in: Mr.Slots.fine(Ss.Fix{Sl2.Layout.role(y0), Gc.Lim.none{}, max, st, ps}, Sl2.Slots.of(y0)), +same: Mr.Same(run, q), +b0: Nat, +l4: Gc.Le(4n+Sl2.Slots.most(Sl2.Slots.of(y0)), b0), +l8: Gc.Le(8n+max, b0), +go: Ss.Go, +ws: T.Mem(), +h: Ss.Here, +n: Nat,
  runs: St.Main.runs(Ch.Of(y0, max, st, ps, gs, b, cs, q), run, p, St.Now.give{v}, Con{St.Row{fr, Some{h1}}, rest}, t, go, ws, h), mr: Th.Mines.right(run, St.Rows.mines(Con{St.Row{fr, Some{h1}}, rest}))) ->
  Sb.Main.next(names, Ch.Of(y0, max, st, ps, gs, b, cs, q), run, t, Sb.Runs.far(p, St.Now.give{v}, Con{St.Row{fr, Some{h1}}, rest}), Nat.add(Gc.Steps(max), 2n+b0), n, Ss.Go.run(n, go, ws, Ss.Here.state(h), gs)):
  match h1 runs mr:
    case St.Held{+cut, +path, +k, +real, Th.Mine{+o, +now}} +runs mr:
      join.if(Join.short(h), names, y0, max, st, ps, gs, b, pays, hp, cs, q, run, t, p, v, fr, cut, path, k, real, o, now, rest, asks, linked, fine, in, same, b0, l4, l8, go, ws, h, n, {==}, runs, mr)
