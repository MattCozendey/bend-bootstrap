# rt_fields.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_own_sim_spec.bend as SsQTz
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/rt_fields.bend as MeTz
import ../../../../../Compiler/Select/proofs/rt_fields.bend as Me9
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ./told_own_heap.bend as OwTz
import ./told_own_sim_heap.bend as ShQTz
import ../../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../../Compiler/Flow/spec.bend as Fs
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../../Shared/proofs/nums.bend as Nu
import ../../../../../Compiler/Select/proofs/rt_kit.bend as Rk
import ../../../../../Compiler/Select/proofs/rt_links.bend as Rl
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/proofs/own/sim_heap.bend as ShQ
import ../../../../../Compiler/Select/proofs/own/rt_kit.bend as RkQ
import ../../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../../Book/impl.bend as Bk
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/own/sim_val.bend as SvQ
import ../../../../../Compiler/Flow/proofs/view.bend as Fv
import ../../../../../Compiler/Select/proofs/rt_split.bend as Rs
import ./told_own_rt_links.bend as RlQTz
import ../../../../../Compiler/Select/proofs/own/rt_links.bend as RlQ
import ../../../../../Compiler/Runtime/proofs/gc_layout.bend as Y
import ../../../../../Compiler/Select/proofs/own/rt_split.bend as RsQ
import ./told_own_rt_split.bend as RsQTz
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../../../../../Compiler/Select/proofs/sim_node.bend as Nd
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_good.bend as Sg
import ../../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ./told_own_sim_node.bend as NdQTz
import ../../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../../Compiler/Select/proofs/sim_flat.bend as Sf
import ../../../../../Compiler/Select/proofs/sim_seen.bend as Sk
import ../../../../../Shared/shared.bend as Sd

def Filled(+own9: Ow.Own, +x: Ss.Fix, h: Ss.Here, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val) -> Data:
  match h:
    case Ss.Here{+m0, +r, +g, +new, +old}:
      Gc.And(SsQTz.Here.live(own9, x, Ss.Here{m, Hp.Regs.at(r, e), g, new, old}), Gc.And(Ow.Keeps(own9, m0, new, old, m, new, old), Ow.Holds.list(own9, Re.Val.tree(vs, True{}), m, new, old, Gc.Regs.hp(r))))

def Fill(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +u: Fl.Val, +v: Nt.Wd) -> Data:
  +a = Nat.add(Fl.Val.length(vs), Me9.Here.hp(h))
  +n = Nt.Mem.put([v], m, a)
  Gc.And({Nt.State.store(SsQ.Here.state(own9, Me9.At(h, m, e)), a, v) == Some{SsQ.Here.state(own9, Me9.At(h, n, e))} : Maybe<&2, Nt.State>}, Gc.And(Filled(own9, x, h, n, e, Fl.Val.snoc(vs, u)), MeTz.Same(own9, h, m, n)))

def fill.at(+own9: Ow.Own, +y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live1: OwTz.Live(own9, y, q, max, r, g, new, old), +room: Gc.Regs.room(r, Nu.n16()),
  +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +u: Fl.Val, +v: Nt.Wd, +hv: Ow.Holds(own9, Re.Tree.of(u), m, new, old, v),
  +live: OwTz.Live(own9, y, q, max, Hp.Regs.at(r, e), g, new, old), +flats: Ow.Flats(own9, m, max), +keeps: Ow.Keeps(own9, m0, new, old, m, new, old), +hl: Ow.Holds.list(own9, Re.Val.tree(vs, True{}), m, new, old, Gc.Regs.hp(r))) -> Fill(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m0, r, g, new, old}, m, e, vs, u, v):
  +l = Fl.Val.length(vs)
  +hp = Gc.Regs.hp(r)
  +a = Nat.add(l, hp)
  +r1 = Hp.Regs.at(r, e)
  +n = Nt.Mem.put([v], m, a)
  +xs = Re.Val.tree(vs, True{})
  +most = {Me9.place.le(l, hp, Hp.Regs.lim(r), Rt.Layout.spare(y), few, Me9.room.of(r, room)) : Gc.Le(1n+a, Hp.Regs.most(y, r))}
  +top = L.snd(Gc.Le(4n, Ow.Top(g)), Gc.Le(Hp.Regs.most(y, r1), Ow.Top(g)), OwTz.top.of(own9, y, layout, q, max, r1, g, new, old, live))
  +low = K.le.trans(1n+a, Hp.Regs.most(y, r), Ow.Top(g), most, (%Rl.at.most(y, r, e) : Gc.Le(_, Ow.Top(g)); top))
  +pt = OwTz.put(own9, y, layout, q, max, r, g, new, old, live1, m, [v], a, L.le.up(l, hp), most)
  +low4 = L.fst(Gc.Le(4n, a), Ow.Keeps(own9, m, new, old, n, new, old), pt)
  +own = L.snd(Gc.Le(4n, a), Ow.Keeps(own9, m, new, old, n, new, old), pt)
  +same = M.put.low([v], Gc.Tree.count(xs), m, a, hp, (%Equal.sym(Nat, Gc.Tree.count(xs), l, Me9.tree.count(vs, good)) : Gc.Le(Nat.add(_, hp), a); K.le.refl(a)))
  (OwTz.store(own9, y, q, max, m, r1, g, new, old, live, a, v, M.lt.of(a, Ow.Top(g), low), Rk.not.flat(a, low4)),
    ((ShQTz.live.in(own9, y, q, max, st, ps, n, r1, g, new, old, live, Ow.flats.next(own9, m, new, old, n, new, old, max, own, flats, Ah.flats.put([v], m, a, max, low4, Ow.flats.arr(own9, m, max, flats)))), (Ow.keeps.trans(own9, m0, new, old, m, new, old, n, new, old, keeps, own),
      MeTz.list.snoc(own9, vs, u, n, new, old, hp, good, Ow.keep.list(own9, xs, m, new, old, n, new, old, own, hp, same, hl),
        (%Equal.sym(Nt.Wd, Nt.Mem.get(n, a), v, M.get.same(m, a, v)) : Ow.Holds(own9, Re.Tree.of(u), n, new, old, _); Ow.keep(own9, Re.Tree.of(u), m, new, old, n, new, old, own, v, hv))))), own))

def fill(+own9: Ow.Own, x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n16()), +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +u: Fl.Val, +v: Nt.Wd,
  +hv: SsQ.Here.holds(own9, Me9.At(h, m, e), Re.Tree.of(u), v), fl: Filled(own9, x, h, m, e, vs)) -> Fill(own9, x, h, m, e, vs, u, v):
  match x fine h fl:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m0, +r, +g, +new, +old} Tuple{+live, Tuple{+keeps, hl}}:
      fill.at(own9, y, layout, q, max, st, ps, m0, r, g, new, old, ShQTz.live.out(own9, y, q, max, st, ps, m0, r, g, new, old, live0), room, m, e, vs, good, few, u, v, hv,
        ShQTz.live.out(own9, y, q, max, st, ps, m, Hp.Regs.at(r, e), g, new, old, live), ShQTz.live.flats(own9, y, q, max, st, ps, m, Hp.Regs.at(r, e), g, new, old, live), keeps, hl)

def Pack.says(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, c: Maybe<&2, Fl.Val>, +m: List<&2, Nt.Wd>, +e: Nat) -> Data:
  match c:
    case Some{+vs}:
      Gc.And(Filled(own9, x, h, m, e, vs), Gc.And(Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), Gc.Le(Fl.Val.length(vs), 15n)))
    case None{}:
      Filled(own9, x, h, m, e, Fl.Val.nil{})

def Over(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +k: Ss.Here) -> Data:
  Gc.And(SsQTz.Here.live(own9, x, k), Gc.And(Ss.Here.room(k, Nu.n16()), Gc.And(SsQ.Here.after(own9, 0n, h, k), {Me9.Here.hp(k) == Me9.Here.hp(h) : Nat})))

def over.refl(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, live: SsQTz.Here.live(own9, x, h), room: Ss.Here.room(h, Nu.n16())) -> Over(own9, x, h, h):
  (live, (room, (ShQ.after.refl(own9, h), {==})))

def Pack.at(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +k: List<&2, Word(8n)>, +c: Maybe<&2, Fl.Val>, +r: Nt.Res, +i: Ss.Here) -> Data:
  Hp.Ex(List<&2, Nt.Wd>, m => Hp.Ex(Nat, e => Gc.And({r == Nt.Res.ret{Me9.Pack.of(c, k, Me9.Here.hp(h)), SsQ.Here.state(own9, Me9.At(i, m, e))} : Nt.Res}, Pack.says(own9, x, i, c, m, e))))

def Packed(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +k: List<&2, Word(8n)>, +c: Maybe<&2, Fl.Val>, +b: Nat, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(b, n, r), Hp.Ex(Ss.Here, i => Gc.And(Over(own9, x, h, i), Pack.at(own9, x, h, k, c, r, i))))

def packed.over(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +i: Ss.Here, over: Over(own9, x, h, i), +k: List<&2, Word(8n)>, +c: Maybe<&2, Fl.Val>, +b: Nat, +n: Nat, +r: Nt.Res, g: Packed(own9, x, i, k, c, b, n, r)) -> Packed(own9, x, h, k, c, b, n, r):
  match over g:
    case _ Inl{m}:
      Inl{m}
    case Tuple{_, Tuple{_, Tuple{a1, e0}}} Inr{Tuple{+j, Tuple{Tuple{live, Tuple{room, Tuple{a2, e2}}}, Tuple{+m, Tuple{+e, Tuple{er, says}}}}}}:
      +e1 = {e0 : {Me9.Here.hp(i) == Me9.Here.hp(h) : Nat}}
      Inr{(j, ((live, (room, (RkQ.after.join(own9, 0n, 0n, h, i, j, a1, a2), Equal.trans(Nat, Me9.Here.hp(j), Me9.Here.hp(i), Me9.Here.hp(h), e2, e1)))),
        (m, (e, ((%e1 : {r == Nt.Res.ret{Me9.Pack.of(c, k, _), SsQ.Here.state(own9, Me9.At(j, m, e))} : Nt.Res}; er), says)))))}

def packed.step(+own9: Ow.Own, -x: Ss.Fix, -h: Ss.Here, -k: List<&2, Word(8n)>, -c: Maybe<&2, Fl.Val>, -b: Nat, -n: Nat, +r: Nt.Res, +q: Nt.Res, +e: {r == q : Nt.Res}, g: Packed(own9, x, h, k, c, b, n, q)) -> Packed(own9, x, h, k, c, 1n+b, 1n+n, r):
  match g:
    case Inl{(m, lt)}:
      Inl{(Equal.trans(Nt.Res, r, q, Nt.Res.more{}, e, m), lt)}
    case Inr{(+i, (over, (+m, (+e1, (g1, s)))))}:
      Inr{(i, (over, (m, (e1, (Equal.trans(Nt.Res, r, q, Nt.Res.ret{Me9.Pack.of(c, k, Me9.Here.hp(h)), SsQ.Here.state(own9, Me9.At(i, m, e1))}, e, g1), s)))))}

def packed.eq(+own9: Ow.Own, -x: Ss.Fix, -h: Ss.Here, -k: List<&2, Word(8n)>, -c: Maybe<&2, Fl.Val>, -b: Nat, -n: Nat, -r: Nt.Res, -q: Nt.Res, e: {r == q : Nt.Res}, g: Packed(own9, x, h, k, c, b, n, q)) -> Packed(own9, x, h, k, c, b, n, r):
  %Equal.sym(Nt.Res, r, q, e) : Packed(own9, x, h, k, c, b, n, _)
  g

def packed.more(+own9: Ow.Own, -x: Ss.Fix, -h: Ss.Here, -k: List<&2, Word(8n)>, -c: Maybe<&2, Fl.Val>, +a: Nat, +b: Nat, +le: Gc.Le(a, b), +n: Nat, -r: Nt.Res, g: Packed(own9, x, h, k, c, a, n, r)) -> Packed(own9, x, h, k, c, b, n, r):
  match g:
    case Inl{(m, lt)}:
      Inl{(m, K.lt.le.lt(n, a, b, lt, le))}
    case Inr{o}:
      Inr{o}

def filled.none(+own9: Ow.Own, -x: Ss.Fix, h: Ss.Here, -m: List<&2, Nt.Wd>, -e: Nat, -vs: Fl.Val, f: Filled(own9, x, h, m, e, vs)) -> Filled(own9, x, h, m, e, Fl.Val.nil{}):
  match h f:
    case Ss.Here{_, _, _, _, _} Tuple{a, Tuple{b, _}}:
      (a, (b, Unit{}))

def place.fits(+own9: Ow.Own, x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n16())) -> {Nt.Nat.fits8(Me9.Here.hp(h)) == True{} : Bool}:
  match x fine h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m0, +r, +g, +new, +old}:
      +live = ShQTz.live.out(own9, y, q, max, st, ps, m0, r, g, new, old, live0)
      +end = Ow.Top(g)
      +top = L.snd(Gc.Le(4n, end), Gc.Le(Hp.Regs.most(y, r), end), OwTz.top.of(own9, y, layout, q, max, r, g, new, old, live))
      Ft.eight(Gc.Regs.hp(r), end, Ow.cap.of(g, end, OwTz.engine(own9, y, q, max, r, g, new, old, live), Ow.pages(g)),
        K.le.trans(1n+Gc.Regs.hp(r), Hp.Regs.most(y, r), end, Me9.place.le(0n, Gc.Regs.hp(r), Hp.Regs.lim(r), Rt.Layout.spare(y), {==}, Me9.room.of(r, room)), top))

def num.fits(+own9: Ow.Own, x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n16()), +l: Nat, +few: Gc.Le(1n+l, 15n)) -> {Nt.Nat.fits(Nat.add(l, Me9.Here.hp(h))) == True{} : Bool}:
  match x fine h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m0, +r, +g, +new, +old}:
      +live = ShQTz.live.out(own9, y, q, max, st, ps, m0, r, g, new, old, live0)
      +end = Ow.Top(g)
      +a = Nat.add(l, Gc.Regs.hp(r))
      +top = L.snd(Gc.Le(4n, end), Gc.Le(Hp.Regs.most(y, r), end), OwTz.top.of(own9, y, layout, q, max, r, g, new, old, live))
      Ft.below(a, end, Ow.cap.of(g, end, OwTz.engine(own9, y, q, max, r, g, new, old, live), Ow.pages(g)),
        K.le.trans(a, 1n+a, end, K.le.succ(a, a, K.le.refl(a)), K.le.trans(1n+a, Hp.Regs.most(y, r), end, Me9.place.le(l, Gc.Regs.hp(r), Hp.Regs.lim(r), Rt.Layout.spare(y), few, Me9.room.of(r, room)), top)))

def round.none(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n16()), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +t: Nt.Wd, +v: Nt.Wd,
  +way: {MeTz.Fields(own9, x, 0n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)) == MeTz.Runs(own9, x, 0n, Me9.Fields.take(), Me9.Args(t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, e)) : Nt.Res}, +ld: {Nt.State.exp(SsQ.Here.state(own9, Me9.At(h, m, e)), Nt.Exp.load{Rt.L(0n), 0n}, Me9.Args(t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}))) == Some{v} : Maybe<&2, Nt.Wd>},
  +st: {Nt.State.store(SsQ.Here.state(own9, Me9.At(h, m, e)), Nat.add(Fl.Val.length(vs), Me9.Here.hp(h)), v) == Some{SsQ.Here.state(own9, Me9.At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Here.hp(h))), e))} : Maybe<&2, Nt.State>}) -> {MeTz.Fields(own9, x, 0n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)) == Nt.Res.more{} : Nt.Res}:
  Equal.trans(Nt.Res, MeTz.Fields(own9, x, 0n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)), MeTz.Runs(own9, x, 0n, Me9.Fields.take(), Me9.Args(t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, e)), Nt.Res.more{}, way,
    MeTz.take.run(own9, x, 0n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e), v, Me9.At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Here.hp(h))), e), ld, num.fits(own9, x, fine, h, live0, room, Fl.Val.length(vs), few), st))

def round.run(+own9: Ow.Own, +p: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n16()), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +u: Fl.Val, +t: Nt.Wd, +v: Nt.Wd,
  +way: {MeTz.Fields(own9, x, 1n+p, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)) == MeTz.Runs(own9, x, 1n+p, Me9.Fields.take(), Me9.Args(t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, e)) : Nt.Res}, +ld: {Nt.State.exp(SsQ.Here.state(own9, Me9.At(h, m, e)), Nt.Exp.load{Rt.L(0n), 0n}, Me9.Args(t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}))) == Some{v} : Maybe<&2, Nt.Wd>},
  +st: {Nt.State.store(SsQ.Here.state(own9, Me9.At(h, m, e)), Nat.add(Fl.Val.length(vs), Me9.Here.hp(h)), v) == Some{SsQ.Here.state(own9, Me9.At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Here.hp(h))), e))} : Maybe<&2, Nt.State>}, +t2: Nt.Wd, +ht: {Nt.Test.run(Nt.Test.data{}, v, Nt.Wd.none{}) == Some{Fl.Val.is_data(u)} : Maybe<&2, Bool>},
  +ld2: {Nt.State.exp(SsQ.Here.state(own9, Me9.At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Here.hp(h))), e)), Nt.Exp.load{Rt.L(0n), 1n}, [t, Nt.Wd.adr{Me9.Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Me9.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, v]) == Some{t2} : Maybe<&2, Nt.Wd>}) -> {MeTz.Fields(own9, x, 1n+p, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)) == MeTz.Fields(own9, x, p, t2, Me9.Here.hp(h), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), Me9.At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Here.hp(h))), e)) : Nt.Res}:
  +l = Fl.Val.length(vs)
  +d = Fl.Val.is_data.go(vs, True{})
  +c2 = Me9.At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Here.hp(h))), e)
  %Equal.sym(Nat, Fl.Val.length(Fl.Val.snoc(vs, u)), 1n+l, Me9.snoc.length(vs, u, good)) : {MeTz.Fields(own9, x, 1n+p, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)) == MeTz.Fields(own9, x, p, t2, Me9.Here.hp(h), _, k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), c2) : Nt.Res}
  %Equal.sym(Bool, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), Bool.and(d, Fl.Val.is_data(u)), Me9.snoc.data(vs, u, good)) : {MeTz.Fields(own9, x, 1n+p, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)) == MeTz.Fields(own9, x, p, t2, Me9.Here.hp(h), 1n+l, k, _, c2) : Nt.Res}
  Equal.trans(Nt.Res, MeTz.Fields(own9, x, 1n+p, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)), MeTz.Runs(own9, x, 1n+p, Me9.Fields.take(), Me9.Args(t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, e)), MeTz.Fields(own9, x, p, t2, Me9.Here.hp(h), 1n+l, k, Bool.and(d, Fl.Val.is_data(u)), c2), way,
    Equal.trans(Nt.Res, MeTz.Runs(own9, x, 1n+p, Me9.Fields.take(), Me9.Args(t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, e)), MeTz.Runs(own9, x, 1n+p, Me9.Fields.jump(), [t, Nt.Wd.adr{Me9.Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Me9.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, v], c2), MeTz.Fields(own9, x, p, t2, Me9.Here.hp(h), 1n+l, k, Bool.and(d, Fl.Val.is_data(u)), c2),
      MeTz.take.run(own9, x, 1n+p, t, Me9.Here.hp(h), l, k, d, Me9.At(h, m, e), v, c2, ld, num.fits(own9, x, fine, h, live0, room, l, few), st),
      MeTz.jump.run(own9, x, p, t, Me9.Here.hp(h), l, k, d, c2, v, t2, Fl.Val.is_data(u), few, ld2, ht)))

def round.go(+own9: Ow.Own, n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n16()), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +u: Fl.Val, +t: Nt.Wd, +v: Nt.Wd,
  +ld: {Nt.State.exp(SsQ.Here.state(own9, Me9.At(h, m, e)), Nt.Exp.load{Rt.L(0n), 0n}, Me9.Args(t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}))) == Some{v} : Maybe<&2, Nt.Wd>},
  +st: {Nt.State.store(SsQ.Here.state(own9, Me9.At(h, m, e)), Nat.add(Fl.Val.length(vs), Me9.Here.hp(h)), v) == Some{SsQ.Here.state(own9, Me9.At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Here.hp(h))), e))} : Maybe<&2, Nt.State>}, +t2: Nt.Wd, +ht: {Nt.Test.run(Nt.Test.data{}, v, Nt.Wd.none{}) == Some{Fl.Val.is_data(u)} : Maybe<&2, Bool>},
  +ld2: {Nt.State.exp(SsQ.Here.state(own9, Me9.At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Here.hp(h))), e)), Nt.Exp.load{Rt.L(0n), 1n}, [t, Nt.Wd.adr{Me9.Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Me9.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, v]) == Some{t2} : Maybe<&2, Nt.Wd>}, +b: Nat, -c: Maybe<&2, Fl.Val>, way: {MeTz.Fields(own9, x, n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)) == MeTz.Runs(own9, x, n, Me9.Fields.take(), Me9.Args(t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, e)) : Nt.Res},
  ih: @+p: Nat -> Packed(own9, x, h, k, c, b, p, MeTz.Fields(own9, x, p, t2, Me9.Here.hp(h), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), Me9.At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Here.hp(h))), e)))) -> Packed(own9, x, h, k, c, 1n+b, n, MeTz.Fields(own9, x, n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e))):
  match n way:
    case 0n w0:
      Inl{(round.none(own9, x, fine, h, live0, room, k, m, e, vs, few, t, v, w0, ld, st), {==})}
    case 1n+(+p) w1:
      packed.step(own9, x, h, k, c, b, p, MeTz.Fields(own9, x, 1n+p, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)), MeTz.Fields(own9, x, p, t2, Me9.Here.hp(h), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), Me9.At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Here.hp(h))), e)), round.run(own9, p, x, fine, h, live0, room, k, m, e, vs, good, few, u, t, v, w1, ld, st, t2, ht, ld2), ih(p))

def made.fill(+own9: Ow.Own, +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n16()), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +u: Fl.Val, +rest: Fl.Val, +tu: Ss.T(Fl.Val.is_term(u)), +gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +lo: Nat, +hi: Nat, +low: Gc.Le(Nat.add(Nu.n16(), Me9.Here.hp(h)), lo), +up: Gc.Le(hi, Me9.End(h)), +b: Nat, -c: Maybe<&2, Fl.Val>,
  +d: Bool, +j: Nat, +wa: Nt.Wd, +wb: Nt.Wd, +w: {Hp.Mem.words(2n, m, j) == [wa, wb] : List<&2, Nt.Wd>}, +range: Gc.And(Gc.Le(lo, j), Gc.Le(2n+j, hi)), +ha: SsQ.Here.holds(own9, Me9.At(h, m, e), Re.Tree.of(u), wa), +more: MeTz.LinksAt(own9, h, Fl.Val.chain(rest), wb, m, lo, hi), +fi: Fill(own9, x, h, m, e, vs, u, wa),
  ih: @+p: Nat -> @+m2: List<&2, Nt.Wd> -> @+t2: Nt.Wd -> MeTz.LinksAt(own9, h, Fl.Val.chain(rest), t2, m2, lo, hi) -> Filled(own9, x, h, m2, e, Fl.Val.snoc(vs, u)) -> Packed(own9, x, h, k, c, b, p, MeTz.Fields(own9, x, p, t2, Me9.Here.hp(h), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), Me9.At(h, m2, e)))) -> Packed(own9, x, h, k, c, 1n+b, n, MeTz.Fields(own9, x, n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, j, True{}}, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e))):
  (st, (fl2, same)) = fi
  +t = {Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, j, True{}} : Nt.Wd}
  +a = Nat.add(Fl.Val.length(vs), Me9.Here.hp(h))
  +free = Me9.below.le(Fl.Val.length(vs), Me9.Here.hp(h), lo, few, low)
  +top = K.le.trans(2n+j, hi, Me9.End(h), L.snd(Gc.Le(lo, j), Gc.Le(2n+j, hi), range), up)
  +w2 = Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(2n, Nt.Mem.put([wa], m, Nat.add(Fl.Val.length(vs), Me9.Here.hp(h))), j), Hp.Mem.words(2n, m, j), [wa, wb], Rl.far.words([wa], m, a, lo, hi, j, Inr{free}, L.fst(Gc.Le(lo, j), Gc.Le(2n+j, hi), range), L.snd(Gc.Le(lo, j), Gc.Le(2n+j, hi), range)), w)
  +more2 = MeTz.links.next(own9, h, Fl.Val.chain(rest), wb, m, lo, hi, [wa], a, free, same, more)
  round.go(own9, n, x, fine, h, live0, room, k, m, e, vs, good, few, u, t, wa, MeTz.pair.first(own9, h, m, e, d, j, wa, wb, [Nt.Wd.adr{Me9.Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Me9.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}], w, top), st, wb, Me9.data.word(u, wa, tu, gu, SvQ.tree.word(own9, Re.Tree.of(u), Me9.At(h, m, e), wa, Sp.tree.value(u), ha)),
    MeTz.pair.second(own9, h, Nt.Mem.put([wa], m, Nat.add(Fl.Val.length(vs), Me9.Here.hp(h))), e, d, j, wa, wb, [Nt.Wd.adr{Me9.Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Me9.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, wa], w2, top), b, c, MeTz.fields.one(own9, x, n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e), {==}, M.ne.lt(Fl.Val.length(vs), 15n, few), {==}), +p => ih(p, Nt.Mem.put([wa], m, Nat.add(Fl.Val.length(vs), Me9.Here.hp(h))), wb, more2, fl2))

def made.step(+own9: Ow.Own, +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n16()), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +fl: Filled(own9, x, h, m, e, vs), +u: Fl.Val, +rest: Fl.Val, +tu: Ss.T(Fl.Val.is_term(u)), +gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +lo: Nat, +hi: Nat, +low: Gc.Le(Nat.add(Nu.n16(), Me9.Here.hp(h)), lo), +up: Gc.Le(hi, Me9.End(h)), +b: Nat, -c: Maybe<&2, Fl.Val>, +t: Nt.Wd,
  +o: MeTz.Open(own9, h, u, Fl.Val.chain(rest), t, m, e, lo, hi), ih: @+p: Nat -> @+m2: List<&2, Nt.Wd> -> @+t2: Nt.Wd -> MeTz.LinksAt(own9, h, Fl.Val.chain(rest), t2, m2, lo, hi) -> Filled(own9, x, h, m2, e, Fl.Val.snoc(vs, u)) -> Packed(own9, x, h, k, c, b, p, MeTz.Fields(own9, x, p, t2, Me9.Here.hp(h), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), Me9.At(h, m2, e)))) -> Packed(own9, x, h, k, c, 1n+b, n, MeTz.Fields(own9, x, n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e))):
  (d, (j, (wa, (wb, (et, (w, (range, (ha, more)))))))) = o
  %Equal.sym(Nt.Wd, t, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, j, True{}}, et) : Packed(own9, x, h, k, c, 1n+b, n, MeTz.Fields(own9, x, n, _, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)))
  made.fill(own9, n, x, fine, h, live0, room, k, m, e, vs, good, few, u, rest, tu, gu, lo, hi, low, up, b, c, d, j, wa, wb, w, range, ha, more, fill(own9, x, fine, h, live0, room, m, e, vs, good, few, u, wa, ha, fl), ih)

def end.run(+own9: Ow.Own, +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n16()), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(own9, x, h, m, e, vs), +some: Gc.Le(Fl.Val.length(vs), 15n), +b: Nat, +t: Nt.Wd, h1: {Nt.Test.run(Nt.Test.lab{Me9.Unit.name()}, t, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}) ->
  Packed(own9, x, h, k, Me9.Total(vs, Some{Fl.Val.nil{}}), b, n, MeTz.Fields(own9, x, n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e))):
  %Equal.sym(Maybe<&2, Fl.Val>, Me9.Total(vs, Some{Fl.Val.nil{}}), Some{vs}, Me9.total.last(vs, good)) : Packed(own9, x, h, k, _, b, n, MeTz.Fields(own9, x, n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)))
  Inr{(h, (over.refl(own9, x, h, live0, room), (m, (e, (MeTz.fields.last(own9, x, n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e), some, place.fits(own9, x, fine, h, live0, room), h1), (fl, (good, some)))))))}

def odd.packed(+own9: Ow.Own, +n: Nat, +x: Ss.Fix, +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n16()), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +fl: Filled(own9, x, h, m, e, vs), +b: Nat, +r: Nt.Res, eq: {r == Nt.Res.ret{Nt.Wd.odd{k}, SsQ.Here.state(own9, Me9.At(h, m, e))} : Nt.Res}) -> Packed(own9, x, h, k, None{}, b, n, r):
  Inr{(h, (over.refl(own9, x, h, live0, room), (m, (e, (eq, filled.none(own9, x, h, m, e, vs, fl))))))}

def made.full(+own9: Ow.Own, +n: Nat, +x: Ss.Fix, +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n16()), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +fl: Filled(own9, x, h, m, e, vs), +u: Fl.Val, +rest: Fl.Val, +lo: Nat, +hi: Nat, +b: Nat, +t: Nt.Wd, +sum: {Nat.add(Fl.Val.length(vs), 0n) == 15n : Nat}, +o: MeTz.Open(own9, h, u, Fl.Val.chain(rest), t, m, e, lo, hi)) ->
  Packed(own9, x, h, k, None{}, b, n, MeTz.Fields(own9, x, n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e))):
  (d, (j, (wa, (wb, (et, _))))) = o
  %Equal.sym(Nt.Wd, t, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, j, True{}}, et) : Packed(own9, x, h, k, None{}, b, n, MeTz.Fields(own9, x, n, _, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)))
  odd.packed(own9, n, x, h, live0, room, k, m, e, vs, fl, b, MeTz.Fields(own9, x, n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, j, True{}}, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)), MeTz.fields.full(own9, x, n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, j, True{}}, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e), {==}, Me9.full.of(Fl.Val.length(vs), sum)))

def made.run.go(+own9: Ow.Own, p: Nat, rest: Fl.Val, +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n16()), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(own9, x, h, m, e, vs), +sum: {Nat.add(Fl.Val.length(vs), p) == 15n : Nat}, +gr: Ss.T(Re.Val.is_good(rest, Re.Place.fields{})), +lo: Nat, +hi: Nat, +low: Gc.Le(Nat.add(Nu.n16(), Me9.Here.hp(h)), lo), +up: Gc.Le(hi, Me9.End(h)), +t: Nt.Wd, +ln: MeTz.LinksAt(own9, h, Fl.Val.chain(rest), t, m, lo, hi)) ->
  Packed(own9, x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(rest), p), rest)), p, n, MeTz.Fields(own9, x, n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e))):
  match p:
    case 0n:
      Fv.val.list_elim(rest, z => Re.Val.is_good(z, Re.Place.fields{}),
        z => @+ln0: MeTz.LinksAt(own9, h, Fl.Val.chain(z), t, m, lo, hi) -> Packed(own9, x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(z), 0n), z)), 0n, n, MeTz.Fields(own9, x, n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e))),
        gr, {==},
        _ => ln0 => (+et = MeTz.chain.none(own9, h, t, m, lo, hi, ln0); end.run(own9, n, x, fine, h, live0, room, k, m, e, vs, good, fl, Me9.all.of(Fl.Val.length(vs), 0n, sum), 0n, t, (%Equal.sym(Nt.Wd, t, Nt.Wd.lab{Me9.Unit.name()}, et) : {Nt.Test.run(Nt.Test.lab{Me9.Unit.name()}, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}; {==}))),
        u => r2 => _ => ln0 => made.full(own9, n, x, h, live0, room, k, m, e, vs, fl, u, r2, lo, hi, 0n, t, sum, MeTz.links.open(own9, h, u, Fl.Val.chain(r2), t, m, e, lo, hi, ln0)))(ln)
    case 1n+(+p2):
      Fv.val.list_elim(rest, z => Re.Val.is_good(z, Re.Place.fields{}),
        z => @+ln0: MeTz.LinksAt(own9, h, Fl.Val.chain(z), t, m, lo, hi) -> Packed(own9, x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(z), 1n+p2), z)), 1n+p2, n, MeTz.Fields(own9, x, n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e))),
        gr, {==},
        _ => ln0 => (+et = MeTz.chain.none(own9, h, t, m, lo, hi, ln0);
          %Equal.sym(Bool, Nat.is_le(0n, 1n+p2), True{}, K.le.of_zero(1n+p2)) : Packed(own9, x, h, k, Me9.Total(vs, Fl.Fields.ctor(_, Fl.Val.nil{})), 1n+p2, n, MeTz.Fields(own9, x, n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)));
          end.run(own9, n, x, fine, h, live0, room, k, m, e, vs, good, fl, Me9.all.of(Fl.Val.length(vs), 1n+p2, sum), 1n+p2, t, (%Equal.sym(Nt.Wd, t, Nt.Wd.lab{Me9.Unit.name()}, et) : {Nt.Test.run(Nt.Test.lab{Me9.Unit.name()}, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}; {==}))),
        u => r2 => gr0 => ln0 => (+ok = Nat.is_le(Fl.Val.length(r2), p2);
          %Me9.total.next(ok, vs, u, r2, good) : Packed(own9, x, h, k, _, 1n+p2, n, MeTz.Fields(own9, x, n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)));
          +one = K.and.i(Fl.Val.is_term(u) && Re.Val.is_good(u, Re.Place.value{}), True{}, K.and.i(Fl.Val.is_term(u), Re.Val.is_good(u, Re.Place.value{}), Rk.field.term(u, r2, gr0), Rk.field.good(u, r2, gr0)), {==});
          made.step(own9, n, x, fine, h, live0, room, k, m, e, vs, good, Me9.few.of(Fl.Val.length(vs), p2, sum), fl, u, r2, Rk.field.term(u, r2, gr0), Rk.field.good(u, r2, gr0), lo, hi, low, up, p2, Me9.Total(Fl.Val.snoc(vs, u), Fl.Fields.ctor(ok, r2)), t, MeTz.links.open(own9, h, u, Fl.Val.chain(r2), t, m, e, lo, hi, ln0),
            +q => +m2 => +t2 => +ln2 => +fl2 => made.run.go(own9, p2, r2, q, x, fine, h, live0, room, k, m2, e, Fl.Val.snoc(vs, u), Me9.snoc.good(vs, u, good, one), fl2, Me9.sum.next(vs, u, good, p2, sum), Rk.field.rest(u, r2, gr0), lo, hi, low, up, t2, ln2))))(ln)

def made.run(+own9: Ow.Own, rest: Fl.Val, p: Nat, +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n16()), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(own9, x, h, m, e, vs), +sum: {Nat.add(Fl.Val.length(vs), p) == 15n : Nat}, +gr: Ss.T(Re.Val.is_good(rest, Re.Place.fields{})), +lo: Nat, +hi: Nat, +low: Gc.Le(Nat.add(Nu.n16(), Me9.Here.hp(h)), lo), +up: Gc.Le(hi, Me9.End(h)), +t: Nt.Wd, +ln: MeTz.LinksAt(own9, h, Fl.Val.chain(rest), t, m, lo, hi)) ->
  Packed(own9, x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(rest), p), rest)), p, n, MeTz.Fields(own9, x, n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e))):
  made.run.go(own9, p, rest, n, x, fine, h, live0, room, k, m, e, vs, good, fl, sum, gr, lo, hi, low, up, t, ln)

def Gone(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +vs: Fl.Val, +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +b: Nat, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(b, n, r), Hp.Ex(Nt.Wd, t => Hp.Ex(List<&2, Nt.Wd>, m2 => Hp.Ex(Nat, e2 => Gc.And({r == Nt.Res.ret{t, SsQ.Here.state(own9, Me9.At(h, m2, e2))} : Nt.Res},
    Gc.And(Filled(own9, x, h, m2, e2, vs), Gc.And(MeTz.LinksAt(own9, h, Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k2}, Fl.Val.chain(vs2)}, t, m2, Me9.Here.top(h), e2), Gc.Le(e2, Me9.End(h)))))))))

def Linked.gone(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +vs: Fl.Val, +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +c: Ss.Here, +t: Nt.Wd) -> Data:
  Hp.Ex(List<&2, Nt.Wd>, m2 => Hp.Ex(Nat, e2 => Gc.And({SsQ.Here.state(own9, c) == SsQ.Here.state(own9, Me9.At(h, m2, e2)) : Nt.State},
    Gc.And(Filled(own9, x, h, m2, e2, vs), Gc.And(MeTz.LinksAt(own9, h, Rs.Paired(k2, vs2), t, m2, Me9.Here.top(h), e2), Gc.Le(e2, Me9.End(h)))))))

def gone.linked(+own9: Ow.Own, x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n16()), +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(Fl.Val.length(vs), 15n), +fl: Filled(own9, x, h, m, Me9.Here.top(h), vs), +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +need: Nat, c: Ss.Here, +t: Nt.Wd,
  ln: RlQTz.Linked(own9, x, need, Me9.At(h, m, Me9.Here.top(h)), c, Rs.Paired(k2, vs2), t)) -> Linked.gone(own9, x, h, vs, k2, vs2, c, t):
  match x fine h fl c ln:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m0, +r, +g, +new, +old} Tuple{_, Tuple{+keeps0, +hl}} Ss.Here{+mc, +rc, +gc, +nc, +oc} Tuple{+lc, Tuple{Tuple{+ka, Tuple{+eg, Tuple{+b, Tuple{+er, +bl}}}}, Tuple{Tuple{+low, _}, Tuple{Tuple{+wr, _}, links}}}}:
      +l1 = ShQTz.live.out(own9, y, q, max, st, ps, m0, r, g, new, old, live0)
      +hp = Gc.Regs.hp(r)
      +hc = Gc.Regs.hp(rc)
      +top = Nat.add(Nu.n16(), Gc.Regs.hp(r))
      +xs = Re.Val.tree(vs, True{})
      +e4 = Me9.hp.last(r, top, b, rc, er)
      +low2 = {(%Rk.at.hp(r, top) : Gc.Le(_, hc); low) : Gc.Le(top, hc)}
      +eb = {Equal.trans(Nat, hc, Gc.Regs.hp(Hp.Regs.at(Hp.Regs.at(r, top), b)), b, Equal.cong(Gc.Regs, Nat, z => Gc.Regs.hp(z), rc, Hp.Regs.at(Hp.Regs.at(r, top), b), er), Rk.at.hp(Hp.Regs.at(r, top), b)) : {hc == b : Nat}}
      +nd2 = {(%Equal.sym(Nat, hc, b, eb) : Gc.Le(_, Nat.add(Nu.n32(), top)); %Rk.at.hp(r, top) : Gc.Le(b, Nat.add(Nu.n32(), _)); bl) : Gc.Le(hc, Nat.add(Nu.n32(), top))}
      +wr2 = {(%Rk.at.hp(r, top) : Rl.Wrote(m, mc, _, hc); wr) : Rl.Wrote(m, mc, top, hc)}
      +most = {Me9.past.le(hc, hp, Hp.Regs.lim(r), Rt.Layout.spare(y), nd2, Me9.room.of(r, room), Me9.spare.of(y, layout)) : Gc.Le(hc, Hp.Regs.most(y, r))}
      +live3 = OwTz.up(own9, y, layout, q, max, r, g, new, old, l1, hc, K.le.trans(hp, top, hc, L.le.up(Nu.n16(), hp), low2), most)
      +kn = RlQ.keeps.narrow(own9, m, new, old, mc, nc, oc, ka)
      +same = Rl.wrote.words(m, mc, top, hc, wr2, hp, Gc.Tree.count(xs), Inl{(%Equal.sym(Nat, Gc.Tree.count(xs), Fl.Val.length(vs), Me9.tree.count(vs, good)) : Gc.Le(Nat.add(_, hp), top); Y.le.right(Fl.Val.length(vs), Nu.n16(), hp, K.le.succ(Fl.Val.length(vs), 15n, few)))})
      +end = L.snd(Gc.Le(4n, Ow.Top(g)), Gc.Le(Hp.Regs.most(y, r), Ow.Top(g)), OwTz.top.of(own9, y, layout, q, max, r, g, new, old, l1))
      (mc, (hc, (MeTz.of.at(own9, mc, rc, gc, Hp.Regs.at(r, hc), g, e4, eg),
        ((ShQTz.live.in(own9, y, q, max, st, ps, mc, Hp.Regs.at(r, hc), g, new, old, live3, ShQTz.live.flats(own9, y, q, max, st, ps, mc, rc, gc, nc, oc, lc)), (Ow.keeps.trans(own9, m0, new, old, m, new, old, mc, new, old, keeps0, kn), Ow.keep.list(own9, xs, m, new, old, mc, new, old, kn, hp, same, hl))),
          ((%Rk.at.hp(r, top) : RlQ.Links(own9, Rs.Paired(k2, vs2), t, mc, new, old, _, hc); links), (%Ow.pages(g) : Gc.Le(hc, _); K.le.trans(hc, Hp.Regs.most(y, r), Ow.Top(g), most, end)))))))

def linked.gone(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +vs: Fl.Val, +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +b: Nat, +n: Nat, +r: Nt.Res, +c: Ss.Here, +t: Nt.Wd, e: {r == Nt.Res.ret{t, SsQ.Here.state(own9, c)} : Nt.Res}, g: Linked.gone(own9, x, h, vs, k2, vs2, c, t)) -> Gone(own9, x, h, vs, k2, vs2, b, n, r):
  (+m2, (+e2, (es, rest))) = g
  Inr{(t, (m2, (e2, (Equal.trans(Nt.Res, r, Nt.Res.ret{t, SsQ.Here.state(own9, c)}, Nt.Res.ret{t, SsQ.Here.state(own9, Me9.At(h, m2, e2))}, e, Equal.cong(Nt.State, Nt.Res, s => Nt.Res.ret{t, s}, SsQ.Here.state(own9, c), SsQ.Here.state(own9, Me9.At(h, m2, e2)), es)), rest))))}

def filled.live(+own9: Ow.Own, -x: Ss.Fix, h: Ss.Here, -m: List<&2, Nt.Wd>, -e: Nat, -vs: Fl.Val, f: Filled(own9, x, h, m, e, vs)) -> SsQTz.Here.live(own9, x, Me9.At(h, m, e)):
  match h f:
    case Ss.Here{_, _, _, _, _} Tuple{a, _}:
      a

def pair.last(+own9: Ow.Own, +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n16()), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +u: Fl.Val, +b: Fl.Val, +tu: Ss.T(Fl.Val.is_term(u)), +gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +t: Nt.Wd, +v: Nt.Wd, +ld: {Nt.State.exp(SsQ.Here.state(own9, Me9.At(h, m, Me9.Here.top(h))), Nt.Exp.load{Rt.L(0n), 0n}, Con{t, [Nt.Wd.adr{Me9.Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Me9.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}]}) == Some{v} : Maybe<&2, Nt.Wd>}, +hv: SsQ.Here.holds(own9, Me9.At(h, m, Me9.Here.top(h)), Re.Tree.of(u), v),
  +st: {Nt.State.store(SsQ.Here.state(own9, Me9.At(h, m, Me9.Here.top(h))), Nat.add(Fl.Val.length(vs), Me9.Here.hp(h)), v) == Some{SsQ.Here.state(own9, Me9.At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Here.hp(h))), Me9.Here.top(h)))} : Maybe<&2, Nt.State>}, +fl2: Filled(own9, x, h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Here.hp(h))), Me9.Here.top(h), Fl.Val.snoc(vs, u)), +bd: Nat, -c: Maybe<&2, Fl.Val>, way: {MeTz.Fields(own9, x, n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))) == MeTz.Runs(own9, x, n, Me9.Fields.take(), Me9.Args(t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))) : Nt.Res},
  o: Hp.Ex(Nt.Wd, y => Gc.And({Nt.State.exp(SsQ.Here.state(own9, Me9.At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Here.hp(h))), Me9.Here.top(h))), Nt.Exp.load{Rt.L(0n), 1n}, Con{t, [Nt.Wd.adr{Me9.Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Me9.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, v]}) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, Me9.At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Here.hp(h))), Me9.Here.top(h)), Re.Tree.of(b), y))), ih: @+q: Nat -> @+m2: List<&2, Nt.Wd> -> @+t2: Nt.Wd -> SsQ.Here.holds(own9, Me9.At(h, m2, Me9.Here.top(h)), Re.Tree.of(b), t2) -> Filled(own9, x, h, m2, Me9.Here.top(h), Fl.Val.snoc(vs, u)) -> Packed(own9, x, h, k, c, bd, q, MeTz.Fields(own9, x, q, t2, Me9.Here.hp(h), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), Me9.At(h, m2, Me9.Here.top(h))))) -> Packed(own9, x, h, k, c, 1n+bd, n, MeTz.Fields(own9, x, n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))):
  (+t2, (ld2, +h2)) = o
  round.go(own9, n, x, fine, h, live0, room, k, m, Me9.Here.top(h), vs, good, few, u, t, v, ld, st, t2, Me9.data.word(u, v, tu, gu, SvQ.tree.word(own9, Re.Tree.of(u), Me9.At(h, m, Me9.Here.top(h)), v, Sp.tree.value(u), hv)), ld2, bd, c, way, +q => ih(q, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Here.hp(h))), t2, h2, fl2))

def pair.first.go(+own9: Ow.Own, +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n16()), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +q0: Bk.Quan, +u: Fl.Val, +b: Fl.Val, +tu: Ss.T(Fl.Val.is_term(u)), +gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +t: Nt.Wd, +hw: SsQ.Here.holds(own9, Me9.At(h, m, Me9.Here.top(h)), Re.Tree.of(Fl.Val.tup{q0, u, b}), t), +bd: Nat, -c: Maybe<&2, Fl.Val>, way: {MeTz.Fields(own9, x, n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))) == MeTz.Runs(own9, x, n, Me9.Fields.take(), Me9.Args(t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))) : Nt.Res},
  +v: Nt.Wd, +ld: {Nt.State.exp(SsQ.Here.state(own9, Me9.At(h, m, Me9.Here.top(h))), Nt.Exp.load{Rt.L(0n), 0n}, Con{t, [Nt.Wd.adr{Me9.Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Me9.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}]}) == Some{v} : Maybe<&2, Nt.Wd>}, +hv: SsQ.Here.holds(own9, Me9.At(h, m, Me9.Here.top(h)), Re.Tree.of(u), v), +fi: Fill(own9, x, h, m, Me9.Here.top(h), vs, u, v), ih: @+q: Nat -> @+m2: List<&2, Nt.Wd> -> @+t2: Nt.Wd -> SsQ.Here.holds(own9, Me9.At(h, m2, Me9.Here.top(h)), Re.Tree.of(b), t2) -> Filled(own9, x, h, m2, Me9.Here.top(h), Fl.Val.snoc(vs, u)) -> Packed(own9, x, h, k, c, bd, q, MeTz.Fields(own9, x, q, t2, Me9.Here.hp(h), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), Me9.At(h, m2, Me9.Here.top(h))))) -> Packed(own9, x, h, k, c, 1n+bd, n, MeTz.Fields(own9, x, n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))):
  (st, (fl2, same)) = fi
  +ls = {Con{t, [Nt.Wd.adr{Me9.Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Me9.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, v]} : List<&2, Nt.Wd>}
  +c2 = Me9.At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Here.hp(h))), Me9.Here.top(h))
  pair.last(own9, n, x, fine, h, live0, room, k, m, vs, good, few, u, b, tu, gu, t, v, ld, hv, st, fl2, bd, c, way,
    ShQTz.load(own9, x, fine, c2, filled.live(own9, x, h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Here.hp(h))), Me9.Here.top(h), Fl.Val.snoc(vs, u), fl2), Nt.Cell.pair{q0}, {==}, Fl.Val.is_data(Fl.Val.tup{q0, u, b}), Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(b)), t, MeTz.holds.same(own9, h, m, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Here.hp(h))), Me9.Here.top(h), Re.Tree.of(Fl.Val.tup{q0, u, b}), t, same, hw), 1n, Re.Tree.of(b), {==}, Sp.tree.value(b), Rt.L(0n), ls, RkQ.exp.loc(own9, c2, 0n, ls, t, {==})), ih)

def pair.open(+own9: Ow.Own, +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n16()), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(own9, x, h, m, Me9.Here.top(h), vs), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +q0: Bk.Quan, +u: Fl.Val, +b: Fl.Val, +tu: Ss.T(Fl.Val.is_term(u)), +gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +t: Nt.Wd, +hw: SsQ.Here.holds(own9, Me9.At(h, m, Me9.Here.top(h)), Re.Tree.of(Fl.Val.tup{q0, u, b}), t), +bd: Nat, -c: Maybe<&2, Fl.Val>, way: {MeTz.Fields(own9, x, n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))) == MeTz.Runs(own9, x, n, Me9.Fields.take(), Me9.Args(t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))) : Nt.Res},
  o: Hp.Ex(Nt.Wd, y => Gc.And({Nt.State.exp(SsQ.Here.state(own9, Me9.At(h, m, Me9.Here.top(h))), Nt.Exp.load{Rt.L(0n), 0n}, Con{t, [Nt.Wd.adr{Me9.Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Me9.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}]}) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, Me9.At(h, m, Me9.Here.top(h)), Re.Tree.of(u), y))), ih: @+q: Nat -> @+m2: List<&2, Nt.Wd> -> @+t2: Nt.Wd -> SsQ.Here.holds(own9, Me9.At(h, m2, Me9.Here.top(h)), Re.Tree.of(b), t2) -> Filled(own9, x, h, m2, Me9.Here.top(h), Fl.Val.snoc(vs, u)) -> Packed(own9, x, h, k, c, bd, q, MeTz.Fields(own9, x, q, t2, Me9.Here.hp(h), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), Me9.At(h, m2, Me9.Here.top(h))))) -> Packed(own9, x, h, k, c, 1n+bd, n, MeTz.Fields(own9, x, n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))):
  (+v, (ld, +hv)) = o
  pair.first.go(own9, n, x, fine, h, live0, room, k, m, vs, good, few, q0, u, b, tu, gu, t, hw, bd, c, way, v, ld, hv, fill(own9, x, fine, h, live0, room, m, Me9.Here.top(h), vs, good, few, u, v, hv, fl), ih)

def pair.step(+own9: Ow.Own, +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n16()), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(own9, x, h, m, Me9.Here.top(h), vs), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +q0: Bk.Quan, +u: Fl.Val, +b: Fl.Val, +tu: Ss.T(Fl.Val.is_term(u)), +gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +t: Nt.Wd, +hw: SsQ.Here.holds(own9, Me9.At(h, m, Me9.Here.top(h)), Re.Tree.of(Fl.Val.tup{q0, u, b}), t), +bd: Nat, -c: Maybe<&2, Fl.Val>, way: {MeTz.Fields(own9, x, n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))) == MeTz.Runs(own9, x, n, Me9.Fields.take(), Me9.Args(t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))) : Nt.Res}, ih: @+q: Nat -> @+m2: List<&2, Nt.Wd> -> @+t2: Nt.Wd -> SsQ.Here.holds(own9, Me9.At(h, m2, Me9.Here.top(h)), Re.Tree.of(b), t2) -> Filled(own9, x, h, m2, Me9.Here.top(h), Fl.Val.snoc(vs, u)) -> Packed(own9, x, h, k, c, bd, q, MeTz.Fields(own9, x, q, t2, Me9.Here.hp(h), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), Me9.At(h, m2, Me9.Here.top(h))))) ->
  Packed(own9, x, h, k, c, 1n+bd, n, MeTz.Fields(own9, x, n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))):
  +ls = {Con{t, [Nt.Wd.adr{Me9.Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Me9.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}]} : List<&2, Nt.Wd>}
  pair.open(own9, n, x, fine, h, live0, room, k, m, vs, good, fl, few, q0, u, b, tu, gu, t, hw, bd, c, way,
    ShQTz.load(own9, x, fine, Me9.At(h, m, Me9.Here.top(h)), filled.live(own9, x, h, m, Me9.Here.top(h), vs, fl), Nt.Cell.pair{q0}, {==}, Fl.Val.is_data(Fl.Val.tup{q0, u, b}), Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(b)), t, hw, 0n, Re.Tree.of(u), {==}, Sp.tree.value(u), Rt.L(0n), ls, RkQ.exp.loc(own9, Me9.At(h, m, Me9.Here.top(h)), 0n, ls, t, {==})), ih)

def ctor.after(+own9: Ow.Own, +q: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n16()), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +g2: Ss.T(Re.Val.is_good(vs2, Re.Place.fields{})), +p2: Nat, +sum: {Nat.add(Fl.Val.length(vs), 1n+p2) == 15n : Nat}, +t: Nt.Wd, +way: {MeTz.Fields(own9, x, 1n+q, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))) == MeTz.Runs(own9, x, 1n+q, Me9.Fields.call(), Me9.Args(t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))) : Nt.Res},
  gone: Gone(own9, x, h, vs, k2, vs2, Rs.Split.steps(x), q, RsQ.Split(own9, x, q, t, Me9.At(h, m, Me9.Here.top(h))))) -> Packed(own9, x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{k2}, vs2}), 1n+p2), Fl.Val.con{Fl.Val.lab{k2}, vs2})), Me9.Bound(x, 1n+p2), 1n+q, MeTz.Fields(own9, x, 1n+q, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))):
  match gone:
    case Inl{Tuple{+e, lt}}:
      Inl{(Equal.trans(Nt.Res, MeTz.Fields(own9, x, 1n+q, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))), MeTz.Runs(own9, x, 1n+q, Me9.Fields.call(), Me9.Args(t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))), Nt.Res.more{}, way, MeTz.call.run(own9, q, x, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)), Nt.Res.more{}, e)), Me9.steps.more(x, q, 1n+p2, lt))}
    case Inr{Tuple{+t2, Tuple{+m2, Tuple{+e2, Tuple{+e, Tuple{+fl2, Tuple{+links, up}}}}}}}:
      +r = {Nt.Res.ret{t2, SsQ.Here.state(own9, Me9.At(h, m2, e2))} : Nt.Res}
      +next = MeTz.Fields(own9, x, q, t2, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m2, e2))
      +one = {Equal.trans(Nt.Res, MeTz.Fields(own9, x, 1n+q, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))), MeTz.Runs(own9, x, 1n+q, Me9.Fields.call(), Me9.Args(t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))), next, way, Equal.trans(Nt.Res, MeTz.Runs(own9, x, 1n+q, Me9.Fields.call(), Me9.Args(t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))), Me9.After(x, 1n+q, Me9.Args(t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), r), next,
        MeTz.call.run(own9, q, x, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)), r, e), MeTz.back.run(own9, x, q, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m2, e2), t2))) : {MeTz.Fields(own9, x, 1n+q, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))) == next : Nt.Res}}
      packed.more(own9, x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{k2}, vs2}), 1n+p2), Fl.Val.con{Fl.Val.lab{k2}, vs2})), 2n+p2, Me9.Bound(x, 1n+p2), Me9.steps.le(x, p2), 1n+q, MeTz.Fields(own9, x, 1n+q, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))), packed.step(own9, x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{k2}, vs2}), 1n+p2), Fl.Val.con{Fl.Val.lab{k2}, vs2})), 1n+p2, q, MeTz.Fields(own9, x, 1n+q, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))), next, one,
        made.run(own9, Fl.Val.con{Fl.Val.lab{k2}, vs2}, 1n+p2, q, x, fine, h, live0, room, k, m2, e2, vs, good, fl2, sum, g2, Me9.Here.top(h), e2, K.le.refl(Me9.Here.top(h)), up, t2, links)))

def says.solid(+own9: Ow.Own, -x: Ss.Fix, -h: Ss.Here, -k2: List<&2, Word(8n)>, -vs2: Fl.Val, +w: Nt.Wd, -n: Nat, -r: Nt.Res, no: {Rs.Is.one(w) == False{} : Bool}, s: RsQTz.Halved(own9, x, h, k2, vs2, w, n, r)) -> RsQTz.Chained(own9, x, h, k2, vs2, Rs.Split.steps(x), n, r):
  match s:
    case Inl{c}:
      c
    case Inr{Tuple{yes, _}}:
      K.ff(RsQTz.Chained(own9, x, h, k2, vs2, Rs.Split.steps(x), n, r), Equal.trans(Bool, False{}, Rs.Is.one(w), True{}, Equal.sym(Bool, Rs.Is.one(w), False{}, no), yes))

def says.some(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +w: Nt.Wd, +n: Nat, +r: Nt.Res, +c: Maybe<&2, Fl.View>, ev: {c == Some{Fl.View{k2, vs2}} : Maybe<&2, Fl.View>}, +no: {Rs.Is.one(w) == False{} : Bool}, s: RsQTz.Says(own9, x, h, c, w, n, r)) -> RsQTz.Chained(own9, x, h, k2, vs2, Rs.Split.steps(x), n, r):
  says.solid(own9, x, h, k2, vs2, w, n, r, no, (%ev : RsQTz.Says(own9, x, h, _, w, n, r); s))

def gone.of(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n16()), +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(Fl.Val.length(vs), 15n), +fl: Filled(own9, x, h, m, Me9.Here.top(h), vs), +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +n: Nat, +r: Nt.Res, s: RsQTz.Chained(own9, x, Me9.At(h, m, Me9.Here.top(h)), k2, vs2, Rs.Split.steps(x), n, r)) -> Gone(own9, x, h, vs, k2, vs2, Rs.Split.steps(x), n, r):
  match s:
    case Inl{l}:
      Inl{l}
    case Inr{Tuple{+t, Tuple{+c, Tuple{e, ln}}}}:
      linked.gone(own9, x, h, vs, k2, vs2, Rs.Split.steps(x), n, r, c, t, e, gone.linked(own9, x, fine, h, live0, room, m, vs, good, few, fl, k2, vs2, 0n, c, t, ln))

def gone.run(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n16()), +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(Fl.Val.length(vs), 15n), +fl: Filled(own9, x, h, m, Me9.Here.top(h), vs), +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), +gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  +other: {Ss.Is.pair(v) == False{} : Bool}, +hw: SsQ.Here.holds(own9, Me9.At(h, m, Me9.Here.top(h)), Re.Tree.of(v), Sv.Val.word(v, a)), +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +ev: {Fl.Val.view(v) == Some{Fl.View{k2, vs2}} : Maybe<&2, Fl.View>}, +no: {Rs.Is.one(Sv.Val.word(v, a)) == False{} : Bool}, +n: Nat) ->
  Gone(own9, x, h, vs, k2, vs2, Rs.Split.steps(x), n, RsQ.Split(own9, x, n, Sv.Val.word(v, a), Me9.At(h, m, Me9.Here.top(h)))):
  +c = Me9.At(h, m, Me9.Here.top(h))
  gone.of(own9, x, fine, h, live0, room, m, vs, good, few, fl, k2, vs2, n, RsQ.Split(own9, x, n, Sv.Val.word(v, a), c), says.some(own9, x, c, k2, vs2, Sv.Val.word(v, a), n, RsQ.Split(own9, x, n, Sv.Val.word(v, a), c), Fl.Val.view(v), ev, no,
    RsQTz.split.value(own9, v, a, x, fine, n, c, filled.live(own9, x, h, m, Me9.Here.top(h), vs, fl), MeTz.split.fits(own9, x, fine, h, room, m), term, gv, other, hw, Inl{no})))

def Base(+own9: Ow.Own, +x: Ss.Fix, h: Ss.Here) -> Data:
  match h:
    case Ss.Here{+m, +r, +g, +new, +old}:
      Hp.Ex(Nat, j => Gc.And({Gc.Regs.hp(r) == 8n+j : Nat}, Gc.And(SsQTz.Here.live(own9, x, Ss.Here{m, Hp.Regs.at(r, j), g, new, old}), Ss.Here.room(Ss.Here{m, Hp.Regs.at(r, j), g, new, old}, Nu.n24()))))

def Low(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +m: List<&2, Nt.Wd>) -> Data:
  Hp.Ex(Nat, j => Gc.And({Me9.Here.hp(h) == 8n+j : Nat}, Gc.And(SsQTz.Here.live(own9, x, Me9.At(h, m, j)), Ss.Here.room(Me9.At(h, m, j), Nu.n24()))))

def low.of(+own9: Ow.Own, x: Ss.Fix, h: Ss.Here, +m: List<&2, Nt.Wd>, +vs: Fl.Val, fl: Filled(own9, x, h, m, Me9.Here.top(h), vs), base: Base(own9, x, h)) -> Low(own9, x, h, m):
  match x h fl base:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m0, +r, +g, +new, +old} Tuple{l1, _} Tuple{+j, Tuple{e, Tuple{l0, rm}}}:
      (j, (e, (ShQTz.live.in(own9, y, q, max, st, ps, m, Hp.Regs.at(r, j), g, new, old, ShQTz.live.out(own9, y, q, max, st, ps, m0, Hp.Regs.at(r, j), g, new, old, l0), ShQTz.live.flats(own9, y, q, max, st, ps, m, Hp.Regs.at(r, Nat.add(Nu.n16(), Gc.Regs.hp(r))), g, new, old, l1)), rm)))

def top.fits(+own9: Ow.Own, x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n16()), +a: Nat, +le: Gc.Le(a, Me9.Here.top(h))) -> {Nt.Nat.fits(a) == True{} : Bool}:
  match x fine h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m0, +r, +g, +new, +old}:
      +live = ShQTz.live.out(own9, y, q, max, st, ps, m0, r, g, new, old, live0)
      +end = Ow.Top(g)
      +top = L.snd(Gc.Le(4n, end), Gc.Le(Hp.Regs.most(y, r), end), OwTz.top.of(own9, y, layout, q, max, r, g, new, old, live))
      Ft.below(a, end, Ow.cap.of(g, end, OwTz.engine(own9, y, q, max, r, g, new, old, live), Ow.pages(g)),
        K.le.trans(a, Hp.Regs.most(y, r), end, K.le.trans(a, Nat.add(Nu.n16(), Gc.Regs.hp(r)), Hp.Regs.most(y, r), le, Me9.top.le(Gc.Regs.hp(r), Hp.Regs.lim(r), Rt.Layout.spare(y), Me9.room.of(r, room))), top))

def Lifted(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +vs: Fl.Val, +z: Gc.Tree, +v: Nt.Wd, +s: Nt.State, +i: Ss.Here) -> Data:
  Gc.And(Over(own9, x, h, i), Hp.Ex(List<&2, Nt.Wd>, n => Gc.And(Filled(own9, x, i, n, Me9.Here.top(i), vs), Gc.And({Nt.State.set(s, Nt.Reg.hp(), Nt.Wd.adr{Me9.Here.top(h)}) == SsQ.Here.state(own9, Me9.At(i, n, Me9.Here.top(i))) : Nt.State}, SsQ.Here.holds(own9, Me9.At(i, n, Me9.Here.top(i)), z, v)))))

def lift.regs(+own9: Ow.Own, +y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +room: Gc.Regs.room(r, Nu.n16()), +m: List<&2, Nt.Wd>, +keeps0: Ow.Keeps(own9, m0, new, old, m, new, old), +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(Fl.Val.length(vs), 15n), +hl: Ow.Holds.list(own9, Re.Val.tree(vs, True{}), m, new, old, Gc.Regs.hp(r)),
  +j: Nat, +ej: {Gc.Regs.hp(r) == 8n+j : Nat}, +n: List<&2, Nt.Wd>, +s: Gc.Regs, +i: Hp.Eng, +new2: List<&2, Gc.Spot>, +old2: List<&2, Gc.Spot>, +live: OwTz.Live(own9, y, q, max, s, i, new2, old2), +flats: Ow.Flats(own9, n, max), +keeps: Ow.Keeps(own9, m, new, old, n, new2, old2), +asked: Ah.Asked(g, i), +b: Nat, +es: {s == Hp.Regs.at(r, b) : Gc.Regs}, +le: Gc.Le(b, 8n+j), +z: Gc.Tree, +v: Nt.Wd, +hv: Ow.Holds(own9, z, n, new2, old2, v),
  +stays: {Hp.Mem.words(Nu.n16(), n, 8n+j) == Hp.Mem.words(Nu.n16(), m, 8n+j) : List<&2, Nt.Wd>}) -> Hp.Ex(Ss.Here, k => Lifted(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m0, r, g, new, old}, vs, z, v, Ow.state(own9, n, s, i), k)):
  match r:
    case Gc.Regs{+hp, +lim, +from, +to, +topp, +full, +end, +next}:
      +r1 = {Gc.Regs{hp, lim, from, to, topp, full, end, next} : Gc.Regs}
      +low = {(%Equal.sym(Nat, hp, 8n+j, ej) : Gc.Le(b, _); le) : Gc.Le(b, hp)}
      +l1 = {(%es : OwTz.Live(own9, y, q, max, _, i, new2, old2); live) : OwTz.Live(own9, y, q, max, Hp.Regs.at(r1, b), i, new2, old2)}
      +most = {Me9.top.le(hp, lim, Rt.Layout.spare(y), room) : Gc.Le(Nat.add(Nu.n16(), hp), Hp.Regs.most(y, r1))}
      +l2 = {OwTz.up(own9, y, layout, q, max, Hp.Regs.at(r1, b), i, new2, old2, l1, hp, low, K.le.trans(hp, Nat.add(Nu.n16(), hp), Hp.Regs.most(y, r1), L.le.up(Nu.n16(), hp), most)) : OwTz.Live(own9, y, q, max, r1, i, new2, old2)}
      +l3 = {OwTz.up(own9, y, layout, q, max, r1, i, new2, old2, l2, Nat.add(Nu.n16(), hp), L.le.up(Nu.n16(), hp), most) : OwTz.Live(own9, y, q, max, Hp.Regs.at(r1, Nat.add(Nu.n16(), hp)), i, new2, old2)}
      +xs = Re.Val.tree(vs, True{})
      +w16 = {(%Equal.sym(Nat, hp, 8n+j, ej) : {Hp.Mem.words(Nu.n16(), n, _) == Hp.Mem.words(Nu.n16(), m, _) : List<&2, Nt.Wd>}; stays) : {Hp.Mem.words(Nu.n16(), n, hp) == Hp.Mem.words(Nu.n16(), m, hp) : List<&2, Nt.Wd>}}
      +same = {(%Equal.sym(Nat, Gc.Tree.count(xs), Fl.Val.length(vs), Me9.tree.count(vs, good)) : {Hp.Mem.words(_, n, hp) == Hp.Mem.words(_, m, hp) : List<&2, Nt.Wd>}; Me9.words.less(Fl.Val.length(vs), Nu.n16(), m, n, hp, K.le.succ(Fl.Val.length(vs), 15n, few), w16)) : {Hp.Mem.words(Gc.Tree.count(xs), n, hp) == Hp.Mem.words(Gc.Tree.count(xs), m, hp) : List<&2, Nt.Wd>}}
      (Ss.Here{n, r1, i, new2, old2}, ((ShQTz.live.in(own9, y, q, max, st, ps, n, r1, i, new2, old2, l2, flats), (room, ((Ow.keeps.trans(own9, m0, new, old, m, new, old, n, new2, old2, keeps0, keeps), (asked, (hp, ({==}, K.le.refl(hp))))), {==}))),
        (n, ((ShQTz.live.in(own9, y, q, max, st, ps, n, Hp.Regs.at(r1, Nat.add(Nu.n16(), hp)), i, new2, old2, l3, flats), (Ow.keeps.refl(own9, n, new2, old2), Ow.keep.list(own9, xs, m, new, old, n, new2, old2, keeps, hp, same, hl))),
          ((%Equal.sym(Gc.Regs, s, Hp.Regs.at(r1, b), es) : {Nt.State.set(Ow.state(own9, n, _, i), Nt.Reg.hp(), Nt.Wd.adr{Nat.add(Nu.n16(), hp)}) == Ow.state(own9, n, Hp.Regs.at(r1, Nat.add(Nu.n16(), hp)), i) : Nt.State}; {==}), hv)))))

def lift(+own9: Ow.Own, x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), h: Ss.Here, +room: Ss.Here.room(h, Nu.n16()), +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(Fl.Val.length(vs), 15n), +fl: Filled(own9, x, h, m, Me9.Here.top(h), vs), +j: Nat, +ej: {Me9.Here.hp(h) == 8n+j : Nat}, k: Ss.Here, +live: SsQTz.Here.live(own9, x, k), +after: SsQ.Here.after(own9, 8n, Me9.At(h, m, j), k), +z: Gc.Tree, +v: Nt.Wd, +hv: SsQ.Here.holds(own9, k, z, v),
  +stays: Nd.Stays(Me9.At(h, m, j), Nt.Res.ret{v, SsQ.Here.state(own9, k)})) -> Hp.Ex(Ss.Here, i => Lifted(own9, x, h, vs, z, v, SsQ.Here.state(own9, k), i)):
  match x fine h fl k after:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m0, +r, +g, +new, +old} Tuple{_, Tuple{+keeps0, +hl}} Ss.Here{+n, +s, +i, +new2, +old2} Tuple{+keeps, Tuple{+asked, Tuple{+b, Tuple{+es, +le}}}}:
      lift.regs(own9, y, layout, q, max, st, ps, m0, r, g, new, old, room, m, keeps0, vs, good, few, hl, j, ej, n, s, i, new2, old2, ShQTz.live.out(own9, y, q, max, st, ps, n, s, i, new2, old2, live), ShQTz.live.flats(own9, y, q, max, st, ps, n, s, i, new2, old2, live), keeps, asked, b, Equal.trans(Gc.Regs, s, Hp.Regs.at(Hp.Regs.at(r, j), b), Hp.Regs.at(r, b), es, Rk.at.twice(r, j, b)),
        (%Rk.at.hp(r, j) : Gc.Le(b, Nat.add(8n, _)); le), z, v, hv,
        (%MeTz.mem.of(own9, n, s, i) : {Hp.Mem.words(Nu.n16(), _, 8n+j) == Hp.Mem.words(Nu.n16(), m, 8n+j) : List<&2, Nt.Wd>}; %Rk.at.hp(r, j) : {Hp.Mem.words(Nu.n16(), Me9.State.mem(Ow.state(own9, n, s, i)), Nat.add(8n, _)) == Hp.Mem.words(Nu.n16(), m, Nat.add(8n, _)) : List<&2, Nt.Wd>}; stays))

def leaf.last(+own9: Ow.Own, +q: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n16()), +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +k: List<&2, Word(8n)>, +p2: Nat, +sum: {Nat.add(Fl.Val.length(vs), 1n+p2) == 15n : Nat}, +u: Fl.Val, +g1: Ss.T(Re.Val.is_good(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}, Re.Place.fields{})), +c: Ss.Here, +t2: Nt.Wd, g: Linked.gone(own9, x, h, vs, Sl.Name.leaf(), Fl.Val.con{u, Fl.Val.nil{}}, c, t2)) ->
  Packed(own9, x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}})), 1n+p2, q, MeTz.Fields(own9, x, q, t2, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), c)):
  (+m2, (+e2, (es, (fl2, (links, up))))) = g
  +C = Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}))
  packed.eq(own9, x, h, k, C, 1n+p2, q, MeTz.Fields(own9, x, q, t2, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), c), MeTz.Fields(own9, x, q, t2, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m2, e2)),
    Equal.cong(Nt.State, Nt.Res, s => Gc.Fn.run(q, Nt.Fn.rt{Rt.Rt.fields()}, Me9.Args(t2, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), s, Ss.Fix.fs(x)), SsQ.Here.state(own9, c), SsQ.Here.state(own9, Me9.At(h, m2, e2)), es),
    made.run(own9, Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}, 1n+p2, q, x, fine, h, live0, room, k, m2, e2, vs, good, fl2, sum, g1, Me9.Here.top(h), e2, K.le.refl(Me9.Here.top(h)), up, t2, links))

def leaf.two(+own9: Ow.Own, +q: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n16()), +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(Fl.Val.length(vs), 15n), +fl: Filled(own9, x, h, m, Me9.Here.top(h), vs), +k: List<&2, Word(8n)>, +p2: Nat, +sum: {Nat.add(Fl.Val.length(vs), 1n+p2) == 15n : Nat}, +u: Fl.Val, +g1: Ss.T(Re.Val.is_good(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}, Re.Place.fields{})), +w: Nt.Wd, +v: Nt.Wd, +t1: Nt.Wd, +c1: Ss.Here,
  +e1: {Nt.State.cell(SsQ.Here.state(own9, Me9.At(h, m, Me9.Here.top(h))), Nt.Cell.pair{Bk.Quan.Q1{}}, [v, Nt.Wd.lab{Me9.Unit.name()}]) == Nt.Made{t1, SsQ.Here.state(own9, c1)} : Nt.Made}, two: RlQTz.Link.made(own9, x, Nu.n28(), Me9.At(h, m, Me9.Here.top(h)), c1, Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.chain(Fl.Val.con{u, Fl.Val.nil{}}), Nt.Wd.lab{Sl.Name.leaf()}, t1)) ->
  Packed(own9, x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}})), 1n+p2, q, Nt.Ins.run(1n+q, Me9.Fields.pairs(), [w, Nt.Wd.adr{Me9.Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Me9.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, v], SsQ.Here.state(own9, Me9.At(h, m, Me9.Here.top(h))), Ss.Fix.fs(x))):
  (+t2, (+c2, (+e2, +ln2))) = two
  +c = Me9.At(h, m, Me9.Here.top(h))
  +fs = Ss.Fix.fs(x)
  +ls = {[w, Nt.Wd.adr{Me9.Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Me9.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, v] : List<&2, Nt.Wd>}
  +l1 = {[w, Nt.Wd.adr{Me9.Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Me9.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, v, t1] : List<&2, Nt.Wd>}
  +l2 = {[w, Nt.Wd.adr{Me9.Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Me9.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, v, t1, t2] : List<&2, Nt.Wd>}
  +go = Rt.Go(Rt.Rt.fields(), [Rt.L(8n), Rt.L(1n), Rt.L(2n), Rt.L(3n), Rt.L(4n), Rt.L(5n)])
  +i2 = Rt.Two(Rt.Lab(Sl.Name.leaf()), Rt.L(7n), go)
  +C = Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}))
  packed.eq(own9, x, h, k, C, 1n+p2, q, Nt.Ins.run(1n+q, Me9.Fields.pairs(), ls, SsQ.Here.state(own9, c), fs), MeTz.Fields(own9, x, q, t2, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), c2),
    Equal.trans(Nt.Res, Nt.Ins.run(1n+q, Me9.Fields.pairs(), ls, SsQ.Here.state(own9, c), fs), Nt.Ins.run(1n+q, i2, l1, SsQ.Here.state(own9, c1), fs), MeTz.Fields(own9, x, q, t2, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), c2),
      RsQ.two.run(own9, x, 1n+q, Rt.L(6n), Rt.Lab(Me9.Unit.name()), i2, ls, c, v, Nt.Wd.lab{Me9.Unit.name()}, t1, c1, RkQ.exp.loc(own9, c, 6n, ls, v, {==}), RkQ.exp.imm(own9, c, Nt.Wd.lab{Me9.Unit.name()}, ls), e1),
      Equal.trans(Nt.Res, Nt.Ins.run(1n+q, i2, l1, SsQ.Here.state(own9, c1), fs), Nt.Ins.run(1n+q, go, l2, SsQ.Here.state(own9, c2), fs), MeTz.Fields(own9, x, q, t2, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), c2),
        RsQ.two.run(own9, x, 1n+q, Rt.Lab(Sl.Name.leaf()), Rt.L(7n), go, l1, c1, Nt.Wd.lab{Sl.Name.leaf()}, t1, t2, c2, RkQ.exp.imm(own9, c1, Nt.Wd.lab{Sl.Name.leaf()}, l1), RkQ.exp.loc(own9, c1, 7n, l1, t1, {==}), e2),
        MeTz.jump.leaf(own9, x, q, c2, w, Me9.Here.hp(h), Fl.Val.length(vs), k, Me9.Flag(Fl.Val.is_data.go(vs, True{})), v, t1, t2))),
    leaf.last(own9, q, x, fine, h, live0, room, vs, good, k, p2, sum, u, g1, c2, t2, gone.linked(own9, x, fine, h, live0, room, m, vs, good, few, fl, Sl.Name.leaf(), Fl.Val.con{u, Fl.Val.nil{}}, Nu.n28(), c2, t2, ln2)))

def leaf.one(+own9: Ow.Own, +q: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n16()), +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(Fl.Val.length(vs), 15n), +fl: Filled(own9, x, h, m, Me9.Here.top(h), vs), +k: List<&2, Word(8n)>, +p2: Nat, +sum: {Nat.add(Fl.Val.length(vs), 1n+p2) == 15n : Nat}, +u: Fl.Val, +g2: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.nil{}}, Re.Place.fields{})), +g1: Ss.T(Re.Val.is_good(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}, Re.Place.fields{})), +w: Nt.Wd, +v: Nt.Wd,
  one: RlQTz.Link.made(own9, x, Nu.n30(), Me9.At(h, m, Me9.Here.top(h)), Me9.At(h, m, Me9.Here.top(h)), u, Fl.Val.lab{Me9.Unit.name()}, v, Nt.Wd.lab{Me9.Unit.name()})) ->
  Packed(own9, x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}})), 1n+p2, q, Nt.Ins.run(1n+q, Me9.Fields.pairs(), [w, Nt.Wd.adr{Me9.Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Me9.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, v], SsQ.Here.state(own9, Me9.At(h, m, Me9.Here.top(h))), Ss.Fix.fs(x))):
  (+t1, (+c1, (+e1, +ln1))) = one
  +c = Me9.At(h, m, Me9.Here.top(h))
  leaf.two(own9, q, x, fine, h, live0, room, m, vs, good, few, fl, k, p2, sum, u, g1, w, v, t1, c1, e1,
    RlQTz.link.step(own9, x, fine, Nu.n28(), c, filled.live(own9, x, h, m, Me9.Here.top(h), vs, fl), MeTz.split.fits(own9, x, fine, h, room, m), c1, Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.chain(Fl.Val.con{u, Fl.Val.nil{}}), Nt.Wd.lab{Sl.Name.leaf()}, t1, ln1, MeTz.lab.old(own9, c, c1, Sl.Name.leaf()), {==}, {==}, Sg.chain.term(Fl.Val.con{u, Fl.Val.nil{}}), Sg.chain.good(Fl.Val.con{u, Fl.Val.nil{}}, g2)))

def leaf.pairs(+own9: Ow.Own, +q: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n16()), +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(Fl.Val.length(vs), 15n), +fl: Filled(own9, x, h, m, Me9.Here.top(h), vs), +k: List<&2, Word(8n)>, +p2: Nat, +sum: {Nat.add(Fl.Val.length(vs), 1n+p2) == 15n : Nat}, +u: Fl.Val, +g2: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.nil{}}, Re.Place.fields{})), +g1: Ss.T(Re.Val.is_good(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}, Re.Place.fields{})), +w: Nt.Wd, +v: Nt.Wd,
  +hv: SsQ.Here.holds(own9, Me9.At(h, m, Me9.Here.top(h)), Re.Tree.of(u), v)) ->
  Packed(own9, x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}})), 1n+p2, q, Nt.Ins.run(1n+q, Me9.Fields.pairs(), [w, Nt.Wd.adr{Me9.Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Me9.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, v], SsQ.Here.state(own9, Me9.At(h, m, Me9.Here.top(h))), Ss.Fix.fs(x))):
  +c = Me9.At(h, m, Me9.Here.top(h))
  +lv = filled.live(own9, x, h, m, Me9.Here.top(h), vs, fl)
  leaf.one(own9, q, x, fine, h, live0, room, m, vs, good, few, fl, k, p2, sum, u, g2, g1, w, v,
    RlQTz.link.step(own9, x, fine, Nu.n30(), c, lv, MeTz.split.fits(own9, x, fine, h, room, m), c, u, Fl.Val.lab{Me9.Unit.name()}, v, Nt.Wd.lab{Me9.Unit.name()}, RlQTz.link.none(own9, x, c, lv), RsQ.old.self(own9, c, Re.Tree.of(u), v, hv), Rk.field.term(u, Fl.Val.nil{}, g2), Rk.field.good(u, Fl.Val.nil{}, g2), {==}, {==}))

def leaf.lifted(+own9: Ow.Own, +q: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n16()), +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(Fl.Val.length(vs), 15n), +k: List<&2, Word(8n)>, +p2: Nat, +sum: {Nat.add(Fl.Val.length(vs), 1n+p2) == 15n : Nat}, +u: Fl.Val, +g2: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.nil{}}, Re.Place.fields{})), +g1: Ss.T(Re.Val.is_good(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}, Re.Place.fields{})), +w: Nt.Wd, +v: Nt.Wd, +c: Ss.Here, l: Hp.Ex(Ss.Here, i => Lifted(own9, x, h, vs, Re.Tree.of(u), v, SsQ.Here.state(own9, c), i))) ->
  Packed(own9, x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}})), 1n+p2, q, Nt.Ins.run(1n+q, Me9.Fields.back.leaf(), [w, Nt.Wd.adr{Me9.Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Me9.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, v], SsQ.Here.state(own9, c), Ss.Fix.fs(x))):
  (+i, ((+live, (+rm, (+after, eh0))), (+n, (+fl2, (+es, hv))))) = l
  +eh = {eh0 : {Me9.Here.hp(i) == Me9.Here.hp(h) : Nat}}
  +over = {(live, (rm, (after, eh))) : Over(own9, x, h, i)}
  +fs = Ss.Fix.fs(x)
  +C = Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}))
  +ls = {[w, Nt.Wd.adr{Me9.Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Me9.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, v] : List<&2, Nt.Wd>}
  +s1 = Nt.State.set(SsQ.Here.state(own9, c), Nt.Reg.hp(), Nt.Wd.adr{Me9.Here.top(h)})
  packed.eq(own9, x, h, k, C, 1n+p2, q, Nt.Ins.run(1n+q, Me9.Fields.back.leaf(), ls, SsQ.Here.state(own9, c), fs), Nt.Ins.run(1n+q, Me9.Fields.pairs(), ls, SsQ.Here.state(own9, Me9.At(i, n, Me9.Here.top(i))), fs),
    Equal.trans(Nt.Res, Nt.Ins.run(1n+q, Me9.Fields.back.leaf(), ls, SsQ.Here.state(own9, c), fs), Nt.Ins.run(1n+q, Me9.Fields.pairs(), ls, s1, fs), Nt.Ins.run(1n+q, Me9.Fields.pairs(), ls, SsQ.Here.state(own9, Me9.At(i, n, Me9.Here.top(i))), fs),
      Rk.run.set(1n+q, Nt.Reg.hp(), Rt.Plus(Rt.L(1n), Rt.N(Nu.n16())), Me9.Fields.pairs(), ls, SsQ.Here.state(own9, c), fs, Nt.Wd.adr{Me9.Here.top(h)},
        RkQ.exp.op(own9, c, Nt.Op.plus{}, Rt.L(1n), Rt.N(Nu.n16()), ls, Nt.Wd.adr{Me9.Here.hp(h)}, Nt.Wd.num{Nu.n16()}, Some{Nt.Wd.adr{Me9.Here.top(h)}}, RkQ.exp.loc(own9, c, 1n, ls, Nt.Wd.adr{Me9.Here.hp(h)}, {==}), RkQ.exp.imm(own9, c, Nt.Wd.num{Nu.n16()}, ls), O.plus(Me9.Here.hp(h), Nu.n16(), top.fits(own9, x, fine, h, live0, room, Me9.Here.top(h), K.le.refl(Me9.Here.top(h)))))),
      Equal.cong(Nt.State, Nt.Res, s => Nt.Ins.run(1n+q, Me9.Fields.pairs(), ls, s, fs), s1, SsQ.Here.state(own9, Me9.At(i, n, Me9.Here.top(i))), es)),
    packed.over(own9, x, h, i, over, k, C, 1n+p2, q, Nt.Ins.run(1n+q, Me9.Fields.pairs(), ls, SsQ.Here.state(own9, Me9.At(i, n, Me9.Here.top(i))), fs),
      (%eh : Packed(own9, x, i, k, C, 1n+p2, q, Nt.Ins.run(1n+q, Me9.Fields.pairs(), [w, Nt.Wd.adr{_}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Me9.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, v], SsQ.Here.state(own9, Me9.At(i, n, Me9.Here.top(i))), fs));
        leaf.pairs(own9, q, x, fine, i, live, rm, n, vs, good, few, fl2, k, p2, sum, u, g2, g1, w, v, hv))))

def leaf.then(+own9: Ow.Own, +q: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n16()), +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(Fl.Val.length(vs), 15n), +fl: Filled(own9, x, h, m, Me9.Here.top(h), vs), +k: List<&2, Word(8n)>, +p2: Nat, +sum: {Nat.add(Fl.Val.length(vs), 1n+p2) == 15n : Nat}, +u: Fl.Val, +g2: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.nil{}}, Re.Place.fields{})), +g1: Ss.T(Re.Val.is_good(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}, Re.Place.fields{})), +w: Nt.Wd,
  +j: Nat, +ej: {Me9.Here.hp(h) == 8n+j : Nat}, +r: Nt.Res, o: Gc.Alt(Ss.Ends.more(Nd.Leaf.steps(x), q, r), NdQTz.Clear(own9, x, Me9.At(h, m, j), Re.Tree.of(u), r))) ->
  Packed(own9, x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}})), Me9.Bound(x, 1n+p2), 1n+q, Me9.Leaf.after(x, 1n+q, Me9.Args(w, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), r)):
  match o:
    case Inl{Tuple{e, lt}}:
      %Equal.sym(Nt.Res, r, Nt.Res.more{}, e) : Packed(own9, x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}})), Me9.Bound(x, 1n+p2), 1n+q, Me9.Leaf.after(x, 1n+q, Me9.Args(w, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), _))
      Inl{({==}, Me9.leaf.less(x, q, 1n+p2, lt))}
    case Inr{Tuple{Tuple{+v, Tuple{+c, Tuple{+e, Tuple{+live, Tuple{+after, hv}}}}}, stays}}:
      +st2 = {(%e : Nd.Stays(Me9.At(h, m, j), _); stays) : Nd.Stays(Me9.At(h, m, j), Nt.Res.ret{v, SsQ.Here.state(own9, c)})}
      %Equal.sym(Nt.Res, r, Nt.Res.ret{v, SsQ.Here.state(own9, c)}, e) : Packed(own9, x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}})), Me9.Bound(x, 1n+p2), 1n+q, Me9.Leaf.after(x, 1n+q, Me9.Args(w, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), _))
      +run = Nt.Ins.run(1n+q, Me9.Fields.back.leaf(), [w, Nt.Wd.adr{Me9.Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Me9.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, v], SsQ.Here.state(own9, c), Ss.Fix.fs(x))
      +C = Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}))
      packed.more(own9, x, h, k, C, 2n+p2, Me9.Bound(x, 1n+p2), Me9.steps.le(x, p2), 1n+q, run, packed.step(own9, x, h, k, C, 1n+p2, q, run, run, {==},
        leaf.lifted(own9, q, x, fine, h, live0, room, vs, good, few, k, p2, sum, u, g2, g1, w, v, c, lift(own9, x, fine, h, room, m, vs, good, few, fl, j, ej, c, live, after, Re.Tree.of(u), v, hv, st2))))

def low.exp(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n16()), +j: Nat, +ej: {Me9.Here.hp(h) == 8n+j : Nat}, +c: Ss.Here, +ls: List<&2, Nt.Wd>, get: {Nt.Wds.get(ls, 1n) == Some{Nt.Wd.adr{Me9.Here.hp(h)}} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(SsQ.Here.state(own9, c), Nt.Exp.op{Nt.Op.minus{}, Rt.L(1n), Rt.N(Sl.Row.most())}, ls) == Some{Nt.Wd.adr{j}} : Maybe<&2, Nt.Wd>}:
  RkQ.exp.op(own9, c, Nt.Op.minus{}, Rt.L(1n), Rt.N(Sl.Row.most()), ls, Nt.Wd.adr{Me9.Here.hp(h)}, Nt.Wd.num{Sl.Row.most()}, Some{Nt.Wd.adr{j}}, RkQ.exp.loc(own9, c, 1n, ls, Nt.Wd.adr{Me9.Here.hp(h)}, get), RkQ.exp.imm(own9, c, Nt.Wd.num{Sl.Row.most()}, ls),
    (%K.sub.zero(j) : {Nt.Op.run(Nt.Op.minus{}, Nt.Wd.adr{Me9.Here.hp(h)}, Nt.Wd.num{Sl.Row.most()}) == Some{Nt.Wd.adr{_}} : Maybe<&2, Nt.Wd>}; %Equal.sym(Nat, Me9.Here.hp(h), 8n+j, ej) : {Nt.Op.run(Nt.Op.minus{}, Nt.Wd.adr{_}, Nt.Wd.num{Sl.Row.most()}) == Some{Nt.Wd.adr{Nat.sub(j, 0n)}} : Maybe<&2, Nt.Wd>};
      O.minus(8n+j, 8n, K.le.of_zero(j), (%Equal.sym(Nat, Nat.sub(j, 0n), j, K.sub.zero(j)) : {Nt.Nat.fits(_) == True{} : Bool}; top.fits(own9, x, fine, h, live0, room, j, (%Equal.sym(Nat, Me9.Here.hp(h), 8n+j, ej) : Gc.Le(j, Nat.add(Nu.n16(), _)); L.le.up(Nu.n24(), j)))))))

def leaf.call(+own9: Ow.Own, n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n16()), +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(Fl.Val.length(vs), 15n), +fl: Filled(own9, x, h, m, Me9.Here.top(h), vs), +k: List<&2, Word(8n)>, +p2: Nat, +sum: {Nat.add(Fl.Val.length(vs), 1n+p2) == 15n : Nat}, +u: Fl.Val, +g2: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.nil{}}, Re.Place.fields{})), +g1: Ss.T(Re.Val.is_good(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}, Re.Place.fields{})), +w: Nt.Wd,
  +d: Bool, +f: Ah.Flat(Gc.Tree.cell{Nd.Leaf(), d, Nd.One(Re.Tree.of(u))}, m, w), +j: Nat, +ej: {Me9.Here.hp(h) == 8n+j : Nat}, +live: SsQTz.Here.live(own9, x, Me9.At(h, m, j)), +rm: Ss.Here.room(Me9.At(h, m, j), Nu.n24())) ->
  Packed(own9, x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}})), Me9.Bound(x, 1n+p2), n, Nt.Ins.run(n, Me9.Fields.leaf.call(), Me9.Args(w, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), SsQ.Here.state(own9, Me9.At(h, m, j)), Ss.Fix.fs(x))):
  match n:
    case 0n:
      Inl{({==}, {==})}
    case 1n+(+q):
      +hj = Me9.At(h, m, j)
      +ls = Me9.Args(w, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}))
      +r = SsQ.Helper.run(own9, x, q, Sl.Rt.leaf(), [w], hj)
      packed.eq(own9, x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}})), Me9.Bound(x, 1n+p2), 1n+q, Nt.Ins.run(1n+q, Me9.Fields.leaf.call(), ls, SsQ.Here.state(own9, hj), Ss.Fix.fs(x)), Me9.Leaf.after(x, 1n+q, ls, r),
        Sr.run.call(q, Sl.Rt.leaf(), [Rt.L(0n)], Me9.Fields.back.leaf(), ls, SsQ.Here.state(own9, hj), Ss.Fix.fs(x), [w], r, RkQ.exps.con(own9, hj, Rt.L(0n), Nil{}, ls, w, Nil{}, RkQ.exp.loc(own9, hj, 0n, ls, w, {==}), RkQ.exps.nil(own9, hj, ls)), {==}),
        leaf.then(own9, q, x, fine, h, live0, room, m, vs, good, few, fl, k, p2, sum, u, g2, g1, w, j, ej, r, NdQTz.leaf.clear(own9, x, fine, hj, live, Sh.room.less(hj, 8n, Nu.n16(), rm), d, Re.Tree.of(u), w, (%Me9.mem.at(h, m, j) : Ah.Flat(Gc.Tree.cell{Nd.Leaf(), d, Nd.One(Re.Tree.of(u))}, _, w); f), q)))

def leaf.run(+own9: Ow.Own, +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n16()), +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(Fl.Val.length(vs), 15n), +fl: Filled(own9, x, h, m, Me9.Here.top(h), vs), +k: List<&2, Word(8n)>, +p2: Nat, +sum: {Nat.add(Fl.Val.length(vs), 1n+p2) == 15n : Nat}, +u: Fl.Val, +g2: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.nil{}}, Re.Place.fields{})), +w: Nt.Wd,
  +d: Bool, +f: Ah.Flat(Gc.Tree.cell{Nd.Leaf(), d, Nd.One(Re.Tree.of(u))}, m, w), low: Low(own9, x, h, m)) ->
  Packed(own9, x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}})), Me9.Bound(x, 1n+p2), n, MeTz.Runs(own9, x, n, Me9.Fields.leaf(), Me9.Args(w, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h)))):
  (+j, (+ej, (+live, rm))) = low
  +c = Me9.At(h, m, Me9.Here.top(h))
  +ls = Me9.Args(w, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}))
  +fs = Ss.Fix.fs(x)
  packed.eq(own9, x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}})), Me9.Bound(x, 1n+p2), n, MeTz.Runs(own9, x, n, Me9.Fields.leaf(), ls, c), Nt.Ins.run(n, Me9.Fields.leaf.call(), ls, SsQ.Here.state(own9, Me9.At(h, m, j)), fs),
    Equal.trans(Nt.Res, MeTz.Runs(own9, x, n, Me9.Fields.leaf(), ls, c), Nt.Ins.run(n, Me9.Fields.leaf.call(), ls, Nt.State.set(SsQ.Here.state(own9, c), Nt.Reg.hp(), Nt.Wd.adr{j}), fs), Nt.Ins.run(n, Me9.Fields.leaf.call(), ls, SsQ.Here.state(own9, Me9.At(h, m, j)), fs),
      Rk.run.set(n, Nt.Reg.hp(), Nt.Exp.op{Nt.Op.minus{}, Rt.L(1n), Rt.N(Sl.Row.most())}, Me9.Fields.leaf.call(), ls, SsQ.Here.state(own9, c), fs, Nt.Wd.adr{j}, low.exp(own9, x, fine, h, live0, room, j, ej, c, ls, {==})),
      Equal.cong(Nt.State, Nt.Res, s => Nt.Ins.run(n, Me9.Fields.leaf.call(), ls, s, fs), Nt.State.set(SsQ.Here.state(own9, c), Nt.Reg.hp(), Nt.Wd.adr{j}), SsQ.Here.state(own9, Me9.At(h, m, j)), MeTz.set.hp(own9, h, m, Me9.Here.top(h), j))),
    leaf.call(own9, n, x, fine, h, live0, room, m, vs, good, few, fl, k, p2, sum, u, g2, K.and.i(True{}, Re.Val.is_good(Fl.Val.con{u, Fl.Val.nil{}}, Re.Place.fields{}), {==}, g2), w, d, f, j, ej, live, rm))

def ctor.call(+own9: Ow.Own, n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n16()), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(own9, x, h, m, Me9.Here.top(h), vs), +p2: Nat, +sum: {Nat.add(Fl.Val.length(vs), 1n+p2) == 15n : Nat}, +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), +gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +other: {Ss.Is.pair(v) == False{} : Bool}, +hw: SsQ.Here.holds(own9, Me9.At(h, m, Me9.Here.top(h)), Re.Tree.of(v), Sv.Val.word(v, a)), +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +ev: {Fl.Val.view(v) == Some{Fl.View{k2, vs2}} : Maybe<&2, Fl.View>}, +no: {Rs.Is.one(Sv.Val.word(v, a)) == False{} : Bool},
  way: {MeTz.Fields(own9, x, n, Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))) == MeTz.Runs(own9, x, n, Me9.Fields.call(), Me9.Args(Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))) : Nt.Res}) -> Packed(own9, x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{k2}, vs2}), 1n+p2), Fl.Val.con{Fl.Val.lab{k2}, vs2})), Me9.Bound(x, 1n+p2), n, MeTz.Fields(own9, x, n, Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))):
  match n way:
    case 0n w0:
      Inl{(w0, {==})}
    case 1n+(+q) +w1:
      +some = K.le.trans(Fl.Val.length(vs), 1n+Fl.Val.length(vs), 15n, K.le.succ(Fl.Val.length(vs), Fl.Val.length(vs), K.le.refl(Fl.Val.length(vs))), Me9.few.of(Fl.Val.length(vs), p2, sum))
      ctor.after(own9, q, x, fine, h, live0, room, k, m, vs, good, k2, vs2, (%ev : Ss.T(Sg.Fields.good(_)); Sg.view.good(v, gv)), p2, sum, Sv.Val.word(v, a), w1, gone.run(own9, x, fine, h, live0, room, m, vs, good, some, fl, v, a, term, gv, other, hw, k2, vs2, ev, no, q))

def ctor.leaf(+own9: Ow.Own, +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n16()), +base: Base(own9, x, h), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(own9, x, h, m, Me9.Here.top(h), vs), +p2: Nat, +sum: {Nat.add(Fl.Val.length(vs), 1n+p2) == 15n : Nat}, +v: Fl.Val, +a: Sv.Ad, +gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +ev: {Fl.Val.view(v) == Some{Fl.View{k2, vs2}} : Maybe<&2, Fl.View>}, +way: {MeTz.Fields(own9, x, n, Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))) == MeTz.Runs(own9, x, n, Me9.Fields.leaf(), Me9.Args(Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))) : Nt.Res}, l: Me9.Leafy(v, Sv.Val.word(v, a), Sf.Here.mem(Me9.At(h, m, Me9.Here.top(h))))) -> Packed(own9, x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{k2}, vs2}), 1n+p2), Fl.Val.con{Fl.Val.lab{k2}, vs2})), Me9.Bound(x, 1n+p2), n, MeTz.Fields(own9, x, n, Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))):
  (+u, (+d, (+ve, +f))) = l
  +w = Sv.Val.word(v, a)
  +some = {K.le.trans(Fl.Val.length(vs), 1n+Fl.Val.length(vs), 15n, K.le.succ(Fl.Val.length(vs), Fl.Val.length(vs), K.le.refl(Fl.Val.length(vs))), Me9.few.of(Fl.Val.length(vs), p2, sum)) : Gc.Le(Fl.Val.length(vs), 15n)}
  +g2 = {(%ve : Ss.T(Sg.Fields.good(_)); Sg.view.good(v, gv)) : Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.nil{}}, Re.Place.fields{}))}
  +eq = {Equal.cong(Maybe<&2, Fl.View>, Fl.Val, y => Me9.View.all(y), Some{Fl.View{k2, vs2}}, Some{Fl.View{Sl.Name.leaf(), Fl.Val.con{u, Fl.Val.nil{}}}}, Equal.trans(Maybe<&2, Fl.View>, Some{Fl.View{k2, vs2}}, Fl.Val.view(v), Some{Fl.View{Sl.Name.leaf(), Fl.Val.con{u, Fl.Val.nil{}}}}, Equal.sym(Maybe<&2, Fl.View>, Fl.Val.view(v), Some{Fl.View{k2, vs2}}, ev), ve)) : {Fl.Val.con{Fl.Val.lab{k2}, vs2} == Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}} : Fl.Val}}
  %Equal.sym(Fl.Val, Fl.Val.con{Fl.Val.lab{k2}, vs2}, Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}, eq) : Packed(own9, x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(_), 1n+p2), _)), Me9.Bound(x, 1n+p2), n, MeTz.Fields(own9, x, n, Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))))
  packed.eq(own9, x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}})), Me9.Bound(x, 1n+p2), n, MeTz.Fields(own9, x, n, Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))), MeTz.Runs(own9, x, n, Me9.Fields.leaf(), Me9.Args(Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))), way,
    leaf.run(own9, n, x, fine, h, live0, room, m, vs, good, some, fl, k, p2, sum, u, g2, w, d, (%Equal.sym(List<&2, Nt.Wd>, m, Sf.Here.mem(Me9.At(h, m, Me9.Here.top(h))), Me9.mem.at(h, m, Me9.Here.top(h))) : Ah.Flat(Gc.Tree.cell{Nd.Leaf(), d, Nd.One(Re.Tree.of(u))}, _, w); f), low.of(own9, x, h, m, vs, fl, base)))

def ctor.run(+own9: Ow.Own, +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n16()), +base: Base(own9, x, h), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(own9, x, h, m, Me9.Here.top(h), vs), +p2: Nat, +sum: {Nat.add(Fl.Val.length(vs), 1n+p2) == 15n : Nat}, +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), +gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +other: {Ss.Is.pair(v) == False{} : Bool}, +hw: SsQ.Here.holds(own9, Me9.At(h, m, Me9.Here.top(h)), Re.Tree.of(v), Sv.Val.word(v, a)), +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +ev: {Fl.Val.view(v) == Some{Fl.View{k2, vs2}} : Maybe<&2, Fl.View>}, +to: {MeTz.Fields(own9, x, n, Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))) == MeTz.Runs(own9, x, n, Me9.Fields.open(), Me9.Args(Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))) : Nt.Res}, o: MeTz.Way(own9, x, n, Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))) -> Packed(own9, x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{k2}, vs2}), 1n+p2), Fl.Val.con{Fl.Val.lab{k2}, vs2})), Me9.Bound(x, 1n+p2), n, MeTz.Fields(own9, x, n, Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))):
  match o:
    case Inl{Tuple{+no, e}}:
      ctor.call(own9, n, x, fine, h, live0, room, k, m, vs, good, fl, p2, sum, v, a, term, gv, other, hw, k2, vs2, ev, no, Equal.trans(Nt.Res, MeTz.Fields(own9, x, n, Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))), MeTz.Runs(own9, x, n, Me9.Fields.open(), Me9.Args(Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))), MeTz.Runs(own9, x, n, Me9.Fields.call(), Me9.Args(Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))), to, e))
    case Inr{Tuple{+one, e}}:
      ctor.leaf(own9, n, x, fine, h, live0, room, base, k, m, vs, good, fl, p2, sum, v, a, gv, k2, vs2, ev, Equal.trans(Nt.Res, MeTz.Fields(own9, x, n, Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))), MeTz.Runs(own9, x, n, Me9.Fields.open(), Me9.Args(Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))), MeTz.Runs(own9, x, n, Me9.Fields.leaf(), Me9.Args(Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))), to, e), MeTz.leafy(own9, v, a, Me9.At(h, m, Me9.Here.top(h)), term, gv, other, hw, one))

def other.more(+own9: Ow.Own, c: Maybe<&2, Fl.View>, +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n16()), +base: Base(own9, x, h), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(own9, x, h, m, Me9.Here.top(h), vs), +p2: Nat, +sum: {Nat.add(Fl.Val.length(vs), 1n+p2) == 15n : Nat}, +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), +gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +other: {Ss.Is.pair(v) == False{} : Bool}, +hw: SsQ.Here.holds(own9, Me9.At(h, m, Me9.Here.top(h)), Re.Tree.of(v), Sv.Val.word(v, a)), +ev: {Fl.Val.view(v) == c : Maybe<&2, Fl.View>}, +h1: {Nt.Test.run(Nt.Test.lab{Me9.Unit.name()}, Sv.Val.word(v, a), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>},
  h5: {Nt.Test.run(Nt.Test.is_ctor{}, Sv.Val.word(v, a), Nt.Wd.none{}) == Some{Me9.Is.some(c)} : Maybe<&2, Bool>}) -> Packed(own9, x, h, k, Me9.Total(vs, Fl.Fields.view(c, 1n+p2)), Me9.Bound(x, 1n+p2), n, MeTz.Fields(own9, x, n, Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))):
  match c h5:
    case None{} g5:
      odd.packed(own9, n, x, h, live0, room, k, m, Me9.Here.top(h), vs, fl, Me9.Bound(x, 1n+p2), MeTz.Fields(own9, x, n, Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))), MeTz.fields.none(own9, x, n, Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)), h1, M.ne.lt(Fl.Val.length(vs), 15n, Me9.few.of(Fl.Val.length(vs), p2, sum)), Me9.quan.no(v, Bk.Quan.Q1{}, a, term, other), Me9.quan.no(v, Bk.Quan.Q2{}, a, term, other), g5))
    case Some{Fl.View{+k2, +vs2}} g5:
      %Equal.sym(Bool, Nat.is_lt(Fl.Val.length(vs2), 1n+p2), Nat.is_le(1n+Fl.Val.length(vs2), 1n+p2), Me9.lt.is(Fl.Val.length(vs2), 1n+p2)) : Packed(own9, x, h, k, Me9.Total(vs, Fl.Fields.ctor(_, Fl.Val.con{Fl.Val.lab{k2}, vs2})), Me9.Bound(x, 1n+p2), n, MeTz.Fields(own9, x, n, Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))))
      ctor.run(own9, n, x, fine, h, live0, room, base, k, m, vs, good, fl, p2, sum, v, a, term, gv, other, hw, k2, vs2, ev, MeTz.fields.ctor(own9, x, n, Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)), h1, M.ne.lt(Fl.Val.length(vs), 15n, Me9.few.of(Fl.Val.length(vs), p2, sum)), Me9.quan.no(v, Bk.Quan.Q1{}, a, term, other), Me9.quan.no(v, Bk.Quan.Q2{}, a, term, other), g5),
        MeTz.open.way(own9, Sv.Val.word(v, a), Me9.Is.leaf(v), x, n, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)), Sk.known(v, a, term), Sk.test.exact(v, Sl.Name.leaf(), 1n, a, term)))

def other.at(+own9: Ow.Own, p: Nat, c: Maybe<&2, Fl.View>, +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n16()), +base: Base(own9, x, h), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(own9, x, h, m, Me9.Here.top(h), vs), +sum: {Nat.add(Fl.Val.length(vs), p) == 15n : Nat}, +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), +gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +label: {Sv.Is.label(v) == False{} : Bool}, +other: {Ss.Is.pair(v) == False{} : Bool}, +hw: SsQ.Here.holds(own9, Me9.At(h, m, Me9.Here.top(h)), Re.Tree.of(v), Sv.Val.word(v, a)), +ev: {Fl.Val.view(v) == c : Maybe<&2, Fl.View>}) -> Packed(own9, x, h, k, Me9.Total(vs, Fl.Fields.view(c, p)), Me9.Bound(x, p), n, MeTz.Fields(own9, x, n, Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))):
  match p c:
    case 0n Some{Fl.View{+k2, +vs2}}:
      +h1 = Equal.trans(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.lab{Me9.Unit.name()}, Sv.Val.word(v, a), Nt.Wd.none{}), Some{Sv.Is.lab(v, Me9.Unit.name())}, Some{False{}}, Sv.test.lab(v, Me9.Unit.name(), a, Nt.Wd.none{}, term), Equal.cong(Bool, Maybe<&2, Bool>, b => Some{b}, Sv.Is.lab(v, Me9.Unit.name()), False{}, Me9.lab.no(v, Me9.Unit.name(), label)))
      %Equal.sym(Bool, Nat.is_lt(Fl.Val.length(vs2), 0n), False{}, K.lt.none(Fl.Val.length(vs2))) : Packed(own9, x, h, k, Me9.Total(vs, Fl.Fields.ctor(_, Fl.Val.con{Fl.Val.lab{k2}, vs2})), Me9.Bound(x, 0n), n, MeTz.Fields(own9, x, n, Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))))
      odd.packed(own9, n, x, h, live0, room, k, m, Me9.Here.top(h), vs, fl, Me9.Bound(x, 0n), MeTz.Fields(own9, x, n, Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))), MeTz.fields.full(own9, x, n, Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)), h1, Me9.full.of(Fl.Val.length(vs), sum)))
    case 0n None{}:
      +h1 = Equal.trans(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.lab{Me9.Unit.name()}, Sv.Val.word(v, a), Nt.Wd.none{}), Some{Sv.Is.lab(v, Me9.Unit.name())}, Some{False{}}, Sv.test.lab(v, Me9.Unit.name(), a, Nt.Wd.none{}, term), Equal.cong(Bool, Maybe<&2, Bool>, b => Some{b}, Sv.Is.lab(v, Me9.Unit.name()), False{}, Me9.lab.no(v, Me9.Unit.name(), label)))
      odd.packed(own9, n, x, h, live0, room, k, m, Me9.Here.top(h), vs, fl, Me9.Bound(x, 0n), MeTz.Fields(own9, x, n, Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))), MeTz.fields.full(own9, x, n, Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)), h1, Me9.full.of(Fl.Val.length(vs), sum)))
    case 1n+(+p2) +c1:
      +h1 = Equal.trans(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.lab{Me9.Unit.name()}, Sv.Val.word(v, a), Nt.Wd.none{}), Some{Sv.Is.lab(v, Me9.Unit.name())}, Some{False{}}, Sv.test.lab(v, Me9.Unit.name(), a, Nt.Wd.none{}, term), Equal.cong(Bool, Maybe<&2, Bool>, b => Some{b}, Sv.Is.lab(v, Me9.Unit.name()), False{}, Me9.lab.no(v, Me9.Unit.name(), label)))
      +h5 = Equal.trans(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.is_ctor{}, Sv.Val.word(v, a), Nt.Wd.none{}), Some{Sv.Is.ctor(v)}, Some{Me9.Is.some(c1)}, Sv.test.is_ctor(v, a, Nt.Wd.none{}, term),
        Equal.cong(Bool, Maybe<&2, Bool>, b => Some{b}, Sv.Is.ctor(v), Me9.Is.some(c1), Equal.trans(Bool, Sv.Is.ctor(v), Me9.Is.some(Fl.Val.view(v)), Me9.Is.some(c1), Me9.ctor.view(v, term), Equal.cong(Maybe<&2, Fl.View>, Bool, o => Me9.Is.some(o), Fl.Val.view(v), c1, ev))))
      other.more(own9, c1, n, x, fine, h, live0, room, base, k, m, vs, good, fl, p2, sum, v, a, term, gv, other, hw, ev, h1, h5)

def lab.run(+own9: Ow.Own, b: Bool, p: Nat, +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n16()), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(own9, x, h, m, Me9.Here.top(h), vs), +sum: {Nat.add(Fl.Val.length(vs), p) == 15n : Nat}, +k0: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(k0, Me9.Unit.name()) == b : Bool}) -> Packed(own9, x, h, k, Me9.Total(vs, Fl.Fields.end(b)), Me9.Bound(x, p), n, MeTz.Fields(own9, x, n, Nt.Wd.lab{k0}, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))):
  match b p:
    case True{} +p0:
      end.run(own9, n, x, fine, h, live0, room, k, m, Me9.Here.top(h), vs, good, fl, Me9.all.of(Fl.Val.length(vs), p0, sum), Me9.Bound(x, p0), Nt.Wd.lab{k0}, Equal.cong(Bool, Maybe<&2, Bool>, o => Some{o}, Sd.Name.is_eq(k0, Me9.Unit.name()), True{}, e))
    case False{} 0n:
      odd.packed(own9, n, x, h, live0, room, k, m, Me9.Here.top(h), vs, fl, Me9.Bound(x, 0n), MeTz.Fields(own9, x, n, Nt.Wd.lab{k0}, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))), MeTz.fields.full(own9, x, n, Nt.Wd.lab{k0}, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)), Equal.cong(Bool, Maybe<&2, Bool>, o => Some{o}, Sd.Name.is_eq(k0, Me9.Unit.name()), False{}, e), Me9.full.of(Fl.Val.length(vs), sum)))
    case False{} 1n+(+p2):
      odd.packed(own9, n, x, h, live0, room, k, m, Me9.Here.top(h), vs, fl, Me9.Bound(x, 1n+p2), MeTz.Fields(own9, x, n, Nt.Wd.lab{k0}, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))), MeTz.fields.none(own9, x, n, Nt.Wd.lab{k0}, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)), Equal.cong(Bool, Maybe<&2, Bool>, o => Some{o}, Sd.Name.is_eq(k0, Me9.Unit.name()), False{}, e), M.ne.lt(Fl.Val.length(vs), 15n, Me9.few.of(Fl.Val.length(vs), p2, sum)), {==}, {==}, {==}))

def fields.other(+own9: Ow.Own, +p0: Nat, +v0: Fl.Val, +a: Sv.Ad, +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n16()), +base: Base(own9, x, h), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(own9, x, h, m, Me9.Here.top(h), vs), +sum: {Nat.add(Fl.Val.length(vs), p0) == 15n : Nat}, +term: Ss.T(Fl.Val.is_term(v0)), +gv: Ss.T(Re.Val.is_good(v0, Re.Place.value{})), +hw: SsQ.Here.holds(own9, Me9.At(h, m, Me9.Here.top(h)), Re.Tree.of(v0), Sv.Val.word(v0, a)), +lb: {Sv.Is.label(v0) == False{} : Bool}, +ot: {Ss.Is.pair(v0) == False{} : Bool}) -> Packed(own9, x, h, k, Me9.Total(vs, Fl.Val.fields(p0, v0)), Me9.Bound(x, p0), n, MeTz.Fields(own9, x, n, Sv.Val.word(v0, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))):
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.fields(p0, v0), Fl.Fields.view(Fl.Val.view(v0), p0), Me9.fields.view(p0, v0, lb, ot)) : Packed(own9, x, h, k, Me9.Total(vs, _), Me9.Bound(x, p0), n, MeTz.Fields(own9, x, n, Sv.Val.word(v0, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))))
  other.at(own9, p0, Fl.Val.view(v0), n, x, fine, h, live0, room, base, k, m, vs, good, fl, sum, v0, a, term, gv, lb, ot, hw, {==})

def fields.at(+own9: Ow.Own, p: Nat, v: Fl.Val, +a: Sv.Ad, +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n16()), +base: Base(own9, x, h), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(own9, x, h, m, Me9.Here.top(h), vs), +sum: {Nat.add(Fl.Val.length(vs), p) == 15n : Nat}, +term: Ss.T(Fl.Val.is_term(v)), +gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +hw: SsQ.Here.holds(own9, Me9.At(h, m, Me9.Here.top(h)), Re.Tree.of(v), Sv.Val.word(v, a))) -> Packed(own9, x, h, k, Me9.Total(vs, Fl.Val.fields(p, v)), Me9.Bound(x, p), n, MeTz.Fields(own9, x, n, Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))):
  match p v:
    case 0n Fl.Val.lab{+k0}: lab.run(own9, Sd.Name.is_eq(k0, Me9.Unit.name()), 0n, n, x, fine, h, live0, room, k, m, vs, good, fl, sum, k0, {==})
    case 1n+(+p1) Fl.Val.lab{+k0}: lab.run(own9, Sd.Name.is_eq(k0, Me9.Unit.name()), 1n+p1, n, x, fine, h, live0, room, k, m, vs, good, fl, sum, k0, {==})
    case 0n Fl.Val.tup{+q0, +a0, +b0}:
      odd.packed(own9, n, x, h, live0, room, k, m, Me9.Here.top(h), vs, fl, Me9.Bound(x, 0n), MeTz.Fields(own9, x, n, Sv.Val.word(Fl.Val.tup{q0, a0, b0}, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))), MeTz.fields.full(own9, x, n, Sv.Val.word(Fl.Val.tup{q0, a0, b0}, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)), {==}, Me9.full.of(Fl.Val.length(vs), sum)))
    case 1n+(+p1) Fl.Val.tup{Bk.Quan.Q0{}, +a0, +b0}:
      odd.packed(own9, n, x, h, live0, room, k, m, Me9.Here.top(h), vs, fl, Me9.Bound(x, 1n+p1), MeTz.Fields(own9, x, n, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q0{}, a0, b0}, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))), MeTz.fields.none(own9, x, n, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q0{}, a0, b0}, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)), {==}, M.ne.lt(Fl.Val.length(vs), 15n, Me9.few.of(Fl.Val.length(vs), p1, sum)), {==}, {==}, {==}))
    case 1n+(+p1) Fl.Val.tup{Bk.Quan.Q1{}, +a0, +b0}:
      %Me9.total.map(Fl.Val.fields(p1, b0), vs, a0, good) : Packed(own9, x, h, k, _, Me9.Bound(x, 1n+p1), n, MeTz.Fields(own9, x, n, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0}, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))))
      pair.step(own9, n, x, fine, h, live0, room, k, m, vs, good, fl, Me9.few.of(Fl.Val.length(vs), p1, sum), Bk.Quan.Q1{}, a0, b0, Me9.tup.a(a0, b0, gv), Me9.tup.ga(a0, b0, gv), Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0}, a), hw, Me9.Bound(x, p1), Me9.Total(Fl.Val.snoc(vs, a0), Fl.Val.fields(p1, b0)),
        MeTz.fields.one(own9, x, n, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0}, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)), {==}, M.ne.lt(Fl.Val.length(vs), 15n, Me9.few.of(Fl.Val.length(vs), p1, sum)), {==}),
        +q => +m2 => +t2 => +h2 => +fl2 => MeTz.by.word(own9, b0, t2, Me9.At(h, m2, Me9.Here.top(h)), w => Packed(own9, x, h, k, Me9.Total(Fl.Val.snoc(vs, a0), Fl.Val.fields(p1, b0)), Me9.Bound(x, p1), q, MeTz.Fields(own9, x, q, w, Me9.Here.hp(h), Fl.Val.length(Fl.Val.snoc(vs, a0)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, a0), True{}), Me9.At(h, m2, Me9.Here.top(h)))), SvQ.tree.word(own9, Re.Tree.of(b0), Me9.At(h, m2, Me9.Here.top(h)), t2, Sp.tree.value(b0), h2), h2,
          +j => +hj => fields.at(own9, p1, b0, j, q, x, fine, h, live0, room, base, k, m2, Fl.Val.snoc(vs, a0), Me9.snoc.good(vs, a0, good, K.and.i(Fl.Val.is_term(a0) && Re.Val.is_good(a0, Re.Place.value{}), True{}, K.and.i(Fl.Val.is_term(a0), Re.Val.is_good(a0, Re.Place.value{}), Me9.tup.a(a0, b0, gv), Me9.tup.ga(a0, b0, gv)), {==})), fl2, Me9.sum.next(vs, a0, good, p1, sum), Me9.tup.b(a0, b0, gv), Me9.tup.gb(a0, b0, gv), hj)))
    case 1n+(+p1) Fl.Val.tup{Bk.Quan.Q2{}, +a0, +b0}:
      %Me9.total.map(Fl.Val.fields(p1, b0), vs, a0, good) : Packed(own9, x, h, k, _, Me9.Bound(x, 1n+p1), n, MeTz.Fields(own9, x, n, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q2{}, a0, b0}, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))))
      pair.step(own9, n, x, fine, h, live0, room, k, m, vs, good, fl, Me9.few.of(Fl.Val.length(vs), p1, sum), Bk.Quan.Q2{}, a0, b0, Me9.tup.a(a0, b0, gv), Me9.tup.ga(a0, b0, gv), Sv.Val.word(Fl.Val.tup{Bk.Quan.Q2{}, a0, b0}, a), hw, Me9.Bound(x, p1), Me9.Total(Fl.Val.snoc(vs, a0), Fl.Val.fields(p1, b0)),
        MeTz.fields.two(own9, x, n, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q2{}, a0, b0}, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)), {==}, M.ne.lt(Fl.Val.length(vs), 15n, Me9.few.of(Fl.Val.length(vs), p1, sum)), {==}, {==}),
        +q => +m2 => +t2 => +h2 => +fl2 => MeTz.by.word(own9, b0, t2, Me9.At(h, m2, Me9.Here.top(h)), w => Packed(own9, x, h, k, Me9.Total(Fl.Val.snoc(vs, a0), Fl.Val.fields(p1, b0)), Me9.Bound(x, p1), q, MeTz.Fields(own9, x, q, w, Me9.Here.hp(h), Fl.Val.length(Fl.Val.snoc(vs, a0)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, a0), True{}), Me9.At(h, m2, Me9.Here.top(h)))), SvQ.tree.word(own9, Re.Tree.of(b0), Me9.At(h, m2, Me9.Here.top(h)), t2, Sp.tree.value(b0), h2), h2,
          +j => +hj => fields.at(own9, p1, b0, j, q, x, fine, h, live0, room, base, k, m2, Fl.Val.snoc(vs, a0), Me9.snoc.good(vs, a0, good, K.and.i(Fl.Val.is_term(a0) && Re.Val.is_good(a0, Re.Place.value{}), True{}, K.and.i(Fl.Val.is_term(a0), Re.Val.is_good(a0, Re.Place.value{}), Me9.tup.a(a0, b0, gv), Me9.tup.ga(a0, b0, gv)), {==})), fl2, Me9.sum.next(vs, a0, good, p1, sum), Me9.tup.b(a0, b0, gv), Me9.tup.gb(a0, b0, gv), hj)))
    case +p0 Fl.Val.rfl{}: fields.other(own9, p0, Fl.Val.rfl{}, a, n, x, fine, h, live0, room, base, k, m, vs, good, fl, sum, term, gv, hw, {==}, {==})
    case +p0 Fl.Val.opq{}: fields.other(own9, p0, Fl.Val.opq{}, a, n, x, fine, h, live0, room, base, k, m, vs, good, fl, sum, term, gv, hw, {==}, {==})
    case +p0 Fl.Val.ctor{+k0, +vs0}: fields.other(own9, p0, Fl.Val.ctor{k0, vs0}, a, n, x, fine, h, live0, room, base, k, m, vs, good, fl, sum, term, gv, hw, {==}, {==})
    case +p0 Fl.Val.nat{+n0}: fields.other(own9, p0, Fl.Val.nat{n0}, a, n, x, fine, h, live0, room, base, k, m, vs, good, fl, sum, term, gv, hw, {==}, {==})
    case +p0 Fl.Val.u32{+u0}: fields.other(own9, p0, Fl.Val.u32{u0}, a, n, x, fine, h, live0, room, base, k, m, vs, good, fl, sum, term, gv, hw, {==}, {==})
    case +p0 Fl.Val.word{+n0, +w0}: fields.other(own9, p0, Fl.Val.word{n0, w0}, a, n, x, fine, h, live0, room, base, k, m, vs, good, fl, sum, term, gv, hw, {==}, {==})
    case +p0 Fl.Val.fun{+f0, +vs0}: fields.other(own9, p0, Fl.Val.fun{f0, vs0}, a, n, x, fine, h, live0, room, base, k, m, vs, good, fl, sum, term, gv, hw, {==}, {==})
    case +p0 Fl.Val.exp{+f0, +vs0}: fields.other(own9, p0, Fl.Val.exp{f0, vs0}, a, n, x, fine, h, live0, room, base, k, m, vs, good, fl, sum, term, gv, hw, {==}, {==})
    case +p0 Fl.Val.odd{+k0}: K.ff(Packed(own9, x, h, k, Me9.Total(vs, Fl.Val.fields(p0, Fl.Val.odd{k0})), Me9.Bound(x, p0), n, MeTz.Fields(own9, x, n, Sv.Val.word(Fl.Val.odd{k0}, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))), term)
    case +p0 Fl.Val.nil{}: K.ff(Packed(own9, x, h, k, Me9.Total(vs, Fl.Val.fields(p0, Fl.Val.nil{})), Me9.Bound(x, p0), n, MeTz.Fields(own9, x, n, Sv.Val.word(Fl.Val.nil{}, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))), term)
    case +p0 Fl.Val.con{+a0, +b0}: K.ff(Packed(own9, x, h, k, Me9.Total(vs, Fl.Val.fields(p0, Fl.Val.con{a0, b0})), Me9.Bound(x, p0), n, MeTz.Fields(own9, x, n, Sv.Val.word(Fl.Val.con{a0, b0}, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))), term)
