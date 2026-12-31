# rt_fields.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ./sim_spec.bend as SsQ
import ../../../Flow/impl.bend as Fl
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Native/impl.bend as Nt
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Runtime/proofs/arr_hold.bend as Ah
import ../rel.bend as Re
import ../rt_fields.bend as Me9
import ./sim_heap.bend as ShQ
import ../../../../Shared/proofs/kit.bend as K
import ../../../Runtime/proofs/gc_lin.bend as L
import ../rt_links.bend as Rl
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../Runtime/impl.bend as Rt
import ../rt_kit.bend as Rk
import ../../../Flow/spec.bend as Fs
import ../../../Runtime/proofs/gc_mem.bend as M
import ../../../Runtime/proofs/gc_alive.bend as Al
import ../sim_heap.bend as Sh
import ../../../Runtime/proofs/gc_fits.bend as Ft
import ../../../Runtime/proofs/gc_ensure.bend as En
import ../sim_pt.bend as Sp
import ../sim_val.bend as Sv
import ../../../../Book/impl.bend as Bk
import ../../../Flow/proofs/view.bend as Fv
import ../rt_split.bend as Rs
import ./rt_links.bend as RlQ
import ../../../Runtime/proofs/gc_layout.bend as Y
import ./rt_split.bend as RsQ
import ../sim_node.bend as Nd
import ../../impl.bend as Sl
import ../sim_good.bend as Sg
import ../../../Runtime/proofs/gc_ops.bend as O
import ./sim_node.bend as NdQ
import ../sim_run.bend as Sr
import ../sim_flat.bend as Sf
import ../sim_seen.bend as Sk
import ../../../../Shared/shared.bend as Sd
import ./sim_pt.bend as SpQ
import ./sim_open.bend as OpQ
import ./sim_flat.bend as SfQ
import ./rt_kit.bend as RkQ

def Filled(+x: Ss.Fix, h: Ss.Here, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val) -> Data:
  match h:
    case Ss.Here{+m0, +r, +g, +new, +old}:
      Gc.And(SsQ.Here.live(x, Ss.Here{m, Hp.Regs.at(r, e), g, new, old}), Gc.And(Ah.Keeps(m0, new, old, m, new, old), Ah.Holds.list(Re.Val.tree(vs, True{}), m, new, old, Gc.Regs.hp(r))))

def Fill(+x: Ss.Fix, +h: Ss.Here, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +u: Fl.Val, +v: Nt.Wd) -> Data:
  +a = Nat.add(Fl.Val.length(vs), Me9.Here.hp(h))
  +n = Nt.Mem.put([v], m, a)
  Gc.And({Nt.State.store(Ss.Here.state(Me9.At(h, m, e)), a, v) == Some{Ss.Here.state(Me9.At(h, n, e))} : Maybe<&2, Nt.State>}, Gc.And(Filled(x, h, n, e, Fl.Val.snoc(vs, u)), Me9.Same(h, m, n)))

def fill.at(+y: Rt.Layout, +layout: Al.Fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +fit: Al.Fit(y, Al.Top(g), r, new, old), +room: Gc.Regs.room(r, Nu.n16()),
  +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +u: Fl.Val, +v: Nt.Wd, +hv: Ah.Holds(Re.Tree.of(u), m, new, old, v),
  +live: Al.Alive(y, q, max, Hp.Regs.at(r, e), g, new, old), +flats: Ah.Flats(m, max), +keeps: Ah.Keeps(m0, new, old, m, new, old), +hl: Ah.Holds.list(Re.Val.tree(vs, True{}), m, new, old, Gc.Regs.hp(r))) -> Fill(Ss.Fix{y, q, max, st, ps}, Ss.Here{m0, r, g, new, old}, m, e, vs, u, v):
  +l = Fl.Val.length(vs)
  +hp = Gc.Regs.hp(r)
  +a = Nat.add(l, hp)
  +r1 = Hp.Regs.at(r, e)
  +n = Nt.Mem.put([v], m, a)
  +xs = Re.Val.tree(vs, True{})
  +most = {Me9.place.le(l, hp, Hp.Regs.lim(r), Rt.Layout.spare(y), few, Me9.room.of(r, room)) : Gc.Le(1n+a, Hp.Regs.most(y, r))}
  +top = L.snd(Gc.Le(4n, Al.Top(g)), Gc.Le(Hp.Regs.most(y, r1), Al.Top(g)), Al.top.of(y, Al.Top(g), layout, r1, new, old, Al.fit(y, q, max, r1, g, new, old, live)))
  +low = K.le.trans(1n+a, Hp.Regs.most(y, r), Al.Top(g), most, (%Rl.at.most(y, r, e) : Gc.Le(_, Al.Top(g)); top))
  +ap = Al.apart.hp(y, Al.Top(g), layout, r, new, old, fit, a, 1n, L.le.up(l, hp), most)
  +ap2 = L.snd(Gc.Le(4n, a), Gc.And(Hp.Spots.apart(new, a, 1n), Hp.Spots.apart(old, a, 1n)), ap)
  +own = Ah.put(m, new, old, [v], a, L.fst(Gc.Le(4n, a), Gc.And(Hp.Spots.apart(new, a, 1n), Hp.Spots.apart(old, a, 1n)), ap), L.fst(Hp.Spots.apart(new, a, 1n), Hp.Spots.apart(old, a, 1n), ap2), L.snd(Hp.Spots.apart(new, a, 1n), Hp.Spots.apart(old, a, 1n), ap2))
  +same = M.put.low([v], Gc.Tree.count(xs), m, a, hp, (%Equal.sym(Nat, Gc.Tree.count(xs), l, Me9.tree.count(vs, good)) : Gc.Le(Nat.add(_, hp), a); K.le.refl(a)))
  (Al.store(y, q, max, m, r1, g, new, old, live, a, v, M.lt.of(a, Al.Top(g), low), Rk.not.flat(a, L.fst(Gc.Le(4n, a), Gc.And(Hp.Spots.apart(new, a, 1n), Hp.Spots.apart(old, a, 1n)), ap))),
    ((ShQ.live.in(y, q, max, st, ps, n, r1, g, new, old, live, Ah.flats.put([v], m, a, max, L.fst(Gc.Le(4n, a), Gc.And(Hp.Spots.apart(new, a, 1n), Hp.Spots.apart(old, a, 1n)), ap), flats)), (Ah.keeps.trans(m0, new, old, m, new, old, n, new, old, keeps, own),
      Me9.list.snoc(vs, u, n, new, old, hp, good, Ah.keep.list(xs, m, new, old, n, new, old, own, hp, same, hl),
        (%Equal.sym(Nt.Wd, Nt.Mem.get(n, a), v, M.get.same(m, a, v)) : Ah.Holds(Re.Tree.of(u), n, new, old, _); Ah.keep(Re.Tree.of(u), m, new, old, n, new, old, own, v, hv))))), own))

def fill(x: Ss.Fix, +fine: SsQ.Fix.fine(x), h: Ss.Here, +live0: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Nu.n16()), +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +u: Fl.Val, +v: Nt.Wd,
  +hv: Ss.Here.holds(Me9.At(h, m, e), Re.Tree.of(u), v), fl: Filled(x, h, m, e, vs)) -> Fill(x, h, m, e, vs, u, v):
  match x fine h fl:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m0, +r, +g, +new, +old} Tuple{+live, Tuple{+keeps, hl}}:
      fill.at(y, layout, q, max, st, ps, m0, r, g, new, old, Al.fit(y, q, max, r, g, new, old, ShQ.live.out(y, q, max, st, ps, m0, r, g, new, old, live0)), room, m, e, vs, good, few, u, v, hv,
        ShQ.live.out(y, q, max, st, ps, m, Hp.Regs.at(r, e), g, new, old, live), ShQ.live.flats(y, q, max, st, ps, m, Hp.Regs.at(r, e), g, new, old, live), keeps, hl)

def Pack.says(+x: Ss.Fix, +h: Ss.Here, c: Maybe<&2, Fl.Val>, +m: List<&2, Nt.Wd>, +e: Nat) -> Data:
  match c:
    case Some{+vs}:
      Gc.And(Filled(x, h, m, e, vs), Gc.And(Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), Gc.Le(Fl.Val.length(vs), 15n)))
    case None{}:
      Filled(x, h, m, e, Fl.Val.nil{})

def Over(+x: Ss.Fix, +h: Ss.Here, +k: Ss.Here) -> Data:
  Gc.And(SsQ.Here.live(x, k), Gc.And(Ss.Here.room(k, Nu.n16()), Gc.And(Ss.Here.after(0n, h, k), {Me9.Here.hp(k) == Me9.Here.hp(h) : Nat})))

def over.refl(+x: Ss.Fix, +h: Ss.Here, live: SsQ.Here.live(x, h), room: Ss.Here.room(h, Nu.n16())) -> Over(x, h, h):
  (live, (room, (Sh.after.refl(h), {==})))

def Pack.at(+x: Ss.Fix, +h: Ss.Here, +k: List<&2, Word(8n)>, +c: Maybe<&2, Fl.Val>, +r: Nt.Res, +i: Ss.Here) -> Data:
  Hp.Ex(List<&2, Nt.Wd>, m => Hp.Ex(Nat, e => Gc.And({r == Nt.Res.ret{Me9.Pack.of(c, k, Me9.Here.hp(h)), Ss.Here.state(Me9.At(i, m, e))} : Nt.Res}, Pack.says(x, i, c, m, e))))

def Packed(+x: Ss.Fix, +h: Ss.Here, +k: List<&2, Word(8n)>, +c: Maybe<&2, Fl.Val>, +b: Nat, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(b, n, r), Hp.Ex(Ss.Here, i => Gc.And(Over(x, h, i), Pack.at(x, h, k, c, r, i))))

def packed.over(+x: Ss.Fix, +h: Ss.Here, +i: Ss.Here, over: Over(x, h, i), +k: List<&2, Word(8n)>, +c: Maybe<&2, Fl.Val>, +b: Nat, +n: Nat, +r: Nt.Res, g: Packed(x, i, k, c, b, n, r)) -> Packed(x, h, k, c, b, n, r):
  match over g:
    case _ Inl{m}:
      Inl{m}
    case Tuple{_, Tuple{_, Tuple{a1, e0}}} Inr{Tuple{+j, Tuple{Tuple{live, Tuple{room, Tuple{a2, e2}}}, Tuple{+m, Tuple{+e, Tuple{er, says}}}}}}:
      +e1 = {e0 : {Me9.Here.hp(i) == Me9.Here.hp(h) : Nat}}
      Inr{(j, ((live, (room, (Rk.after.join(0n, 0n, h, i, j, a1, a2), Equal.trans(Nat, Me9.Here.hp(j), Me9.Here.hp(i), Me9.Here.hp(h), e2, e1)))),
        (m, (e, ((%e1 : {r == Nt.Res.ret{Me9.Pack.of(c, k, _), Ss.Here.state(Me9.At(j, m, e))} : Nt.Res}; er), says)))))}

def packed.step(-x: Ss.Fix, -h: Ss.Here, -k: List<&2, Word(8n)>, -c: Maybe<&2, Fl.Val>, -b: Nat, -n: Nat, +r: Nt.Res, +q: Nt.Res, +e: {r == q : Nt.Res}, g: Packed(x, h, k, c, b, n, q)) -> Packed(x, h, k, c, 1n+b, 1n+n, r):
  match g:
    case Inl{(m, lt)}:
      Inl{(Equal.trans(Nt.Res, r, q, Nt.Res.more{}, e, m), lt)}
    case Inr{(+i, (over, (+m, (+e1, (g1, s)))))}:
      Inr{(i, (over, (m, (e1, (Equal.trans(Nt.Res, r, q, Nt.Res.ret{Me9.Pack.of(c, k, Me9.Here.hp(h)), Ss.Here.state(Me9.At(i, m, e1))}, e, g1), s)))))}

def packed.eq(-x: Ss.Fix, -h: Ss.Here, -k: List<&2, Word(8n)>, -c: Maybe<&2, Fl.Val>, -b: Nat, -n: Nat, -r: Nt.Res, -q: Nt.Res, e: {r == q : Nt.Res}, g: Packed(x, h, k, c, b, n, q)) -> Packed(x, h, k, c, b, n, r):
  %Equal.sym(Nt.Res, r, q, e) : Packed(x, h, k, c, b, n, _)
  g

def packed.more(-x: Ss.Fix, -h: Ss.Here, -k: List<&2, Word(8n)>, -c: Maybe<&2, Fl.Val>, +a: Nat, +b: Nat, +le: Gc.Le(a, b), +n: Nat, -r: Nt.Res, g: Packed(x, h, k, c, a, n, r)) -> Packed(x, h, k, c, b, n, r):
  match g:
    case Inl{(m, lt)}:
      Inl{(m, K.lt.le.lt(n, a, b, lt, le))}
    case Inr{o}:
      Inr{o}

def filled.none(-x: Ss.Fix, h: Ss.Here, -m: List<&2, Nt.Wd>, -e: Nat, -vs: Fl.Val, f: Filled(x, h, m, e, vs)) -> Filled(x, h, m, e, Fl.Val.nil{}):
  match h f:
    case Ss.Here{_, _, _, _, _} Tuple{a, Tuple{b, _}}:
      (a, (b, Unit{}))

def place.fits(x: Ss.Fix, +fine: SsQ.Fix.fine(x), h: Ss.Here, +live0: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Nu.n16())) -> {Nt.Nat.fits8(Me9.Here.hp(h)) == True{} : Bool}:
  match x fine h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m0, +r, +g, +new, +old}:
      +live = ShQ.live.out(y, q, max, st, ps, m0, r, g, new, old, live0)
      +end = Al.Top(g)
      +top = L.snd(Gc.Le(4n, end), Gc.Le(Hp.Regs.most(y, r), end), Al.top.of(y, Al.Top(g), layout, r, new, old, Al.fit(y, q, max, r, g, new, old, live)))
      Ft.eight(Gc.Regs.hp(r), end, En.cap.of(g, end, Al.engine(y, q, max, r, g, new, old, live), Al.pages(y, q, max, r, g, new, old, live)),
        K.le.trans(1n+Gc.Regs.hp(r), Hp.Regs.most(y, r), end, Me9.place.le(0n, Gc.Regs.hp(r), Hp.Regs.lim(r), Rt.Layout.spare(y), {==}, Me9.room.of(r, room)), top))

def num.fits(x: Ss.Fix, +fine: SsQ.Fix.fine(x), h: Ss.Here, +live0: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Nu.n16()), +l: Nat, +few: Gc.Le(1n+l, 15n)) -> {Nt.Nat.fits(Nat.add(l, Me9.Here.hp(h))) == True{} : Bool}:
  match x fine h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m0, +r, +g, +new, +old}:
      +live = ShQ.live.out(y, q, max, st, ps, m0, r, g, new, old, live0)
      +end = Al.Top(g)
      +a = Nat.add(l, Gc.Regs.hp(r))
      +top = L.snd(Gc.Le(4n, end), Gc.Le(Hp.Regs.most(y, r), end), Al.top.of(y, Al.Top(g), layout, r, new, old, Al.fit(y, q, max, r, g, new, old, live)))
      Ft.below(a, end, En.cap.of(g, end, Al.engine(y, q, max, r, g, new, old, live), Al.pages(y, q, max, r, g, new, old, live)),
        K.le.trans(a, 1n+a, end, K.le.succ(a, a, K.le.refl(a)), K.le.trans(1n+a, Hp.Regs.most(y, r), end, Me9.place.le(l, Gc.Regs.hp(r), Hp.Regs.lim(r), Rt.Layout.spare(y), few, Me9.room.of(r, room)), top)))

def round.none(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live0: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Nu.n16()), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +t: Nt.Wd, +v: Nt.Wd,
  +way: {Me9.Fields(x, 0n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)) == Me9.Runs(x, 0n, Me9.Fields.take(), Me9.Args(t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, e)) : Nt.Res}, +ld: {Nt.State.exp(Ss.Here.state(Me9.At(h, m, e)), Nt.Exp.load{Rt.L(0n), 0n}, Me9.Args(t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}))) == Some{v} : Maybe<&2, Nt.Wd>},
  +st: {Nt.State.store(Ss.Here.state(Me9.At(h, m, e)), Nat.add(Fl.Val.length(vs), Me9.Here.hp(h)), v) == Some{Ss.Here.state(Me9.At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Here.hp(h))), e))} : Maybe<&2, Nt.State>}) -> {Me9.Fields(x, 0n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)) == Nt.Res.more{} : Nt.Res}:
  Equal.trans(Nt.Res, Me9.Fields(x, 0n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)), Me9.Runs(x, 0n, Me9.Fields.take(), Me9.Args(t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, e)), Nt.Res.more{}, way,
    Me9.take.run(x, 0n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e), v, Me9.At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Here.hp(h))), e), ld, num.fits(x, fine, h, live0, room, Fl.Val.length(vs), few), st))

def round.run(+p: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live0: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Nu.n16()), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +u: Fl.Val, +t: Nt.Wd, +v: Nt.Wd,
  +way: {Me9.Fields(x, 1n+p, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)) == Me9.Runs(x, 1n+p, Me9.Fields.take(), Me9.Args(t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, e)) : Nt.Res}, +ld: {Nt.State.exp(Ss.Here.state(Me9.At(h, m, e)), Nt.Exp.load{Rt.L(0n), 0n}, Me9.Args(t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}))) == Some{v} : Maybe<&2, Nt.Wd>},
  +st: {Nt.State.store(Ss.Here.state(Me9.At(h, m, e)), Nat.add(Fl.Val.length(vs), Me9.Here.hp(h)), v) == Some{Ss.Here.state(Me9.At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Here.hp(h))), e))} : Maybe<&2, Nt.State>}, +t2: Nt.Wd, +ht: {Nt.Test.run(Nt.Test.data{}, v, Nt.Wd.none{}) == Some{Fl.Val.is_data(u)} : Maybe<&2, Bool>},
  +ld2: {Nt.State.exp(Ss.Here.state(Me9.At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Here.hp(h))), e)), Nt.Exp.load{Rt.L(0n), 1n}, [t, Nt.Wd.adr{Me9.Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Me9.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, v]) == Some{t2} : Maybe<&2, Nt.Wd>}) -> {Me9.Fields(x, 1n+p, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)) == Me9.Fields(x, p, t2, Me9.Here.hp(h), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), Me9.At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Here.hp(h))), e)) : Nt.Res}:
  +l = Fl.Val.length(vs)
  +d = Fl.Val.is_data.go(vs, True{})
  +c2 = Me9.At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Here.hp(h))), e)
  %Equal.sym(Nat, Fl.Val.length(Fl.Val.snoc(vs, u)), 1n+l, Me9.snoc.length(vs, u, good)) : {Me9.Fields(x, 1n+p, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)) == Me9.Fields(x, p, t2, Me9.Here.hp(h), _, k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), c2) : Nt.Res}
  %Equal.sym(Bool, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), Bool.and(d, Fl.Val.is_data(u)), Me9.snoc.data(vs, u, good)) : {Me9.Fields(x, 1n+p, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)) == Me9.Fields(x, p, t2, Me9.Here.hp(h), 1n+l, k, _, c2) : Nt.Res}
  Equal.trans(Nt.Res, Me9.Fields(x, 1n+p, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)), Me9.Runs(x, 1n+p, Me9.Fields.take(), Me9.Args(t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, e)), Me9.Fields(x, p, t2, Me9.Here.hp(h), 1n+l, k, Bool.and(d, Fl.Val.is_data(u)), c2), way,
    Equal.trans(Nt.Res, Me9.Runs(x, 1n+p, Me9.Fields.take(), Me9.Args(t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, e)), Me9.Runs(x, 1n+p, Me9.Fields.jump(), [t, Nt.Wd.adr{Me9.Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Me9.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, v], c2), Me9.Fields(x, p, t2, Me9.Here.hp(h), 1n+l, k, Bool.and(d, Fl.Val.is_data(u)), c2),
      Me9.take.run(x, 1n+p, t, Me9.Here.hp(h), l, k, d, Me9.At(h, m, e), v, c2, ld, num.fits(x, fine, h, live0, room, l, few), st),
      Me9.jump.run(x, p, t, Me9.Here.hp(h), l, k, d, c2, v, t2, Fl.Val.is_data(u), few, ld2, ht)))

def round.go(n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live0: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Nu.n16()), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +u: Fl.Val, +t: Nt.Wd, +v: Nt.Wd,
  +ld: {Nt.State.exp(Ss.Here.state(Me9.At(h, m, e)), Nt.Exp.load{Rt.L(0n), 0n}, Me9.Args(t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}))) == Some{v} : Maybe<&2, Nt.Wd>},
  +st: {Nt.State.store(Ss.Here.state(Me9.At(h, m, e)), Nat.add(Fl.Val.length(vs), Me9.Here.hp(h)), v) == Some{Ss.Here.state(Me9.At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Here.hp(h))), e))} : Maybe<&2, Nt.State>}, +t2: Nt.Wd, +ht: {Nt.Test.run(Nt.Test.data{}, v, Nt.Wd.none{}) == Some{Fl.Val.is_data(u)} : Maybe<&2, Bool>},
  +ld2: {Nt.State.exp(Ss.Here.state(Me9.At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Here.hp(h))), e)), Nt.Exp.load{Rt.L(0n), 1n}, [t, Nt.Wd.adr{Me9.Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Me9.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, v]) == Some{t2} : Maybe<&2, Nt.Wd>}, +b: Nat, -c: Maybe<&2, Fl.Val>, way: {Me9.Fields(x, n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)) == Me9.Runs(x, n, Me9.Fields.take(), Me9.Args(t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, e)) : Nt.Res},
  ih: @+p: Nat -> Packed(x, h, k, c, b, p, Me9.Fields(x, p, t2, Me9.Here.hp(h), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), Me9.At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Here.hp(h))), e)))) -> Packed(x, h, k, c, 1n+b, n, Me9.Fields(x, n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e))):
  match n way:
    case 0n w0:
      Inl{(round.none(x, fine, h, live0, room, k, m, e, vs, few, t, v, w0, ld, st), {==})}
    case 1n+(+p) w1:
      packed.step(x, h, k, c, b, p, Me9.Fields(x, 1n+p, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)), Me9.Fields(x, p, t2, Me9.Here.hp(h), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), Me9.At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Here.hp(h))), e)), round.run(p, x, fine, h, live0, room, k, m, e, vs, good, few, u, t, v, w1, ld, st, t2, ht, ld2), ih(p))

def made.fill(+n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live0: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Nu.n16()), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +u: Fl.Val, +rest: Fl.Val, +tu: Ss.T(Fl.Val.is_term(u)), +gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +lo: Nat, +hi: Nat, +low: Gc.Le(Nat.add(Nu.n16(), Me9.Here.hp(h)), lo), +up: Gc.Le(hi, Me9.End(h)), +b: Nat, -c: Maybe<&2, Fl.Val>,
  +d: Bool, +j: Nat, +wa: Nt.Wd, +wb: Nt.Wd, +w: {Hp.Mem.words(2n, m, j) == [wa, wb] : List<&2, Nt.Wd>}, +range: Gc.And(Gc.Le(lo, j), Gc.Le(2n+j, hi)), +ha: Ss.Here.holds(Me9.At(h, m, e), Re.Tree.of(u), wa), +more: Me9.LinksAt(h, Fl.Val.chain(rest), wb, m, lo, hi), +fi: Fill(x, h, m, e, vs, u, wa),
  ih: @+p: Nat -> @+m2: List<&2, Nt.Wd> -> @+t2: Nt.Wd -> Me9.LinksAt(h, Fl.Val.chain(rest), t2, m2, lo, hi) -> Filled(x, h, m2, e, Fl.Val.snoc(vs, u)) -> Packed(x, h, k, c, b, p, Me9.Fields(x, p, t2, Me9.Here.hp(h), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), Me9.At(h, m2, e)))) -> Packed(x, h, k, c, 1n+b, n, Me9.Fields(x, n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, j, True{}}, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e))):
  (st, (fl2, same)) = fi
  +t = {Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, j, True{}} : Nt.Wd}
  +a = Nat.add(Fl.Val.length(vs), Me9.Here.hp(h))
  +free = Me9.below.le(Fl.Val.length(vs), Me9.Here.hp(h), lo, few, low)
  +top = K.le.trans(2n+j, hi, Me9.End(h), L.snd(Gc.Le(lo, j), Gc.Le(2n+j, hi), range), up)
  +w2 = Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(2n, Nt.Mem.put([wa], m, Nat.add(Fl.Val.length(vs), Me9.Here.hp(h))), j), Hp.Mem.words(2n, m, j), [wa, wb], Rl.far.words([wa], m, a, lo, hi, j, Inr{free}, L.fst(Gc.Le(lo, j), Gc.Le(2n+j, hi), range), L.snd(Gc.Le(lo, j), Gc.Le(2n+j, hi), range)), w)
  +more2 = Me9.links.next(h, Fl.Val.chain(rest), wb, m, lo, hi, [wa], a, free, same, more)
  round.go(n, x, fine, h, live0, room, k, m, e, vs, good, few, u, t, wa, Me9.pair.first(h, m, e, d, j, wa, wb, [Nt.Wd.adr{Me9.Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Me9.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}], w, top), st, wb, Me9.data.word(u, wa, tu, gu, Sv.tree.word(Re.Tree.of(u), Me9.At(h, m, e), wa, Sp.tree.value(u), ha)),
    Me9.pair.second(h, Nt.Mem.put([wa], m, Nat.add(Fl.Val.length(vs), Me9.Here.hp(h))), e, d, j, wa, wb, [Nt.Wd.adr{Me9.Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Me9.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, wa], w2, top), b, c, Me9.fields.one(x, n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e), {==}, M.ne.lt(Fl.Val.length(vs), 15n, few), {==}), +p => ih(p, Nt.Mem.put([wa], m, Nat.add(Fl.Val.length(vs), Me9.Here.hp(h))), wb, more2, fl2))

def made.step(+n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live0: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Nu.n16()), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +fl: Filled(x, h, m, e, vs), +u: Fl.Val, +rest: Fl.Val, +tu: Ss.T(Fl.Val.is_term(u)), +gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +lo: Nat, +hi: Nat, +low: Gc.Le(Nat.add(Nu.n16(), Me9.Here.hp(h)), lo), +up: Gc.Le(hi, Me9.End(h)), +b: Nat, -c: Maybe<&2, Fl.Val>, +t: Nt.Wd,
  +o: Me9.Open(h, u, Fl.Val.chain(rest), t, m, e, lo, hi), ih: @+p: Nat -> @+m2: List<&2, Nt.Wd> -> @+t2: Nt.Wd -> Me9.LinksAt(h, Fl.Val.chain(rest), t2, m2, lo, hi) -> Filled(x, h, m2, e, Fl.Val.snoc(vs, u)) -> Packed(x, h, k, c, b, p, Me9.Fields(x, p, t2, Me9.Here.hp(h), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), Me9.At(h, m2, e)))) -> Packed(x, h, k, c, 1n+b, n, Me9.Fields(x, n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e))):
  (d, (j, (wa, (wb, (et, (w, (range, (ha, more)))))))) = o
  %Equal.sym(Nt.Wd, t, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, j, True{}}, et) : Packed(x, h, k, c, 1n+b, n, Me9.Fields(x, n, _, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)))
  made.fill(n, x, fine, h, live0, room, k, m, e, vs, good, few, u, rest, tu, gu, lo, hi, low, up, b, c, d, j, wa, wb, w, range, ha, more, fill(x, fine, h, live0, room, m, e, vs, good, few, u, wa, ha, fl), ih)

def end.run(+n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live0: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Nu.n16()), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(x, h, m, e, vs), +some: Gc.Le(Fl.Val.length(vs), 15n), +b: Nat, +t: Nt.Wd, h1: {Nt.Test.run(Nt.Test.lab{Me9.Unit.name()}, t, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}) ->
  Packed(x, h, k, Me9.Total(vs, Some{Fl.Val.nil{}}), b, n, Me9.Fields(x, n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e))):
  %Equal.sym(Maybe<&2, Fl.Val>, Me9.Total(vs, Some{Fl.Val.nil{}}), Some{vs}, Me9.total.last(vs, good)) : Packed(x, h, k, _, b, n, Me9.Fields(x, n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)))
  Inr{(h, (over.refl(x, h, live0, room), (m, (e, (Me9.fields.last(x, n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e), some, place.fits(x, fine, h, live0, room), h1), (fl, (good, some)))))))}

def odd.packed(+n: Nat, +x: Ss.Fix, +h: Ss.Here, +live0: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Nu.n16()), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +fl: Filled(x, h, m, e, vs), +b: Nat, +r: Nt.Res, eq: {r == Nt.Res.ret{Nt.Wd.odd{k}, Ss.Here.state(Me9.At(h, m, e))} : Nt.Res}) -> Packed(x, h, k, None{}, b, n, r):
  Inr{(h, (over.refl(x, h, live0, room), (m, (e, (eq, filled.none(x, h, m, e, vs, fl))))))}

def made.full(+n: Nat, +x: Ss.Fix, +h: Ss.Here, +live0: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Nu.n16()), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +fl: Filled(x, h, m, e, vs), +u: Fl.Val, +rest: Fl.Val, +lo: Nat, +hi: Nat, +b: Nat, +t: Nt.Wd, +sum: {Nat.add(Fl.Val.length(vs), 0n) == 15n : Nat}, +o: Me9.Open(h, u, Fl.Val.chain(rest), t, m, e, lo, hi)) ->
  Packed(x, h, k, None{}, b, n, Me9.Fields(x, n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e))):
  (d, (j, (wa, (wb, (et, _))))) = o
  %Equal.sym(Nt.Wd, t, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, j, True{}}, et) : Packed(x, h, k, None{}, b, n, Me9.Fields(x, n, _, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)))
  odd.packed(n, x, h, live0, room, k, m, e, vs, fl, b, Me9.Fields(x, n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, j, True{}}, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)), Me9.fields.full(x, n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, j, True{}}, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e), {==}, Me9.full.of(Fl.Val.length(vs), sum)))

def made.run.go(p: Nat, rest: Fl.Val, +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live0: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Nu.n16()), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(x, h, m, e, vs), +sum: {Nat.add(Fl.Val.length(vs), p) == 15n : Nat}, +gr: Ss.T(Re.Val.is_good(rest, Re.Place.fields{})), +lo: Nat, +hi: Nat, +low: Gc.Le(Nat.add(Nu.n16(), Me9.Here.hp(h)), lo), +up: Gc.Le(hi, Me9.End(h)), +t: Nt.Wd, +ln: Me9.LinksAt(h, Fl.Val.chain(rest), t, m, lo, hi)) ->
  Packed(x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(rest), p), rest)), p, n, Me9.Fields(x, n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e))):
  match p:
    case 0n:
      Fv.val.list_elim(rest, z => Re.Val.is_good(z, Re.Place.fields{}),
        z => @+ln0: Me9.LinksAt(h, Fl.Val.chain(z), t, m, lo, hi) -> Packed(x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(z), 0n), z)), 0n, n, Me9.Fields(x, n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e))),
        gr, {==},
        _ => ln0 => (+et = Me9.chain.none(h, t, m, lo, hi, ln0); end.run(n, x, fine, h, live0, room, k, m, e, vs, good, fl, Me9.all.of(Fl.Val.length(vs), 0n, sum), 0n, t, (%Equal.sym(Nt.Wd, t, Nt.Wd.lab{Me9.Unit.name()}, et) : {Nt.Test.run(Nt.Test.lab{Me9.Unit.name()}, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}; {==}))),
        u => r2 => _ => ln0 => made.full(n, x, h, live0, room, k, m, e, vs, fl, u, r2, lo, hi, 0n, t, sum, Me9.links.open(h, u, Fl.Val.chain(r2), t, m, e, lo, hi, ln0)))(ln)
    case 1n+(+p2):
      Fv.val.list_elim(rest, z => Re.Val.is_good(z, Re.Place.fields{}),
        z => @+ln0: Me9.LinksAt(h, Fl.Val.chain(z), t, m, lo, hi) -> Packed(x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(z), 1n+p2), z)), 1n+p2, n, Me9.Fields(x, n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e))),
        gr, {==},
        _ => ln0 => (+et = Me9.chain.none(h, t, m, lo, hi, ln0);
          %Equal.sym(Bool, Nat.is_le(0n, 1n+p2), True{}, K.le.of_zero(1n+p2)) : Packed(x, h, k, Me9.Total(vs, Fl.Fields.ctor(_, Fl.Val.nil{})), 1n+p2, n, Me9.Fields(x, n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)));
          end.run(n, x, fine, h, live0, room, k, m, e, vs, good, fl, Me9.all.of(Fl.Val.length(vs), 1n+p2, sum), 1n+p2, t, (%Equal.sym(Nt.Wd, t, Nt.Wd.lab{Me9.Unit.name()}, et) : {Nt.Test.run(Nt.Test.lab{Me9.Unit.name()}, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}; {==}))),
        u => r2 => gr0 => ln0 => (+ok = Nat.is_le(Fl.Val.length(r2), p2);
          %Me9.total.next(ok, vs, u, r2, good) : Packed(x, h, k, _, 1n+p2, n, Me9.Fields(x, n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e)));
          +one = K.and.i(Fl.Val.is_term(u) && Re.Val.is_good(u, Re.Place.value{}), True{}, K.and.i(Fl.Val.is_term(u), Re.Val.is_good(u, Re.Place.value{}), Rk.field.term(u, r2, gr0), Rk.field.good(u, r2, gr0)), {==});
          made.step(n, x, fine, h, live0, room, k, m, e, vs, good, Me9.few.of(Fl.Val.length(vs), p2, sum), fl, u, r2, Rk.field.term(u, r2, gr0), Rk.field.good(u, r2, gr0), lo, hi, low, up, p2, Me9.Total(Fl.Val.snoc(vs, u), Fl.Fields.ctor(ok, r2)), t, Me9.links.open(h, u, Fl.Val.chain(r2), t, m, e, lo, hi, ln0),
            +q => +m2 => +t2 => +ln2 => +fl2 => made.run.go(p2, r2, q, x, fine, h, live0, room, k, m2, e, Fl.Val.snoc(vs, u), Me9.snoc.good(vs, u, good, one), fl2, Me9.sum.next(vs, u, good, p2, sum), Rk.field.rest(u, r2, gr0), lo, hi, low, up, t2, ln2))))(ln)

def made.run(rest: Fl.Val, p: Nat, +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live0: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Nu.n16()), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(x, h, m, e, vs), +sum: {Nat.add(Fl.Val.length(vs), p) == 15n : Nat}, +gr: Ss.T(Re.Val.is_good(rest, Re.Place.fields{})), +lo: Nat, +hi: Nat, +low: Gc.Le(Nat.add(Nu.n16(), Me9.Here.hp(h)), lo), +up: Gc.Le(hi, Me9.End(h)), +t: Nt.Wd, +ln: Me9.LinksAt(h, Fl.Val.chain(rest), t, m, lo, hi)) ->
  Packed(x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(rest), p), rest)), p, n, Me9.Fields(x, n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, e))):
  made.run.go(p, rest, n, x, fine, h, live0, room, k, m, e, vs, good, fl, sum, gr, lo, hi, low, up, t, ln)

def Gone(+x: Ss.Fix, +h: Ss.Here, +vs: Fl.Val, +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +b: Nat, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(b, n, r), Hp.Ex(Nt.Wd, t => Hp.Ex(List<&2, Nt.Wd>, m2 => Hp.Ex(Nat, e2 => Gc.And({r == Nt.Res.ret{t, Ss.Here.state(Me9.At(h, m2, e2))} : Nt.Res},
    Gc.And(Filled(x, h, m2, e2, vs), Gc.And(Me9.LinksAt(h, Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k2}, Fl.Val.chain(vs2)}, t, m2, Me9.Here.top(h), e2), Gc.Le(e2, Me9.End(h)))))))))

def spare.of(+y: Rt.Layout, layout: Al.Fine(y)) -> Gc.Le(Nu.n32(), Rt.Layout.spare(y)):
  Al.spare.low(y, layout)

def Linked.gone(+x: Ss.Fix, +h: Ss.Here, +vs: Fl.Val, +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +c: Ss.Here, +t: Nt.Wd) -> Data:
  Hp.Ex(List<&2, Nt.Wd>, m2 => Hp.Ex(Nat, e2 => Gc.And({Ss.Here.state(c) == Ss.Here.state(Me9.At(h, m2, e2)) : Nt.State},
    Gc.And(Filled(x, h, m2, e2, vs), Gc.And(Me9.LinksAt(h, Rs.Paired(k2, vs2), t, m2, Me9.Here.top(h), e2), Gc.Le(e2, Me9.End(h)))))))

def gone.linked(x: Ss.Fix, +fine: SsQ.Fix.fine(x), h: Ss.Here, +live0: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Nu.n16()), +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(Fl.Val.length(vs), 15n), +fl: Filled(x, h, m, Me9.Here.top(h), vs), +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +need: Nat, c: Ss.Here, +t: Nt.Wd,
  ln: RlQ.Linked(x, need, Me9.At(h, m, Me9.Here.top(h)), c, Rs.Paired(k2, vs2), t)) -> Linked.gone(x, h, vs, k2, vs2, c, t):
  match x fine h fl c ln:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m0, +r, +g, +new, +old} Tuple{_, Tuple{+keeps0, +hl}} Ss.Here{+mc, +rc, +gc, +nc, +oc} Tuple{+lc, Tuple{Tuple{+ka, Tuple{+eg, Tuple{+b, Tuple{+er, +bl}}}}, Tuple{Tuple{+low, _}, Tuple{Tuple{+wr, _}, links}}}}:
      +l1 = ShQ.live.out(y, q, max, st, ps, m0, r, g, new, old, live0)
      +hp = Gc.Regs.hp(r)
      +hc = Gc.Regs.hp(rc)
      +top = Nat.add(Nu.n16(), Gc.Regs.hp(r))
      +xs = Re.Val.tree(vs, True{})
      +e4 = Me9.hp.last(r, top, b, rc, er)
      +low2 = {(%Rk.at.hp(r, top) : Gc.Le(_, hc); low) : Gc.Le(top, hc)}
      +eb = {Equal.trans(Nat, hc, Gc.Regs.hp(Hp.Regs.at(Hp.Regs.at(r, top), b)), b, Equal.cong(Gc.Regs, Nat, z => Gc.Regs.hp(z), rc, Hp.Regs.at(Hp.Regs.at(r, top), b), er), Rk.at.hp(Hp.Regs.at(r, top), b)) : {hc == b : Nat}}
      +nd2 = {(%Equal.sym(Nat, hc, b, eb) : Gc.Le(_, Nat.add(Nu.n32(), top)); %Rk.at.hp(r, top) : Gc.Le(b, Nat.add(Nu.n32(), _)); bl) : Gc.Le(hc, Nat.add(Nu.n32(), top))}
      +wr2 = {(%Rk.at.hp(r, top) : Rl.Wrote(m, mc, _, hc); wr) : Rl.Wrote(m, mc, top, hc)}
      +most = {Me9.past.le(hc, hp, Hp.Regs.lim(r), Rt.Layout.spare(y), nd2, Me9.room.of(r, room), spare.of(y, layout)) : Gc.Le(hc, Hp.Regs.most(y, r))}
      +live3 = Al.up(y, layout, q, max, r, g, new, old, l1, hc, K.le.trans(hp, top, hc, L.le.up(Nu.n16(), hp), low2), most)
      +kn = Rl.keeps.narrow(m, new, old, mc, nc, oc, ka)
      +same = Rl.wrote.words(m, mc, top, hc, wr2, hp, Gc.Tree.count(xs), Inl{(%Equal.sym(Nat, Gc.Tree.count(xs), Fl.Val.length(vs), Me9.tree.count(vs, good)) : Gc.Le(Nat.add(_, hp), top); Y.le.right(Fl.Val.length(vs), Nu.n16(), hp, K.le.succ(Fl.Val.length(vs), 15n, few)))})
      +end = L.snd(Gc.Le(4n, Al.Top(g)), Gc.Le(Hp.Regs.most(y, r), Al.Top(g)), Al.top.of(y, Al.Top(g), layout, r, new, old, Al.fit(y, q, max, r, g, new, old, l1)))
      (mc, (hc, (Me9.of.at(mc, rc, gc, Hp.Regs.at(r, hc), g, e4, eg),
        ((ShQ.live.in(y, q, max, st, ps, mc, Hp.Regs.at(r, hc), g, new, old, live3, ShQ.live.flats(y, q, max, st, ps, mc, rc, gc, nc, oc, lc)), (Ah.keeps.trans(m0, new, old, m, new, old, mc, new, old, keeps0, kn), Ah.keep.list(xs, m, new, old, mc, new, old, kn, hp, same, hl))),
          ((%Rk.at.hp(r, top) : Rl.Links(Rs.Paired(k2, vs2), t, mc, new, old, _, hc); links), (%Al.pages(y, q, max, r, g, new, old, l1) : Gc.Le(hc, _); K.le.trans(hc, Hp.Regs.most(y, r), Al.Top(g), most, end)))))))

def linked.gone(+x: Ss.Fix, +h: Ss.Here, +vs: Fl.Val, +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +b: Nat, +n: Nat, +r: Nt.Res, +c: Ss.Here, +t: Nt.Wd, e: {r == Nt.Res.ret{t, Ss.Here.state(c)} : Nt.Res}, g: Linked.gone(x, h, vs, k2, vs2, c, t)) -> Gone(x, h, vs, k2, vs2, b, n, r):
  (+m2, (+e2, (es, rest))) = g
  Inr{(t, (m2, (e2, (Equal.trans(Nt.Res, r, Nt.Res.ret{t, Ss.Here.state(c)}, Nt.Res.ret{t, Ss.Here.state(Me9.At(h, m2, e2))}, e, Equal.cong(Nt.State, Nt.Res, s => Nt.Res.ret{t, s}, Ss.Here.state(c), Ss.Here.state(Me9.At(h, m2, e2)), es)), rest))))}

def filled.live(-x: Ss.Fix, h: Ss.Here, -m: List<&2, Nt.Wd>, -e: Nat, -vs: Fl.Val, f: Filled(x, h, m, e, vs)) -> SsQ.Here.live(x, Me9.At(h, m, e)):
  match h f:
    case Ss.Here{_, _, _, _, _} Tuple{a, _}:
      a

def pair.last(+n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live0: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Nu.n16()), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +u: Fl.Val, +b: Fl.Val, +tu: Ss.T(Fl.Val.is_term(u)), +gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +t: Nt.Wd, +v: Nt.Wd, +ld: {Nt.State.exp(Ss.Here.state(Me9.At(h, m, Me9.Here.top(h))), Nt.Exp.load{Rt.L(0n), 0n}, Con{t, [Nt.Wd.adr{Me9.Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Me9.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}]}) == Some{v} : Maybe<&2, Nt.Wd>}, +hv: Ss.Here.holds(Me9.At(h, m, Me9.Here.top(h)), Re.Tree.of(u), v),
  +st: {Nt.State.store(Ss.Here.state(Me9.At(h, m, Me9.Here.top(h))), Nat.add(Fl.Val.length(vs), Me9.Here.hp(h)), v) == Some{Ss.Here.state(Me9.At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Here.hp(h))), Me9.Here.top(h)))} : Maybe<&2, Nt.State>}, +fl2: Filled(x, h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Here.hp(h))), Me9.Here.top(h), Fl.Val.snoc(vs, u)), +bd: Nat, -c: Maybe<&2, Fl.Val>, way: {Me9.Fields(x, n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))) == Me9.Runs(x, n, Me9.Fields.take(), Me9.Args(t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))) : Nt.Res},
  o: Hp.Ex(Nt.Wd, y => Gc.And({Nt.State.exp(Ss.Here.state(Me9.At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Here.hp(h))), Me9.Here.top(h))), Nt.Exp.load{Rt.L(0n), 1n}, Con{t, [Nt.Wd.adr{Me9.Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Me9.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, v]}) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(Me9.At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Here.hp(h))), Me9.Here.top(h)), Re.Tree.of(b), y))), ih: @+q: Nat -> @+m2: List<&2, Nt.Wd> -> @+t2: Nt.Wd -> Ss.Here.holds(Me9.At(h, m2, Me9.Here.top(h)), Re.Tree.of(b), t2) -> Filled(x, h, m2, Me9.Here.top(h), Fl.Val.snoc(vs, u)) -> Packed(x, h, k, c, bd, q, Me9.Fields(x, q, t2, Me9.Here.hp(h), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), Me9.At(h, m2, Me9.Here.top(h))))) -> Packed(x, h, k, c, 1n+bd, n, Me9.Fields(x, n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))):
  (+t2, (ld2, +h2)) = o
  round.go(n, x, fine, h, live0, room, k, m, Me9.Here.top(h), vs, good, few, u, t, v, ld, st, t2, Me9.data.word(u, v, tu, gu, Sv.tree.word(Re.Tree.of(u), Me9.At(h, m, Me9.Here.top(h)), v, Sp.tree.value(u), hv)), ld2, bd, c, way, +q => ih(q, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Here.hp(h))), t2, h2, fl2))

def pair.first.go(+n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live0: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Nu.n16()), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +q0: Bk.Quan, +u: Fl.Val, +b: Fl.Val, +tu: Ss.T(Fl.Val.is_term(u)), +gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +t: Nt.Wd, +hw: Ss.Here.holds(Me9.At(h, m, Me9.Here.top(h)), Re.Tree.of(Fl.Val.tup{q0, u, b}), t), +bd: Nat, -c: Maybe<&2, Fl.Val>, way: {Me9.Fields(x, n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))) == Me9.Runs(x, n, Me9.Fields.take(), Me9.Args(t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))) : Nt.Res},
  +v: Nt.Wd, +ld: {Nt.State.exp(Ss.Here.state(Me9.At(h, m, Me9.Here.top(h))), Nt.Exp.load{Rt.L(0n), 0n}, Con{t, [Nt.Wd.adr{Me9.Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Me9.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}]}) == Some{v} : Maybe<&2, Nt.Wd>}, +hv: Ss.Here.holds(Me9.At(h, m, Me9.Here.top(h)), Re.Tree.of(u), v), +fi: Fill(x, h, m, Me9.Here.top(h), vs, u, v), ih: @+q: Nat -> @+m2: List<&2, Nt.Wd> -> @+t2: Nt.Wd -> Ss.Here.holds(Me9.At(h, m2, Me9.Here.top(h)), Re.Tree.of(b), t2) -> Filled(x, h, m2, Me9.Here.top(h), Fl.Val.snoc(vs, u)) -> Packed(x, h, k, c, bd, q, Me9.Fields(x, q, t2, Me9.Here.hp(h), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), Me9.At(h, m2, Me9.Here.top(h))))) -> Packed(x, h, k, c, 1n+bd, n, Me9.Fields(x, n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))):
  (st, (fl2, same)) = fi
  +ls = {Con{t, [Nt.Wd.adr{Me9.Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Me9.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, v]} : List<&2, Nt.Wd>}
  +c2 = Me9.At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Here.hp(h))), Me9.Here.top(h))
  pair.last(n, x, fine, h, live0, room, k, m, vs, good, few, u, b, tu, gu, t, v, ld, hv, st, fl2, bd, c, way,
    ShQ.load(x, fine, c2, filled.live(x, h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Here.hp(h))), Me9.Here.top(h), Fl.Val.snoc(vs, u), fl2), Nt.Cell.pair{q0}, {==}, Fl.Val.is_data(Fl.Val.tup{q0, u, b}), Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(b)), t, Me9.holds.same(h, m, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Me9.Here.hp(h))), Me9.Here.top(h), Re.Tree.of(Fl.Val.tup{q0, u, b}), t, same, hw), 1n, Re.Tree.of(b), {==}, Sp.tree.value(b), Rt.L(0n), ls, Rk.exp.loc(c2, 0n, ls, t, {==})), ih)

def pair.open(+n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live0: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Nu.n16()), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(x, h, m, Me9.Here.top(h), vs), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +q0: Bk.Quan, +u: Fl.Val, +b: Fl.Val, +tu: Ss.T(Fl.Val.is_term(u)), +gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +t: Nt.Wd, +hw: Ss.Here.holds(Me9.At(h, m, Me9.Here.top(h)), Re.Tree.of(Fl.Val.tup{q0, u, b}), t), +bd: Nat, -c: Maybe<&2, Fl.Val>, way: {Me9.Fields(x, n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))) == Me9.Runs(x, n, Me9.Fields.take(), Me9.Args(t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))) : Nt.Res},
  o: Hp.Ex(Nt.Wd, y => Gc.And({Nt.State.exp(Ss.Here.state(Me9.At(h, m, Me9.Here.top(h))), Nt.Exp.load{Rt.L(0n), 0n}, Con{t, [Nt.Wd.adr{Me9.Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Me9.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}]}) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(Me9.At(h, m, Me9.Here.top(h)), Re.Tree.of(u), y))), ih: @+q: Nat -> @+m2: List<&2, Nt.Wd> -> @+t2: Nt.Wd -> Ss.Here.holds(Me9.At(h, m2, Me9.Here.top(h)), Re.Tree.of(b), t2) -> Filled(x, h, m2, Me9.Here.top(h), Fl.Val.snoc(vs, u)) -> Packed(x, h, k, c, bd, q, Me9.Fields(x, q, t2, Me9.Here.hp(h), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), Me9.At(h, m2, Me9.Here.top(h))))) -> Packed(x, h, k, c, 1n+bd, n, Me9.Fields(x, n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))):
  (+v, (ld, +hv)) = o
  pair.first.go(n, x, fine, h, live0, room, k, m, vs, good, few, q0, u, b, tu, gu, t, hw, bd, c, way, v, ld, hv, fill(x, fine, h, live0, room, m, Me9.Here.top(h), vs, good, few, u, v, hv, fl), ih)

def pair.step(+n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live0: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Nu.n16()), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(x, h, m, Me9.Here.top(h), vs), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +q0: Bk.Quan, +u: Fl.Val, +b: Fl.Val, +tu: Ss.T(Fl.Val.is_term(u)), +gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +t: Nt.Wd, +hw: Ss.Here.holds(Me9.At(h, m, Me9.Here.top(h)), Re.Tree.of(Fl.Val.tup{q0, u, b}), t), +bd: Nat, -c: Maybe<&2, Fl.Val>, way: {Me9.Fields(x, n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))) == Me9.Runs(x, n, Me9.Fields.take(), Me9.Args(t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))) : Nt.Res}, ih: @+q: Nat -> @+m2: List<&2, Nt.Wd> -> @+t2: Nt.Wd -> Ss.Here.holds(Me9.At(h, m2, Me9.Here.top(h)), Re.Tree.of(b), t2) -> Filled(x, h, m2, Me9.Here.top(h), Fl.Val.snoc(vs, u)) -> Packed(x, h, k, c, bd, q, Me9.Fields(x, q, t2, Me9.Here.hp(h), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), Me9.At(h, m2, Me9.Here.top(h))))) ->
  Packed(x, h, k, c, 1n+bd, n, Me9.Fields(x, n, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))):
  +ls = {Con{t, [Nt.Wd.adr{Me9.Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Me9.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}]} : List<&2, Nt.Wd>}
  pair.open(n, x, fine, h, live0, room, k, m, vs, good, fl, few, q0, u, b, tu, gu, t, hw, bd, c, way,
    ShQ.load(x, fine, Me9.At(h, m, Me9.Here.top(h)), filled.live(x, h, m, Me9.Here.top(h), vs, fl), Nt.Cell.pair{q0}, {==}, Fl.Val.is_data(Fl.Val.tup{q0, u, b}), Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(b)), t, hw, 0n, Re.Tree.of(u), {==}, Sp.tree.value(u), Rt.L(0n), ls, Rk.exp.loc(Me9.At(h, m, Me9.Here.top(h)), 0n, ls, t, {==})), ih)

def ctor.after(+q: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live0: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Nu.n16()), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +g2: Ss.T(Re.Val.is_good(vs2, Re.Place.fields{})), +p2: Nat, +sum: {Nat.add(Fl.Val.length(vs), 1n+p2) == 15n : Nat}, +t: Nt.Wd, +way: {Me9.Fields(x, 1n+q, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))) == Me9.Runs(x, 1n+q, Me9.Fields.call(), Me9.Args(t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))) : Nt.Res},
  gone: Gone(x, h, vs, k2, vs2, Rs.Split.steps(x), q, Rs.Split(x, q, t, Me9.At(h, m, Me9.Here.top(h))))) -> Packed(x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{k2}, vs2}), 1n+p2), Fl.Val.con{Fl.Val.lab{k2}, vs2})), Me9.Bound(x, 1n+p2), 1n+q, Me9.Fields(x, 1n+q, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))):
  match gone:
    case Inl{Tuple{+e, lt}}:
      Inl{(Equal.trans(Nt.Res, Me9.Fields(x, 1n+q, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))), Me9.Runs(x, 1n+q, Me9.Fields.call(), Me9.Args(t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))), Nt.Res.more{}, way, Me9.call.run(q, x, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)), Nt.Res.more{}, e)), Me9.steps.more(x, q, 1n+p2, lt))}
    case Inr{Tuple{+t2, Tuple{+m2, Tuple{+e2, Tuple{+e, Tuple{+fl2, Tuple{+links, up}}}}}}}:
      +r = {Nt.Res.ret{t2, Ss.Here.state(Me9.At(h, m2, e2))} : Nt.Res}
      +next = Me9.Fields(x, q, t2, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m2, e2))
      +one = {Equal.trans(Nt.Res, Me9.Fields(x, 1n+q, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))), Me9.Runs(x, 1n+q, Me9.Fields.call(), Me9.Args(t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))), next, way, Equal.trans(Nt.Res, Me9.Runs(x, 1n+q, Me9.Fields.call(), Me9.Args(t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))), Me9.After(x, 1n+q, Me9.Args(t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), r), next,
        Me9.call.run(q, x, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)), r, e), Me9.back.run(x, q, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m2, e2), t2))) : {Me9.Fields(x, 1n+q, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))) == next : Nt.Res}}
      packed.more(x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{k2}, vs2}), 1n+p2), Fl.Val.con{Fl.Val.lab{k2}, vs2})), 2n+p2, Me9.Bound(x, 1n+p2), Me9.steps.le(x, p2), 1n+q, Me9.Fields(x, 1n+q, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))), packed.step(x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{k2}, vs2}), 1n+p2), Fl.Val.con{Fl.Val.lab{k2}, vs2})), 1n+p2, q, Me9.Fields(x, 1n+q, t, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))), next, one,
        made.run(Fl.Val.con{Fl.Val.lab{k2}, vs2}, 1n+p2, q, x, fine, h, live0, room, k, m2, e2, vs, good, fl2, sum, g2, Me9.Here.top(h), e2, K.le.refl(Me9.Here.top(h)), up, t2, links)))

def says.solid(-x: Ss.Fix, -h: Ss.Here, -k2: List<&2, Word(8n)>, -vs2: Fl.Val, +w: Nt.Wd, -n: Nat, -r: Nt.Res, no: {Rs.Is.one(w) == False{} : Bool}, s: RsQ.Halved(x, h, k2, vs2, w, n, r)) -> RsQ.Chained(x, h, k2, vs2, Rs.Split.steps(x), n, r):
  match s:
    case Inl{c}:
      c
    case Inr{Tuple{yes, _}}:
      K.ff(RsQ.Chained(x, h, k2, vs2, Rs.Split.steps(x), n, r), Equal.trans(Bool, False{}, Rs.Is.one(w), True{}, Equal.sym(Bool, Rs.Is.one(w), False{}, no), yes))

def says.some(+x: Ss.Fix, +h: Ss.Here, +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +w: Nt.Wd, +n: Nat, +r: Nt.Res, +c: Maybe<&2, Fl.View>, ev: {c == Some{Fl.View{k2, vs2}} : Maybe<&2, Fl.View>}, +no: {Rs.Is.one(w) == False{} : Bool}, s: RsQ.Says(x, h, c, w, n, r)) -> RsQ.Chained(x, h, k2, vs2, Rs.Split.steps(x), n, r):
  says.solid(x, h, k2, vs2, w, n, r, no, (%ev : RsQ.Says(x, h, _, w, n, r); s))

def gone.of(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live0: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Nu.n16()), +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(Fl.Val.length(vs), 15n), +fl: Filled(x, h, m, Me9.Here.top(h), vs), +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +n: Nat, +r: Nt.Res, s: RsQ.Chained(x, Me9.At(h, m, Me9.Here.top(h)), k2, vs2, Rs.Split.steps(x), n, r)) -> Gone(x, h, vs, k2, vs2, Rs.Split.steps(x), n, r):
  match s:
    case Inl{l}:
      Inl{l}
    case Inr{Tuple{+t, Tuple{+c, Tuple{e, ln}}}}:
      linked.gone(x, h, vs, k2, vs2, Rs.Split.steps(x), n, r, c, t, e, gone.linked(x, fine, h, live0, room, m, vs, good, few, fl, k2, vs2, 0n, c, t, ln))

def split.fits(x: Ss.Fix, +fine: SsQ.Fix.fine(x), h: Ss.Here, +room: Ss.Here.room(h, Nu.n16()), +m: List<&2, Nt.Wd>) -> Rl.Split.fits(x, Me9.At(h, m, Me9.Here.top(h))):
  match x fine h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m0, +r, +g, +new, +old}:
      Me9.fits.at(y, r, room, spare.of(y, layout))

def gone.run(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live0: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Nu.n16()), +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(Fl.Val.length(vs), 15n), +fl: Filled(x, h, m, Me9.Here.top(h), vs), +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), +gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  +other: {Ss.Is.pair(v) == False{} : Bool}, +hw: Ss.Here.holds(Me9.At(h, m, Me9.Here.top(h)), Re.Tree.of(v), Sv.Val.word(v, a)), +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +ev: {Fl.Val.view(v) == Some{Fl.View{k2, vs2}} : Maybe<&2, Fl.View>}, +no: {Rs.Is.one(Sv.Val.word(v, a)) == False{} : Bool}, +n: Nat) ->
  Gone(x, h, vs, k2, vs2, Rs.Split.steps(x), n, Rs.Split(x, n, Sv.Val.word(v, a), Me9.At(h, m, Me9.Here.top(h)))):
  +c = Me9.At(h, m, Me9.Here.top(h))
  gone.of(x, fine, h, live0, room, m, vs, good, few, fl, k2, vs2, n, Rs.Split(x, n, Sv.Val.word(v, a), c), says.some(x, c, k2, vs2, Sv.Val.word(v, a), n, Rs.Split(x, n, Sv.Val.word(v, a), c), Fl.Val.view(v), ev, no,
    RsQ.split.value(v, a, x, fine, n, c, filled.live(x, h, m, Me9.Here.top(h), vs, fl), split.fits(x, fine, h, room, m), term, gv, other, hw, Inl{no})))

def Base(+x: Ss.Fix, h: Ss.Here) -> Data:
  match h:
    case Ss.Here{+m, +r, +g, +new, +old}:
      Hp.Ex(Nat, j => Gc.And({Gc.Regs.hp(r) == 8n+j : Nat}, Gc.And(SsQ.Here.live(x, Ss.Here{m, Hp.Regs.at(r, j), g, new, old}), Ss.Here.room(Ss.Here{m, Hp.Regs.at(r, j), g, new, old}, Nu.n24()))))

def Low(+x: Ss.Fix, +h: Ss.Here, +m: List<&2, Nt.Wd>) -> Data:
  Hp.Ex(Nat, j => Gc.And({Me9.Here.hp(h) == 8n+j : Nat}, Gc.And(SsQ.Here.live(x, Me9.At(h, m, j)), Ss.Here.room(Me9.At(h, m, j), Nu.n24()))))

def low.of(x: Ss.Fix, h: Ss.Here, +m: List<&2, Nt.Wd>, +vs: Fl.Val, fl: Filled(x, h, m, Me9.Here.top(h), vs), base: Base(x, h)) -> Low(x, h, m):
  match x h fl base:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m0, +r, +g, +new, +old} Tuple{l1, _} Tuple{+j, Tuple{e, Tuple{l0, rm}}}:
      (j, (e, (ShQ.live.in(y, q, max, st, ps, m, Hp.Regs.at(r, j), g, new, old, ShQ.live.out(y, q, max, st, ps, m0, Hp.Regs.at(r, j), g, new, old, l0), ShQ.live.flats(y, q, max, st, ps, m, Hp.Regs.at(r, Nat.add(Nu.n16(), Gc.Regs.hp(r))), g, new, old, l1)), rm)))

def top.fits(x: Ss.Fix, +fine: SsQ.Fix.fine(x), h: Ss.Here, +live0: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Nu.n16()), +a: Nat, +le: Gc.Le(a, Me9.Here.top(h))) -> {Nt.Nat.fits(a) == True{} : Bool}:
  match x fine h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m0, +r, +g, +new, +old}:
      +live = ShQ.live.out(y, q, max, st, ps, m0, r, g, new, old, live0)
      +end = Al.Top(g)
      +top = L.snd(Gc.Le(4n, end), Gc.Le(Hp.Regs.most(y, r), end), Al.top.of(y, Al.Top(g), layout, r, new, old, Al.fit(y, q, max, r, g, new, old, live)))
      Ft.below(a, end, En.cap.of(g, end, Al.engine(y, q, max, r, g, new, old, live), Al.pages(y, q, max, r, g, new, old, live)),
        K.le.trans(a, Hp.Regs.most(y, r), end, K.le.trans(a, Nat.add(Nu.n16(), Gc.Regs.hp(r)), Hp.Regs.most(y, r), le, Me9.top.le(Gc.Regs.hp(r), Hp.Regs.lim(r), Rt.Layout.spare(y), Me9.room.of(r, room))), top))

def Lifted(+x: Ss.Fix, +h: Ss.Here, +vs: Fl.Val, +z: Gc.Tree, +v: Nt.Wd, +s: Nt.State, +i: Ss.Here) -> Data:
  Gc.And(Over(x, h, i), Hp.Ex(List<&2, Nt.Wd>, n => Gc.And(Filled(x, i, n, Me9.Here.top(i), vs), Gc.And({Nt.State.set(s, Nt.Reg.hp(), Nt.Wd.adr{Me9.Here.top(h)}) == Ss.Here.state(Me9.At(i, n, Me9.Here.top(i))) : Nt.State}, Ss.Here.holds(Me9.At(i, n, Me9.Here.top(i)), z, v)))))

def lift.regs(+y: Rt.Layout, +layout: Al.Fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +room: Gc.Regs.room(r, Nu.n16()), +m: List<&2, Nt.Wd>, +keeps0: Ah.Keeps(m0, new, old, m, new, old), +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(Fl.Val.length(vs), 15n), +hl: Ah.Holds.list(Re.Val.tree(vs, True{}), m, new, old, Gc.Regs.hp(r)),
  +j: Nat, +ej: {Gc.Regs.hp(r) == 8n+j : Nat}, +n: List<&2, Nt.Wd>, +s: Gc.Regs, +i: Hp.Eng, +new2: List<&2, Gc.Spot>, +old2: List<&2, Gc.Spot>, +live: Al.Alive(y, q, max, s, i, new2, old2), +flats: Ah.Flats(n, max), +keeps: Ah.Keeps(m, new, old, n, new2, old2), +asked: Ah.Asked(g, i), +b: Nat, +es: {s == Hp.Regs.at(r, b) : Gc.Regs}, +le: Gc.Le(b, 8n+j), +z: Gc.Tree, +v: Nt.Wd, +hv: Ah.Holds(z, n, new2, old2, v),
  +stays: {Hp.Mem.words(Nu.n16(), n, 8n+j) == Hp.Mem.words(Nu.n16(), m, 8n+j) : List<&2, Nt.Wd>}) -> Hp.Ex(Ss.Here, k => Lifted(Ss.Fix{y, q, max, st, ps}, Ss.Here{m0, r, g, new, old}, vs, z, v, Hp.State.of(n, s, i), k)):
  match r:
    case Gc.Regs{+hp, +lim, +from, +to, +topp, +full, +end, +next}:
      +r1 = {Gc.Regs{hp, lim, from, to, topp, full, end, next} : Gc.Regs}
      +low = {(%Equal.sym(Nat, hp, 8n+j, ej) : Gc.Le(b, _); le) : Gc.Le(b, hp)}
      +l1 = {(%es : Al.Alive(y, q, max, _, i, new2, old2); live) : Al.Alive(y, q, max, Hp.Regs.at(r1, b), i, new2, old2)}
      +most = {Me9.top.le(hp, lim, Rt.Layout.spare(y), room) : Gc.Le(Nat.add(Nu.n16(), hp), Hp.Regs.most(y, r1))}
      +l2 = {Al.up(y, layout, q, max, Hp.Regs.at(r1, b), i, new2, old2, l1, hp, low, K.le.trans(hp, Nat.add(Nu.n16(), hp), Hp.Regs.most(y, r1), L.le.up(Nu.n16(), hp), most)) : Al.Alive(y, q, max, r1, i, new2, old2)}
      +l3 = {Al.up(y, layout, q, max, r1, i, new2, old2, l2, Nat.add(Nu.n16(), hp), L.le.up(Nu.n16(), hp), most) : Al.Alive(y, q, max, Hp.Regs.at(r1, Nat.add(Nu.n16(), hp)), i, new2, old2)}
      +xs = Re.Val.tree(vs, True{})
      +w16 = {(%Equal.sym(Nat, hp, 8n+j, ej) : {Hp.Mem.words(Nu.n16(), n, _) == Hp.Mem.words(Nu.n16(), m, _) : List<&2, Nt.Wd>}; stays) : {Hp.Mem.words(Nu.n16(), n, hp) == Hp.Mem.words(Nu.n16(), m, hp) : List<&2, Nt.Wd>}}
      +same = {(%Equal.sym(Nat, Gc.Tree.count(xs), Fl.Val.length(vs), Me9.tree.count(vs, good)) : {Hp.Mem.words(_, n, hp) == Hp.Mem.words(_, m, hp) : List<&2, Nt.Wd>}; Me9.words.less(Fl.Val.length(vs), Nu.n16(), m, n, hp, K.le.succ(Fl.Val.length(vs), 15n, few), w16)) : {Hp.Mem.words(Gc.Tree.count(xs), n, hp) == Hp.Mem.words(Gc.Tree.count(xs), m, hp) : List<&2, Nt.Wd>}}
      (Ss.Here{n, r1, i, new2, old2}, ((ShQ.live.in(y, q, max, st, ps, n, r1, i, new2, old2, l2, flats), (room, ((Ah.keeps.trans(m0, new, old, m, new, old, n, new2, old2, keeps0, keeps), (asked, (hp, ({==}, K.le.refl(hp))))), {==}))),
        (n, ((ShQ.live.in(y, q, max, st, ps, n, Hp.Regs.at(r1, Nat.add(Nu.n16(), hp)), i, new2, old2, l3, flats), (Ah.keeps.refl(n, new2, old2), Ah.keep.list(xs, m, new, old, n, new2, old2, keeps, hp, same, hl))),
          ((%Equal.sym(Gc.Regs, s, Hp.Regs.at(r1, b), es) : {Nt.State.set(Hp.State.of(n, _, i), Nt.Reg.hp(), Nt.Wd.adr{Nat.add(Nu.n16(), hp)}) == Hp.State.of(n, Hp.Regs.at(r1, Nat.add(Nu.n16(), hp)), i) : Nt.State}; {==}), hv)))))

def lift(x: Ss.Fix, +fine: SsQ.Fix.fine(x), h: Ss.Here, +room: Ss.Here.room(h, Nu.n16()), +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(Fl.Val.length(vs), 15n), +fl: Filled(x, h, m, Me9.Here.top(h), vs), +j: Nat, +ej: {Me9.Here.hp(h) == 8n+j : Nat}, k: Ss.Here, +live: SsQ.Here.live(x, k), +after: Ss.Here.after(8n, Me9.At(h, m, j), k), +z: Gc.Tree, +v: Nt.Wd, +hv: Ss.Here.holds(k, z, v),
  +stays: Nd.Stays(Me9.At(h, m, j), Nt.Res.ret{v, Ss.Here.state(k)})) -> Hp.Ex(Ss.Here, i => Lifted(x, h, vs, z, v, Ss.Here.state(k), i)):
  match x fine h fl k after:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m0, +r, +g, +new, +old} Tuple{_, Tuple{+keeps0, +hl}} Ss.Here{+n, +s, +i, +new2, +old2} Tuple{+keeps, Tuple{+asked, Tuple{+b, Tuple{+es, +le}}}}:
      lift.regs(y, layout, q, max, st, ps, m0, r, g, new, old, room, m, keeps0, vs, good, few, hl, j, ej, n, s, i, new2, old2, ShQ.live.out(y, q, max, st, ps, n, s, i, new2, old2, live), ShQ.live.flats(y, q, max, st, ps, n, s, i, new2, old2, live), keeps, asked, b, Equal.trans(Gc.Regs, s, Hp.Regs.at(Hp.Regs.at(r, j), b), Hp.Regs.at(r, b), es, Rk.at.twice(r, j, b)),
        (%Rk.at.hp(r, j) : Gc.Le(b, Nat.add(8n, _)); le), z, v, hv,
        (%Me9.mem.of(n, s, i) : {Hp.Mem.words(Nu.n16(), _, 8n+j) == Hp.Mem.words(Nu.n16(), m, 8n+j) : List<&2, Nt.Wd>}; %Rk.at.hp(r, j) : {Hp.Mem.words(Nu.n16(), Me9.State.mem(Hp.State.of(n, s, i)), Nat.add(8n, _)) == Hp.Mem.words(Nu.n16(), m, Nat.add(8n, _)) : List<&2, Nt.Wd>}; stays))

def leaf.last(+q: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live0: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Nu.n16()), +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +k: List<&2, Word(8n)>, +p2: Nat, +sum: {Nat.add(Fl.Val.length(vs), 1n+p2) == 15n : Nat}, +u: Fl.Val, +g1: Ss.T(Re.Val.is_good(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}, Re.Place.fields{})), +c: Ss.Here, +t2: Nt.Wd, g: Linked.gone(x, h, vs, Sl.Name.leaf(), Fl.Val.con{u, Fl.Val.nil{}}, c, t2)) ->
  Packed(x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}})), 1n+p2, q, Me9.Fields(x, q, t2, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), c)):
  (+m2, (+e2, (es, (fl2, (links, up))))) = g
  +C = Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}))
  packed.eq(x, h, k, C, 1n+p2, q, Me9.Fields(x, q, t2, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), c), Me9.Fields(x, q, t2, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m2, e2)),
    Equal.cong(Nt.State, Nt.Res, s => Gc.Fn.run(q, Nt.Fn.rt{Rt.Rt.fields()}, Me9.Args(t2, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), s, Ss.Fix.fs(x)), Ss.Here.state(c), Ss.Here.state(Me9.At(h, m2, e2)), es),
    made.run(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}, 1n+p2, q, x, fine, h, live0, room, k, m2, e2, vs, good, fl2, sum, g1, Me9.Here.top(h), e2, K.le.refl(Me9.Here.top(h)), up, t2, links))

def leaf.two(+q: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live0: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Nu.n16()), +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(Fl.Val.length(vs), 15n), +fl: Filled(x, h, m, Me9.Here.top(h), vs), +k: List<&2, Word(8n)>, +p2: Nat, +sum: {Nat.add(Fl.Val.length(vs), 1n+p2) == 15n : Nat}, +u: Fl.Val, +g1: Ss.T(Re.Val.is_good(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}, Re.Place.fields{})), +w: Nt.Wd, +v: Nt.Wd, +t1: Nt.Wd, +c1: Ss.Here,
  +e1: {Nt.State.cell(Ss.Here.state(Me9.At(h, m, Me9.Here.top(h))), Nt.Cell.pair{Bk.Quan.Q1{}}, [v, Nt.Wd.lab{Me9.Unit.name()}]) == Nt.Made{t1, Ss.Here.state(c1)} : Nt.Made}, two: RlQ.Link.made(x, Nu.n28(), Me9.At(h, m, Me9.Here.top(h)), c1, Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.chain(Fl.Val.con{u, Fl.Val.nil{}}), Nt.Wd.lab{Sl.Name.leaf()}, t1)) ->
  Packed(x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}})), 1n+p2, q, Nt.Ins.run(1n+q, Me9.Fields.pairs(), [w, Nt.Wd.adr{Me9.Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Me9.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, v], Ss.Here.state(Me9.At(h, m, Me9.Here.top(h))), Ss.Fix.fs(x))):
  (+t2, (+c2, (+e2, +ln2))) = two
  +c = Me9.At(h, m, Me9.Here.top(h))
  +fs = Ss.Fix.fs(x)
  +ls = {[w, Nt.Wd.adr{Me9.Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Me9.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, v] : List<&2, Nt.Wd>}
  +l1 = {[w, Nt.Wd.adr{Me9.Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Me9.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, v, t1] : List<&2, Nt.Wd>}
  +l2 = {[w, Nt.Wd.adr{Me9.Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Me9.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, v, t1, t2] : List<&2, Nt.Wd>}
  +go = Rt.Go(Rt.Rt.fields(), [Rt.L(8n), Rt.L(1n), Rt.L(2n), Rt.L(3n), Rt.L(4n), Rt.L(5n)])
  +i2 = Rt.Two(Rt.Lab(Sl.Name.leaf()), Rt.L(7n), go)
  +C = Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}))
  packed.eq(x, h, k, C, 1n+p2, q, Nt.Ins.run(1n+q, Me9.Fields.pairs(), ls, Ss.Here.state(c), fs), Me9.Fields(x, q, t2, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), c2),
    Equal.trans(Nt.Res, Nt.Ins.run(1n+q, Me9.Fields.pairs(), ls, Ss.Here.state(c), fs), Nt.Ins.run(1n+q, i2, l1, Ss.Here.state(c1), fs), Me9.Fields(x, q, t2, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), c2),
      Rs.two.run(x, 1n+q, Rt.L(6n), Rt.Lab(Me9.Unit.name()), i2, ls, c, v, Nt.Wd.lab{Me9.Unit.name()}, t1, c1, Rk.exp.loc(c, 6n, ls, v, {==}), Rk.exp.imm(c, Nt.Wd.lab{Me9.Unit.name()}, ls), e1),
      Equal.trans(Nt.Res, Nt.Ins.run(1n+q, i2, l1, Ss.Here.state(c1), fs), Nt.Ins.run(1n+q, go, l2, Ss.Here.state(c2), fs), Me9.Fields(x, q, t2, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), c2),
        Rs.two.run(x, 1n+q, Rt.Lab(Sl.Name.leaf()), Rt.L(7n), go, l1, c1, Nt.Wd.lab{Sl.Name.leaf()}, t1, t2, c2, Rk.exp.imm(c1, Nt.Wd.lab{Sl.Name.leaf()}, l1), Rk.exp.loc(c1, 7n, l1, t1, {==}), e2),
        Me9.jump.leaf(x, q, c2, w, Me9.Here.hp(h), Fl.Val.length(vs), k, Me9.Flag(Fl.Val.is_data.go(vs, True{})), v, t1, t2))),
    leaf.last(q, x, fine, h, live0, room, vs, good, k, p2, sum, u, g1, c2, t2, gone.linked(x, fine, h, live0, room, m, vs, good, few, fl, Sl.Name.leaf(), Fl.Val.con{u, Fl.Val.nil{}}, Nu.n28(), c2, t2, ln2)))

def leaf.one(+q: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live0: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Nu.n16()), +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(Fl.Val.length(vs), 15n), +fl: Filled(x, h, m, Me9.Here.top(h), vs), +k: List<&2, Word(8n)>, +p2: Nat, +sum: {Nat.add(Fl.Val.length(vs), 1n+p2) == 15n : Nat}, +u: Fl.Val, +g2: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.nil{}}, Re.Place.fields{})), +g1: Ss.T(Re.Val.is_good(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}, Re.Place.fields{})), +w: Nt.Wd, +v: Nt.Wd,
  one: RlQ.Link.made(x, Nu.n30(), Me9.At(h, m, Me9.Here.top(h)), Me9.At(h, m, Me9.Here.top(h)), u, Fl.Val.lab{Me9.Unit.name()}, v, Nt.Wd.lab{Me9.Unit.name()})) ->
  Packed(x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}})), 1n+p2, q, Nt.Ins.run(1n+q, Me9.Fields.pairs(), [w, Nt.Wd.adr{Me9.Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Me9.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, v], Ss.Here.state(Me9.At(h, m, Me9.Here.top(h))), Ss.Fix.fs(x))):
  (+t1, (+c1, (+e1, +ln1))) = one
  +c = Me9.At(h, m, Me9.Here.top(h))
  leaf.two(q, x, fine, h, live0, room, m, vs, good, few, fl, k, p2, sum, u, g1, w, v, t1, c1, e1,
    RlQ.link.step(x, fine, Nu.n28(), c, filled.live(x, h, m, Me9.Here.top(h), vs, fl), split.fits(x, fine, h, room, m), c1, Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.chain(Fl.Val.con{u, Fl.Val.nil{}}), Nt.Wd.lab{Sl.Name.leaf()}, t1, ln1, Me9.lab.old(c, c1, Sl.Name.leaf()), {==}, {==}, Sg.chain.term(Fl.Val.con{u, Fl.Val.nil{}}), Sg.chain.good(Fl.Val.con{u, Fl.Val.nil{}}, g2)))

def leaf.pairs(+q: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live0: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Nu.n16()), +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(Fl.Val.length(vs), 15n), +fl: Filled(x, h, m, Me9.Here.top(h), vs), +k: List<&2, Word(8n)>, +p2: Nat, +sum: {Nat.add(Fl.Val.length(vs), 1n+p2) == 15n : Nat}, +u: Fl.Val, +g2: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.nil{}}, Re.Place.fields{})), +g1: Ss.T(Re.Val.is_good(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}, Re.Place.fields{})), +w: Nt.Wd, +v: Nt.Wd,
  +hv: Ss.Here.holds(Me9.At(h, m, Me9.Here.top(h)), Re.Tree.of(u), v)) ->
  Packed(x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}})), 1n+p2, q, Nt.Ins.run(1n+q, Me9.Fields.pairs(), [w, Nt.Wd.adr{Me9.Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Me9.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, v], Ss.Here.state(Me9.At(h, m, Me9.Here.top(h))), Ss.Fix.fs(x))):
  +c = Me9.At(h, m, Me9.Here.top(h))
  +lv = filled.live(x, h, m, Me9.Here.top(h), vs, fl)
  leaf.one(q, x, fine, h, live0, room, m, vs, good, few, fl, k, p2, sum, u, g2, g1, w, v,
    RlQ.link.step(x, fine, Nu.n30(), c, lv, split.fits(x, fine, h, room, m), c, u, Fl.Val.lab{Me9.Unit.name()}, v, Nt.Wd.lab{Me9.Unit.name()}, RlQ.link.none(x, c, lv), Rs.old.self(c, Re.Tree.of(u), v, hv), Rk.field.term(u, Fl.Val.nil{}, g2), Rk.field.good(u, Fl.Val.nil{}, g2), {==}, {==}))

def leaf.lifted(+q: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live0: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Nu.n16()), +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(Fl.Val.length(vs), 15n), +k: List<&2, Word(8n)>, +p2: Nat, +sum: {Nat.add(Fl.Val.length(vs), 1n+p2) == 15n : Nat}, +u: Fl.Val, +g2: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.nil{}}, Re.Place.fields{})), +g1: Ss.T(Re.Val.is_good(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}, Re.Place.fields{})), +w: Nt.Wd, +v: Nt.Wd, +c: Ss.Here, l: Hp.Ex(Ss.Here, i => Lifted(x, h, vs, Re.Tree.of(u), v, Ss.Here.state(c), i))) ->
  Packed(x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}})), 1n+p2, q, Nt.Ins.run(1n+q, Me9.Fields.back.leaf(), [w, Nt.Wd.adr{Me9.Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Me9.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, v], Ss.Here.state(c), Ss.Fix.fs(x))):
  (+i, ((+live, (+rm, (+after, eh0))), (+n, (+fl2, (+es, hv))))) = l
  +eh = {eh0 : {Me9.Here.hp(i) == Me9.Here.hp(h) : Nat}}
  +over = {(live, (rm, (after, eh))) : Over(x, h, i)}
  +fs = Ss.Fix.fs(x)
  +C = Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}))
  +ls = {[w, Nt.Wd.adr{Me9.Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Me9.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, v] : List<&2, Nt.Wd>}
  +s1 = Nt.State.set(Ss.Here.state(c), Nt.Reg.hp(), Nt.Wd.adr{Me9.Here.top(h)})
  packed.eq(x, h, k, C, 1n+p2, q, Nt.Ins.run(1n+q, Me9.Fields.back.leaf(), ls, Ss.Here.state(c), fs), Nt.Ins.run(1n+q, Me9.Fields.pairs(), ls, Ss.Here.state(Me9.At(i, n, Me9.Here.top(i))), fs),
    Equal.trans(Nt.Res, Nt.Ins.run(1n+q, Me9.Fields.back.leaf(), ls, Ss.Here.state(c), fs), Nt.Ins.run(1n+q, Me9.Fields.pairs(), ls, s1, fs), Nt.Ins.run(1n+q, Me9.Fields.pairs(), ls, Ss.Here.state(Me9.At(i, n, Me9.Here.top(i))), fs),
      Rk.run.set(1n+q, Nt.Reg.hp(), Rt.Plus(Rt.L(1n), Rt.N(Nu.n16())), Me9.Fields.pairs(), ls, Ss.Here.state(c), fs, Nt.Wd.adr{Me9.Here.top(h)},
        Rk.exp.op(c, Nt.Op.plus{}, Rt.L(1n), Rt.N(Nu.n16()), ls, Nt.Wd.adr{Me9.Here.hp(h)}, Nt.Wd.num{Nu.n16()}, Some{Nt.Wd.adr{Me9.Here.top(h)}}, Rk.exp.loc(c, 1n, ls, Nt.Wd.adr{Me9.Here.hp(h)}, {==}), Rk.exp.imm(c, Nt.Wd.num{Nu.n16()}, ls), O.plus(Me9.Here.hp(h), Nu.n16(), top.fits(x, fine, h, live0, room, Me9.Here.top(h), K.le.refl(Me9.Here.top(h)))))),
      Equal.cong(Nt.State, Nt.Res, s => Nt.Ins.run(1n+q, Me9.Fields.pairs(), ls, s, fs), s1, Ss.Here.state(Me9.At(i, n, Me9.Here.top(i))), es)),
    packed.over(x, h, i, over, k, C, 1n+p2, q, Nt.Ins.run(1n+q, Me9.Fields.pairs(), ls, Ss.Here.state(Me9.At(i, n, Me9.Here.top(i))), fs),
      (%eh : Packed(x, i, k, C, 1n+p2, q, Nt.Ins.run(1n+q, Me9.Fields.pairs(), [w, Nt.Wd.adr{_}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Me9.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, v], Ss.Here.state(Me9.At(i, n, Me9.Here.top(i))), fs));
        leaf.pairs(q, x, fine, i, live, rm, n, vs, good, few, fl2, k, p2, sum, u, g2, g1, w, v, hv))))

def leaf.then(+q: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live0: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Nu.n16()), +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(Fl.Val.length(vs), 15n), +fl: Filled(x, h, m, Me9.Here.top(h), vs), +k: List<&2, Word(8n)>, +p2: Nat, +sum: {Nat.add(Fl.Val.length(vs), 1n+p2) == 15n : Nat}, +u: Fl.Val, +g2: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.nil{}}, Re.Place.fields{})), +g1: Ss.T(Re.Val.is_good(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}, Re.Place.fields{})), +w: Nt.Wd,
  +j: Nat, +ej: {Me9.Here.hp(h) == 8n+j : Nat}, +r: Nt.Res, o: Gc.Alt(Ss.Ends.more(Nd.Leaf.steps(x), q, r), NdQ.Clear(x, Me9.At(h, m, j), Re.Tree.of(u), r))) ->
  Packed(x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}})), Me9.Bound(x, 1n+p2), 1n+q, Me9.Leaf.after(x, 1n+q, Me9.Args(w, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), r)):
  match o:
    case Inl{Tuple{e, lt}}:
      %Equal.sym(Nt.Res, r, Nt.Res.more{}, e) : Packed(x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}})), Me9.Bound(x, 1n+p2), 1n+q, Me9.Leaf.after(x, 1n+q, Me9.Args(w, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), _))
      Inl{({==}, Me9.leaf.less(x, q, 1n+p2, lt))}
    case Inr{Tuple{Tuple{+v, Tuple{+c, Tuple{+e, Tuple{+live, Tuple{+after, hv}}}}}, stays}}:
      +st2 = {(%e : Nd.Stays(Me9.At(h, m, j), _); stays) : Nd.Stays(Me9.At(h, m, j), Nt.Res.ret{v, Ss.Here.state(c)})}
      %Equal.sym(Nt.Res, r, Nt.Res.ret{v, Ss.Here.state(c)}, e) : Packed(x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}})), Me9.Bound(x, 1n+p2), 1n+q, Me9.Leaf.after(x, 1n+q, Me9.Args(w, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), _))
      +run = Nt.Ins.run(1n+q, Me9.Fields.back.leaf(), [w, Nt.Wd.adr{Me9.Here.hp(h)}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Me9.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{0n}, v], Ss.Here.state(c), Ss.Fix.fs(x))
      +C = Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}))
      packed.more(x, h, k, C, 2n+p2, Me9.Bound(x, 1n+p2), Me9.steps.le(x, p2), 1n+q, run, packed.step(x, h, k, C, 1n+p2, q, run, run, {==},
        leaf.lifted(q, x, fine, h, live0, room, vs, good, few, k, p2, sum, u, g2, g1, w, v, c, lift(x, fine, h, room, m, vs, good, few, fl, j, ej, c, live, after, Re.Tree.of(u), v, hv, st2))))

def low.exp(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live0: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Nu.n16()), +j: Nat, +ej: {Me9.Here.hp(h) == 8n+j : Nat}, +c: Ss.Here, +ls: List<&2, Nt.Wd>, get: {Nt.Wds.get(ls, 1n) == Some{Nt.Wd.adr{Me9.Here.hp(h)}} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(Ss.Here.state(c), Nt.Exp.op{Nt.Op.minus{}, Rt.L(1n), Rt.N(Sl.Row.most())}, ls) == Some{Nt.Wd.adr{j}} : Maybe<&2, Nt.Wd>}:
  Rk.exp.op(c, Nt.Op.minus{}, Rt.L(1n), Rt.N(Sl.Row.most()), ls, Nt.Wd.adr{Me9.Here.hp(h)}, Nt.Wd.num{Sl.Row.most()}, Some{Nt.Wd.adr{j}}, Rk.exp.loc(c, 1n, ls, Nt.Wd.adr{Me9.Here.hp(h)}, get), Rk.exp.imm(c, Nt.Wd.num{Sl.Row.most()}, ls),
    (%K.sub.zero(j) : {Nt.Op.run(Nt.Op.minus{}, Nt.Wd.adr{Me9.Here.hp(h)}, Nt.Wd.num{Sl.Row.most()}) == Some{Nt.Wd.adr{_}} : Maybe<&2, Nt.Wd>}; %Equal.sym(Nat, Me9.Here.hp(h), 8n+j, ej) : {Nt.Op.run(Nt.Op.minus{}, Nt.Wd.adr{_}, Nt.Wd.num{Sl.Row.most()}) == Some{Nt.Wd.adr{Nat.sub(j, 0n)}} : Maybe<&2, Nt.Wd>};
      O.minus(8n+j, 8n, K.le.of_zero(j), (%Equal.sym(Nat, Nat.sub(j, 0n), j, K.sub.zero(j)) : {Nt.Nat.fits(_) == True{} : Bool}; top.fits(x, fine, h, live0, room, j, (%Equal.sym(Nat, Me9.Here.hp(h), 8n+j, ej) : Gc.Le(j, Nat.add(Nu.n16(), _)); L.le.up(Nu.n24(), j)))))))

def leaf.call(n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live0: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Nu.n16()), +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(Fl.Val.length(vs), 15n), +fl: Filled(x, h, m, Me9.Here.top(h), vs), +k: List<&2, Word(8n)>, +p2: Nat, +sum: {Nat.add(Fl.Val.length(vs), 1n+p2) == 15n : Nat}, +u: Fl.Val, +g2: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.nil{}}, Re.Place.fields{})), +g1: Ss.T(Re.Val.is_good(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}, Re.Place.fields{})), +w: Nt.Wd,
  +d: Bool, +f: Ah.Flat(Gc.Tree.cell{Nd.Leaf(), d, Nd.One(Re.Tree.of(u))}, m, w), +j: Nat, +ej: {Me9.Here.hp(h) == 8n+j : Nat}, +live: SsQ.Here.live(x, Me9.At(h, m, j)), +rm: Ss.Here.room(Me9.At(h, m, j), Nu.n24())) ->
  Packed(x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}})), Me9.Bound(x, 1n+p2), n, Nt.Ins.run(n, Me9.Fields.leaf.call(), Me9.Args(w, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Ss.Here.state(Me9.At(h, m, j)), Ss.Fix.fs(x))):
  match n:
    case 0n:
      Inl{({==}, {==})}
    case 1n+(+q):
      +hj = Me9.At(h, m, j)
      +ls = Me9.Args(w, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}))
      +r = Ss.Helper.run(x, q, Sl.Rt.leaf(), [w], hj)
      packed.eq(x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}})), Me9.Bound(x, 1n+p2), 1n+q, Nt.Ins.run(1n+q, Me9.Fields.leaf.call(), ls, Ss.Here.state(hj), Ss.Fix.fs(x)), Me9.Leaf.after(x, 1n+q, ls, r),
        Sr.run.call(q, Sl.Rt.leaf(), [Rt.L(0n)], Me9.Fields.back.leaf(), ls, Ss.Here.state(hj), Ss.Fix.fs(x), [w], r, Rk.exps.con(hj, Rt.L(0n), Nil{}, ls, w, Nil{}, Rk.exp.loc(hj, 0n, ls, w, {==}), Rk.exps.nil(hj, ls)), {==}),
        leaf.then(q, x, fine, h, live0, room, m, vs, good, few, fl, k, p2, sum, u, g2, g1, w, j, ej, r, NdQ.leaf.clear(x, fine, hj, live, Sh.room.less(hj, 8n, Nu.n16(), rm), d, Re.Tree.of(u), w, (%Me9.mem.at(h, m, j) : Ah.Flat(Gc.Tree.cell{Nd.Leaf(), d, Nd.One(Re.Tree.of(u))}, _, w); f), q)))

def leaf.run(+n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live0: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Nu.n16()), +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(Fl.Val.length(vs), 15n), +fl: Filled(x, h, m, Me9.Here.top(h), vs), +k: List<&2, Word(8n)>, +p2: Nat, +sum: {Nat.add(Fl.Val.length(vs), 1n+p2) == 15n : Nat}, +u: Fl.Val, +g2: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.nil{}}, Re.Place.fields{})), +w: Nt.Wd,
  +d: Bool, +f: Ah.Flat(Gc.Tree.cell{Nd.Leaf(), d, Nd.One(Re.Tree.of(u))}, m, w), low: Low(x, h, m)) ->
  Packed(x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}})), Me9.Bound(x, 1n+p2), n, Me9.Runs(x, n, Me9.Fields.leaf(), Me9.Args(w, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h)))):
  (+j, (+ej, (+live, rm))) = low
  +c = Me9.At(h, m, Me9.Here.top(h))
  +ls = Me9.Args(w, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}))
  +fs = Ss.Fix.fs(x)
  packed.eq(x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}})), Me9.Bound(x, 1n+p2), n, Me9.Runs(x, n, Me9.Fields.leaf(), ls, c), Nt.Ins.run(n, Me9.Fields.leaf.call(), ls, Ss.Here.state(Me9.At(h, m, j)), fs),
    Equal.trans(Nt.Res, Me9.Runs(x, n, Me9.Fields.leaf(), ls, c), Nt.Ins.run(n, Me9.Fields.leaf.call(), ls, Nt.State.set(Ss.Here.state(c), Nt.Reg.hp(), Nt.Wd.adr{j}), fs), Nt.Ins.run(n, Me9.Fields.leaf.call(), ls, Ss.Here.state(Me9.At(h, m, j)), fs),
      Rk.run.set(n, Nt.Reg.hp(), Nt.Exp.op{Nt.Op.minus{}, Rt.L(1n), Rt.N(Sl.Row.most())}, Me9.Fields.leaf.call(), ls, Ss.Here.state(c), fs, Nt.Wd.adr{j}, low.exp(x, fine, h, live0, room, j, ej, c, ls, {==})),
      Equal.cong(Nt.State, Nt.Res, s => Nt.Ins.run(n, Me9.Fields.leaf.call(), ls, s, fs), Nt.State.set(Ss.Here.state(c), Nt.Reg.hp(), Nt.Wd.adr{j}), Ss.Here.state(Me9.At(h, m, j)), Me9.set.hp(h, m, Me9.Here.top(h), j))),
    leaf.call(n, x, fine, h, live0, room, m, vs, good, few, fl, k, p2, sum, u, g2, K.and.i(True{}, Re.Val.is_good(Fl.Val.con{u, Fl.Val.nil{}}, Re.Place.fields{}), {==}, g2), w, d, f, j, ej, live, rm))

def ctor.call(n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live0: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Nu.n16()), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(x, h, m, Me9.Here.top(h), vs), +p2: Nat, +sum: {Nat.add(Fl.Val.length(vs), 1n+p2) == 15n : Nat}, +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), +gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +other: {Ss.Is.pair(v) == False{} : Bool}, +hw: Ss.Here.holds(Me9.At(h, m, Me9.Here.top(h)), Re.Tree.of(v), Sv.Val.word(v, a)), +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +ev: {Fl.Val.view(v) == Some{Fl.View{k2, vs2}} : Maybe<&2, Fl.View>}, +no: {Rs.Is.one(Sv.Val.word(v, a)) == False{} : Bool},
  way: {Me9.Fields(x, n, Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))) == Me9.Runs(x, n, Me9.Fields.call(), Me9.Args(Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))) : Nt.Res}) -> Packed(x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{k2}, vs2}), 1n+p2), Fl.Val.con{Fl.Val.lab{k2}, vs2})), Me9.Bound(x, 1n+p2), n, Me9.Fields(x, n, Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))):
  match n way:
    case 0n w0:
      Inl{(w0, {==})}
    case 1n+(+q) +w1:
      +some = K.le.trans(Fl.Val.length(vs), 1n+Fl.Val.length(vs), 15n, K.le.succ(Fl.Val.length(vs), Fl.Val.length(vs), K.le.refl(Fl.Val.length(vs))), Me9.few.of(Fl.Val.length(vs), p2, sum))
      ctor.after(q, x, fine, h, live0, room, k, m, vs, good, k2, vs2, (%ev : Ss.T(Sg.Fields.good(_)); Sg.view.good(v, gv)), p2, sum, Sv.Val.word(v, a), w1, gone.run(x, fine, h, live0, room, m, vs, good, some, fl, v, a, term, gv, other, hw, k2, vs2, ev, no, q))

def ctor.leaf(+n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live0: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Nu.n16()), +base: Base(x, h), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(x, h, m, Me9.Here.top(h), vs), +p2: Nat, +sum: {Nat.add(Fl.Val.length(vs), 1n+p2) == 15n : Nat}, +v: Fl.Val, +a: Sv.Ad, +gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +ev: {Fl.Val.view(v) == Some{Fl.View{k2, vs2}} : Maybe<&2, Fl.View>}, +way: {Me9.Fields(x, n, Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))) == Me9.Runs(x, n, Me9.Fields.leaf(), Me9.Args(Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))) : Nt.Res}, l: Me9.Leafy(v, Sv.Val.word(v, a), Sf.Here.mem(Me9.At(h, m, Me9.Here.top(h))))) -> Packed(x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{k2}, vs2}), 1n+p2), Fl.Val.con{Fl.Val.lab{k2}, vs2})), Me9.Bound(x, 1n+p2), n, Me9.Fields(x, n, Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))):
  (+u, (+d, (+ve, +f))) = l
  +w = Sv.Val.word(v, a)
  +some = {K.le.trans(Fl.Val.length(vs), 1n+Fl.Val.length(vs), 15n, K.le.succ(Fl.Val.length(vs), Fl.Val.length(vs), K.le.refl(Fl.Val.length(vs))), Me9.few.of(Fl.Val.length(vs), p2, sum)) : Gc.Le(Fl.Val.length(vs), 15n)}
  +g2 = {(%ve : Ss.T(Sg.Fields.good(_)); Sg.view.good(v, gv)) : Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.nil{}}, Re.Place.fields{}))}
  +eq = {Equal.cong(Maybe<&2, Fl.View>, Fl.Val, y => Me9.View.all(y), Some{Fl.View{k2, vs2}}, Some{Fl.View{Sl.Name.leaf(), Fl.Val.con{u, Fl.Val.nil{}}}}, Equal.trans(Maybe<&2, Fl.View>, Some{Fl.View{k2, vs2}}, Fl.Val.view(v), Some{Fl.View{Sl.Name.leaf(), Fl.Val.con{u, Fl.Val.nil{}}}}, Equal.sym(Maybe<&2, Fl.View>, Fl.Val.view(v), Some{Fl.View{k2, vs2}}, ev), ve)) : {Fl.Val.con{Fl.Val.lab{k2}, vs2} == Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}} : Fl.Val}}
  %Equal.sym(Fl.Val, Fl.Val.con{Fl.Val.lab{k2}, vs2}, Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}, eq) : Packed(x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(_), 1n+p2), _)), Me9.Bound(x, 1n+p2), n, Me9.Fields(x, n, Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))))
  packed.eq(x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}}), 1n+p2), Fl.Val.con{Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.con{u, Fl.Val.nil{}}})), Me9.Bound(x, 1n+p2), n, Me9.Fields(x, n, Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))), Me9.Runs(x, n, Me9.Fields.leaf(), Me9.Args(Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))), way,
    leaf.run(n, x, fine, h, live0, room, m, vs, good, some, fl, k, p2, sum, u, g2, w, d, (%Equal.sym(List<&2, Nt.Wd>, m, Sf.Here.mem(Me9.At(h, m, Me9.Here.top(h))), Me9.mem.at(h, m, Me9.Here.top(h))) : Ah.Flat(Gc.Tree.cell{Nd.Leaf(), d, Nd.One(Re.Tree.of(u))}, _, w); f), low.of(x, h, m, vs, fl, base)))

def ctor.run(+n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live0: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Nu.n16()), +base: Base(x, h), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(x, h, m, Me9.Here.top(h), vs), +p2: Nat, +sum: {Nat.add(Fl.Val.length(vs), 1n+p2) == 15n : Nat}, +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), +gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +other: {Ss.Is.pair(v) == False{} : Bool}, +hw: Ss.Here.holds(Me9.At(h, m, Me9.Here.top(h)), Re.Tree.of(v), Sv.Val.word(v, a)), +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +ev: {Fl.Val.view(v) == Some{Fl.View{k2, vs2}} : Maybe<&2, Fl.View>}, +to: {Me9.Fields(x, n, Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))) == Me9.Runs(x, n, Me9.Fields.open(), Me9.Args(Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))) : Nt.Res}, o: Me9.Way(x, n, Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))) -> Packed(x, h, k, Me9.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{k2}, vs2}), 1n+p2), Fl.Val.con{Fl.Val.lab{k2}, vs2})), Me9.Bound(x, 1n+p2), n, Me9.Fields(x, n, Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))):
  match o:
    case Inl{Tuple{+no, e}}:
      ctor.call(n, x, fine, h, live0, room, k, m, vs, good, fl, p2, sum, v, a, term, gv, other, hw, k2, vs2, ev, no, Equal.trans(Nt.Res, Me9.Fields(x, n, Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))), Me9.Runs(x, n, Me9.Fields.open(), Me9.Args(Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))), Me9.Runs(x, n, Me9.Fields.call(), Me9.Args(Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))), to, e))
    case Inr{Tuple{+one, e}}:
      ctor.leaf(n, x, fine, h, live0, room, base, k, m, vs, good, fl, p2, sum, v, a, gv, k2, vs2, ev, Equal.trans(Nt.Res, Me9.Fields(x, n, Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))), Me9.Runs(x, n, Me9.Fields.open(), Me9.Args(Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))), Me9.Runs(x, n, Me9.Fields.leaf(), Me9.Args(Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), Me9.At(h, m, Me9.Here.top(h))), to, e), Me9.leafy(v, a, Me9.At(h, m, Me9.Here.top(h)), term, gv, other, hw, one))

def other.more(c: Maybe<&2, Fl.View>, +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live0: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Nu.n16()), +base: Base(x, h), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(x, h, m, Me9.Here.top(h), vs), +p2: Nat, +sum: {Nat.add(Fl.Val.length(vs), 1n+p2) == 15n : Nat}, +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), +gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +other: {Ss.Is.pair(v) == False{} : Bool}, +hw: Ss.Here.holds(Me9.At(h, m, Me9.Here.top(h)), Re.Tree.of(v), Sv.Val.word(v, a)), +ev: {Fl.Val.view(v) == c : Maybe<&2, Fl.View>}, +h1: {Nt.Test.run(Nt.Test.lab{Me9.Unit.name()}, Sv.Val.word(v, a), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>},
  h5: {Nt.Test.run(Nt.Test.is_ctor{}, Sv.Val.word(v, a), Nt.Wd.none{}) == Some{Me9.Is.some(c)} : Maybe<&2, Bool>}) -> Packed(x, h, k, Me9.Total(vs, Fl.Fields.view(c, 1n+p2)), Me9.Bound(x, 1n+p2), n, Me9.Fields(x, n, Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))):
  match c h5:
    case None{} g5:
      odd.packed(n, x, h, live0, room, k, m, Me9.Here.top(h), vs, fl, Me9.Bound(x, 1n+p2), Me9.Fields(x, n, Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))), Me9.fields.none(x, n, Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)), h1, M.ne.lt(Fl.Val.length(vs), 15n, Me9.few.of(Fl.Val.length(vs), p2, sum)), Me9.quan.no(v, Bk.Quan.Q1{}, a, term, other), Me9.quan.no(v, Bk.Quan.Q2{}, a, term, other), g5))
    case Some{Fl.View{+k2, +vs2}} g5:
      %Equal.sym(Bool, Nat.is_lt(Fl.Val.length(vs2), 1n+p2), Nat.is_le(1n+Fl.Val.length(vs2), 1n+p2), Me9.lt.is(Fl.Val.length(vs2), 1n+p2)) : Packed(x, h, k, Me9.Total(vs, Fl.Fields.ctor(_, Fl.Val.con{Fl.Val.lab{k2}, vs2})), Me9.Bound(x, 1n+p2), n, Me9.Fields(x, n, Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))))
      ctor.run(n, x, fine, h, live0, room, base, k, m, vs, good, fl, p2, sum, v, a, term, gv, other, hw, k2, vs2, ev, Me9.fields.ctor(x, n, Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)), h1, M.ne.lt(Fl.Val.length(vs), 15n, Me9.few.of(Fl.Val.length(vs), p2, sum)), Me9.quan.no(v, Bk.Quan.Q1{}, a, term, other), Me9.quan.no(v, Bk.Quan.Q2{}, a, term, other), g5),
        Me9.open.way(Sv.Val.word(v, a), Me9.Is.leaf(v), x, n, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)), Sk.known(v, a, term), Sk.test.exact(v, Sl.Name.leaf(), 1n, a, term)))

def other.at(p: Nat, c: Maybe<&2, Fl.View>, +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live0: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Nu.n16()), +base: Base(x, h), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(x, h, m, Me9.Here.top(h), vs), +sum: {Nat.add(Fl.Val.length(vs), p) == 15n : Nat}, +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), +gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +label: {Sv.Is.label(v) == False{} : Bool}, +other: {Ss.Is.pair(v) == False{} : Bool}, +hw: Ss.Here.holds(Me9.At(h, m, Me9.Here.top(h)), Re.Tree.of(v), Sv.Val.word(v, a)), +ev: {Fl.Val.view(v) == c : Maybe<&2, Fl.View>}) -> Packed(x, h, k, Me9.Total(vs, Fl.Fields.view(c, p)), Me9.Bound(x, p), n, Me9.Fields(x, n, Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))):
  match p c:
    case 0n Some{Fl.View{+k2, +vs2}}:
      +h1 = Equal.trans(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.lab{Me9.Unit.name()}, Sv.Val.word(v, a), Nt.Wd.none{}), Some{Sv.Is.lab(v, Me9.Unit.name())}, Some{False{}}, Sv.test.lab(v, Me9.Unit.name(), a, Nt.Wd.none{}, term), Equal.cong(Bool, Maybe<&2, Bool>, b => Some{b}, Sv.Is.lab(v, Me9.Unit.name()), False{}, Me9.lab.no(v, Me9.Unit.name(), label)))
      %Equal.sym(Bool, Nat.is_lt(Fl.Val.length(vs2), 0n), False{}, K.lt.none(Fl.Val.length(vs2))) : Packed(x, h, k, Me9.Total(vs, Fl.Fields.ctor(_, Fl.Val.con{Fl.Val.lab{k2}, vs2})), Me9.Bound(x, 0n), n, Me9.Fields(x, n, Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))))
      odd.packed(n, x, h, live0, room, k, m, Me9.Here.top(h), vs, fl, Me9.Bound(x, 0n), Me9.Fields(x, n, Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))), Me9.fields.full(x, n, Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)), h1, Me9.full.of(Fl.Val.length(vs), sum)))
    case 0n None{}:
      +h1 = Equal.trans(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.lab{Me9.Unit.name()}, Sv.Val.word(v, a), Nt.Wd.none{}), Some{Sv.Is.lab(v, Me9.Unit.name())}, Some{False{}}, Sv.test.lab(v, Me9.Unit.name(), a, Nt.Wd.none{}, term), Equal.cong(Bool, Maybe<&2, Bool>, b => Some{b}, Sv.Is.lab(v, Me9.Unit.name()), False{}, Me9.lab.no(v, Me9.Unit.name(), label)))
      odd.packed(n, x, h, live0, room, k, m, Me9.Here.top(h), vs, fl, Me9.Bound(x, 0n), Me9.Fields(x, n, Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))), Me9.fields.full(x, n, Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)), h1, Me9.full.of(Fl.Val.length(vs), sum)))
    case 1n+(+p2) +c1:
      +h1 = Equal.trans(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.lab{Me9.Unit.name()}, Sv.Val.word(v, a), Nt.Wd.none{}), Some{Sv.Is.lab(v, Me9.Unit.name())}, Some{False{}}, Sv.test.lab(v, Me9.Unit.name(), a, Nt.Wd.none{}, term), Equal.cong(Bool, Maybe<&2, Bool>, b => Some{b}, Sv.Is.lab(v, Me9.Unit.name()), False{}, Me9.lab.no(v, Me9.Unit.name(), label)))
      +h5 = Equal.trans(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.is_ctor{}, Sv.Val.word(v, a), Nt.Wd.none{}), Some{Sv.Is.ctor(v)}, Some{Me9.Is.some(c1)}, Sv.test.is_ctor(v, a, Nt.Wd.none{}, term),
        Equal.cong(Bool, Maybe<&2, Bool>, b => Some{b}, Sv.Is.ctor(v), Me9.Is.some(c1), Equal.trans(Bool, Sv.Is.ctor(v), Me9.Is.some(Fl.Val.view(v)), Me9.Is.some(c1), Me9.ctor.view(v, term), Equal.cong(Maybe<&2, Fl.View>, Bool, o => Me9.Is.some(o), Fl.Val.view(v), c1, ev))))
      other.more(c1, n, x, fine, h, live0, room, base, k, m, vs, good, fl, p2, sum, v, a, term, gv, other, hw, ev, h1, h5)

def lab.run(b: Bool, p: Nat, +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live0: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Nu.n16()), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(x, h, m, Me9.Here.top(h), vs), +sum: {Nat.add(Fl.Val.length(vs), p) == 15n : Nat}, +k0: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(k0, Me9.Unit.name()) == b : Bool}) -> Packed(x, h, k, Me9.Total(vs, Fl.Fields.end(b)), Me9.Bound(x, p), n, Me9.Fields(x, n, Nt.Wd.lab{k0}, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))):
  match b p:
    case True{} +p0:
      end.run(n, x, fine, h, live0, room, k, m, Me9.Here.top(h), vs, good, fl, Me9.all.of(Fl.Val.length(vs), p0, sum), Me9.Bound(x, p0), Nt.Wd.lab{k0}, Equal.cong(Bool, Maybe<&2, Bool>, o => Some{o}, Sd.Name.is_eq(k0, Me9.Unit.name()), True{}, e))
    case False{} 0n:
      odd.packed(n, x, h, live0, room, k, m, Me9.Here.top(h), vs, fl, Me9.Bound(x, 0n), Me9.Fields(x, n, Nt.Wd.lab{k0}, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))), Me9.fields.full(x, n, Nt.Wd.lab{k0}, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)), Equal.cong(Bool, Maybe<&2, Bool>, o => Some{o}, Sd.Name.is_eq(k0, Me9.Unit.name()), False{}, e), Me9.full.of(Fl.Val.length(vs), sum)))
    case False{} 1n+(+p2):
      odd.packed(n, x, h, live0, room, k, m, Me9.Here.top(h), vs, fl, Me9.Bound(x, 1n+p2), Me9.Fields(x, n, Nt.Wd.lab{k0}, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))), Me9.fields.none(x, n, Nt.Wd.lab{k0}, Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)), Equal.cong(Bool, Maybe<&2, Bool>, o => Some{o}, Sd.Name.is_eq(k0, Me9.Unit.name()), False{}, e), M.ne.lt(Fl.Val.length(vs), 15n, Me9.few.of(Fl.Val.length(vs), p2, sum)), {==}, {==}, {==}))

def fields.other(+p0: Nat, +v0: Fl.Val, +a: Sv.Ad, +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live0: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Nu.n16()), +base: Base(x, h), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(x, h, m, Me9.Here.top(h), vs), +sum: {Nat.add(Fl.Val.length(vs), p0) == 15n : Nat}, +term: Ss.T(Fl.Val.is_term(v0)), +gv: Ss.T(Re.Val.is_good(v0, Re.Place.value{})), +hw: Ss.Here.holds(Me9.At(h, m, Me9.Here.top(h)), Re.Tree.of(v0), Sv.Val.word(v0, a)), +lb: {Sv.Is.label(v0) == False{} : Bool}, +ot: {Ss.Is.pair(v0) == False{} : Bool}) -> Packed(x, h, k, Me9.Total(vs, Fl.Val.fields(p0, v0)), Me9.Bound(x, p0), n, Me9.Fields(x, n, Sv.Val.word(v0, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))):
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.fields(p0, v0), Fl.Fields.view(Fl.Val.view(v0), p0), Me9.fields.view(p0, v0, lb, ot)) : Packed(x, h, k, Me9.Total(vs, _), Me9.Bound(x, p0), n, Me9.Fields(x, n, Sv.Val.word(v0, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))))
  other.at(p0, Fl.Val.view(v0), n, x, fine, h, live0, room, base, k, m, vs, good, fl, sum, v0, a, term, gv, lb, ot, hw, {==})

def fields.at(p: Nat, v: Fl.Val, +a: Sv.Ad, +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live0: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Nu.n16()), +base: Base(x, h), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(x, h, m, Me9.Here.top(h), vs), +sum: {Nat.add(Fl.Val.length(vs), p) == 15n : Nat}, +term: Ss.T(Fl.Val.is_term(v)), +gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +hw: Ss.Here.holds(Me9.At(h, m, Me9.Here.top(h)), Re.Tree.of(v), Sv.Val.word(v, a))) -> Packed(x, h, k, Me9.Total(vs, Fl.Val.fields(p, v)), Me9.Bound(x, p), n, Me9.Fields(x, n, Sv.Val.word(v, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))):
  match p v:
    case 0n Fl.Val.lab{+k0}: lab.run(Sd.Name.is_eq(k0, Me9.Unit.name()), 0n, n, x, fine, h, live0, room, k, m, vs, good, fl, sum, k0, {==})
    case 1n+(+p1) Fl.Val.lab{+k0}: lab.run(Sd.Name.is_eq(k0, Me9.Unit.name()), 1n+p1, n, x, fine, h, live0, room, k, m, vs, good, fl, sum, k0, {==})
    case 0n Fl.Val.tup{+q0, +a0, +b0}:
      odd.packed(n, x, h, live0, room, k, m, Me9.Here.top(h), vs, fl, Me9.Bound(x, 0n), Me9.Fields(x, n, Sv.Val.word(Fl.Val.tup{q0, a0, b0}, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))), Me9.fields.full(x, n, Sv.Val.word(Fl.Val.tup{q0, a0, b0}, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)), {==}, Me9.full.of(Fl.Val.length(vs), sum)))
    case 1n+(+p1) Fl.Val.tup{Bk.Quan.Q0{}, +a0, +b0}:
      odd.packed(n, x, h, live0, room, k, m, Me9.Here.top(h), vs, fl, Me9.Bound(x, 1n+p1), Me9.Fields(x, n, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q0{}, a0, b0}, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))), Me9.fields.none(x, n, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q0{}, a0, b0}, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)), {==}, M.ne.lt(Fl.Val.length(vs), 15n, Me9.few.of(Fl.Val.length(vs), p1, sum)), {==}, {==}, {==}))
    case 1n+(+p1) Fl.Val.tup{Bk.Quan.Q1{}, +a0, +b0}:
      %Me9.total.map(Fl.Val.fields(p1, b0), vs, a0, good) : Packed(x, h, k, _, Me9.Bound(x, 1n+p1), n, Me9.Fields(x, n, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0}, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))))
      pair.step(n, x, fine, h, live0, room, k, m, vs, good, fl, Me9.few.of(Fl.Val.length(vs), p1, sum), Bk.Quan.Q1{}, a0, b0, Me9.tup.a(a0, b0, gv), Me9.tup.ga(a0, b0, gv), Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0}, a), hw, Me9.Bound(x, p1), Me9.Total(Fl.Val.snoc(vs, a0), Fl.Val.fields(p1, b0)),
        Me9.fields.one(x, n, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0}, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)), {==}, M.ne.lt(Fl.Val.length(vs), 15n, Me9.few.of(Fl.Val.length(vs), p1, sum)), {==}),
        +q => +m2 => +t2 => +h2 => +fl2 => Me9.by.word(b0, t2, Me9.At(h, m2, Me9.Here.top(h)), w => Packed(x, h, k, Me9.Total(Fl.Val.snoc(vs, a0), Fl.Val.fields(p1, b0)), Me9.Bound(x, p1), q, Me9.Fields(x, q, w, Me9.Here.hp(h), Fl.Val.length(Fl.Val.snoc(vs, a0)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, a0), True{}), Me9.At(h, m2, Me9.Here.top(h)))), Sv.tree.word(Re.Tree.of(b0), Me9.At(h, m2, Me9.Here.top(h)), t2, Sp.tree.value(b0), h2), h2,
          +j => +hj => fields.at(p1, b0, j, q, x, fine, h, live0, room, base, k, m2, Fl.Val.snoc(vs, a0), Me9.snoc.good(vs, a0, good, K.and.i(Fl.Val.is_term(a0) && Re.Val.is_good(a0, Re.Place.value{}), True{}, K.and.i(Fl.Val.is_term(a0), Re.Val.is_good(a0, Re.Place.value{}), Me9.tup.a(a0, b0, gv), Me9.tup.ga(a0, b0, gv)), {==})), fl2, Me9.sum.next(vs, a0, good, p1, sum), Me9.tup.b(a0, b0, gv), Me9.tup.gb(a0, b0, gv), hj)))
    case 1n+(+p1) Fl.Val.tup{Bk.Quan.Q2{}, +a0, +b0}:
      %Me9.total.map(Fl.Val.fields(p1, b0), vs, a0, good) : Packed(x, h, k, _, Me9.Bound(x, 1n+p1), n, Me9.Fields(x, n, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q2{}, a0, b0}, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h))))
      pair.step(n, x, fine, h, live0, room, k, m, vs, good, fl, Me9.few.of(Fl.Val.length(vs), p1, sum), Bk.Quan.Q2{}, a0, b0, Me9.tup.a(a0, b0, gv), Me9.tup.ga(a0, b0, gv), Sv.Val.word(Fl.Val.tup{Bk.Quan.Q2{}, a0, b0}, a), hw, Me9.Bound(x, p1), Me9.Total(Fl.Val.snoc(vs, a0), Fl.Val.fields(p1, b0)),
        Me9.fields.two(x, n, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q2{}, a0, b0}, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)), {==}, M.ne.lt(Fl.Val.length(vs), 15n, Me9.few.of(Fl.Val.length(vs), p1, sum)), {==}, {==}),
        +q => +m2 => +t2 => +h2 => +fl2 => Me9.by.word(b0, t2, Me9.At(h, m2, Me9.Here.top(h)), w => Packed(x, h, k, Me9.Total(Fl.Val.snoc(vs, a0), Fl.Val.fields(p1, b0)), Me9.Bound(x, p1), q, Me9.Fields(x, q, w, Me9.Here.hp(h), Fl.Val.length(Fl.Val.snoc(vs, a0)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, a0), True{}), Me9.At(h, m2, Me9.Here.top(h)))), Sv.tree.word(Re.Tree.of(b0), Me9.At(h, m2, Me9.Here.top(h)), t2, Sp.tree.value(b0), h2), h2,
          +j => +hj => fields.at(p1, b0, j, q, x, fine, h, live0, room, base, k, m2, Fl.Val.snoc(vs, a0), Me9.snoc.good(vs, a0, good, K.and.i(Fl.Val.is_term(a0) && Re.Val.is_good(a0, Re.Place.value{}), True{}, K.and.i(Fl.Val.is_term(a0), Re.Val.is_good(a0, Re.Place.value{}), Me9.tup.a(a0, b0, gv), Me9.tup.ga(a0, b0, gv)), {==})), fl2, Me9.sum.next(vs, a0, good, p1, sum), Me9.tup.b(a0, b0, gv), Me9.tup.gb(a0, b0, gv), hj)))
    case +p0 Fl.Val.rfl{}: fields.other(p0, Fl.Val.rfl{}, a, n, x, fine, h, live0, room, base, k, m, vs, good, fl, sum, term, gv, hw, {==}, {==})
    case +p0 Fl.Val.opq{}: fields.other(p0, Fl.Val.opq{}, a, n, x, fine, h, live0, room, base, k, m, vs, good, fl, sum, term, gv, hw, {==}, {==})
    case +p0 Fl.Val.ctor{+k0, +vs0}: fields.other(p0, Fl.Val.ctor{k0, vs0}, a, n, x, fine, h, live0, room, base, k, m, vs, good, fl, sum, term, gv, hw, {==}, {==})
    case +p0 Fl.Val.nat{+n0}: fields.other(p0, Fl.Val.nat{n0}, a, n, x, fine, h, live0, room, base, k, m, vs, good, fl, sum, term, gv, hw, {==}, {==})
    case +p0 Fl.Val.u32{+u0}: fields.other(p0, Fl.Val.u32{u0}, a, n, x, fine, h, live0, room, base, k, m, vs, good, fl, sum, term, gv, hw, {==}, {==})
    case +p0 Fl.Val.word{+n0, +w0}: fields.other(p0, Fl.Val.word{n0, w0}, a, n, x, fine, h, live0, room, base, k, m, vs, good, fl, sum, term, gv, hw, {==}, {==})
    case +p0 Fl.Val.fun{+f0, +vs0}: fields.other(p0, Fl.Val.fun{f0, vs0}, a, n, x, fine, h, live0, room, base, k, m, vs, good, fl, sum, term, gv, hw, {==}, {==})
    case +p0 Fl.Val.exp{+f0, +vs0}: fields.other(p0, Fl.Val.exp{f0, vs0}, a, n, x, fine, h, live0, room, base, k, m, vs, good, fl, sum, term, gv, hw, {==}, {==})
    case +p0 Fl.Val.odd{+k0}: K.ff(Packed(x, h, k, Me9.Total(vs, Fl.Val.fields(p0, Fl.Val.odd{k0})), Me9.Bound(x, p0), n, Me9.Fields(x, n, Sv.Val.word(Fl.Val.odd{k0}, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))), term)
    case +p0 Fl.Val.nil{}: K.ff(Packed(x, h, k, Me9.Total(vs, Fl.Val.fields(p0, Fl.Val.nil{})), Me9.Bound(x, p0), n, Me9.Fields(x, n, Sv.Val.word(Fl.Val.nil{}, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))), term)
    case +p0 Fl.Val.con{+a0, +b0}: K.ff(Packed(x, h, k, Me9.Total(vs, Fl.Val.fields(p0, Fl.Val.con{a0, b0})), Me9.Bound(x, p0), n, Me9.Fields(x, n, Sv.Val.word(Fl.Val.con{a0, b0}, a), Me9.Here.hp(h), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), Me9.At(h, m, Me9.Here.top(h)))), term)
