# selection: Rt.fields for Rt.strict
# ==================================
#
# As rt_fields.bend, with three differences. The fields go to fixed words of the memory (Place),
# so no new cell stays. The pairs of Rt.split come from hp on, and hp goes back at the end. A
# pair of the quantity Q2 is no constructor. And some words past the cells stay as they are:
# there Rt.done puts its bytes.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_lin.bend as L
import ../../Runtime/proofs/gc_mem.bend as M
import ../../Runtime/proofs/gc_ops.bend as O
import ../../Runtime/proofs/gc_fits.bend as Ft
import ../../Runtime/proofs/gc_write.bend as Wr
import ../../Runtime/proofs/gc_cells.bend as Ce
import ../../Runtime/proofs/gc_ensure.bend as En
import ../../Runtime/proofs/gc_grow.bend as Gr
import ../../Runtime/proofs/arr_hold.bend as Ah
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_seen.bend as Sk
import ./sim_pt.bend as Sp
import ./sim_good.bend as Sg
import ./rt_kit.bend as Rk
import ./rt_links.bend as Rl
import ./rt_split.bend as Rs
import ./rt_fields.bend as Rf
import ./done_spec.bend as Ds

# The heap of a call
# ------------------

# the heap h of a call of Rt.strict, and the k words at the address a, which stay
type Given is Data:
  Given{h: Ss.Here, a: Nat, k: Nat}

# where the fields go
def Place() -> Nat:
  Rt.Strict.fields()

# h, whose memory is m now and whose next free address is e
def At(h: Given, +m: List<&2, Nt.Wd>, +e: Nat) -> Ss.Here:
  match h:
    case Given{Ss.Here{_, +r, g, new, old}, _, _}:
      Ss.Here{m, Hp.Regs.at(r, e), g, new, old}

# where the pairs of Rt.split go
def Here.top(h: Given) -> Nat:
  match h:
    case Given{Ss.Here{_, r, _, _, _}, _, _}:
      Gc.Regs.hp(r)

# Rt.split has its words, and the words at a are past them
def Ok(+x: Ss.Fix, h: Given) -> Data:
  match h:
    case Given{+h0, +a, _}:
      Gc.And(Ss.Here.live(x, h0), Gc.And(Ds.Here.spare(x, h0), Ds.Here.past(h0, a)))

# what the cells of h hold in the memory m, they hold in the memory n, and the words at a stay
def Same(h: Given, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>) -> Data:
  match h:
    case Given{Ss.Here{_, _, _, +new, +old}, +a, +k}:
      Gc.And(Ah.Keeps(m, new, old, n, new, old), {Hp.Mem.words(k, n, a) == Hp.Mem.words(k, m, a) : List<&2, Nt.Wd>})

# the words from Place on hold the fields vs; the rest of h is as it was
def Filled(+x: Ss.Fix, +h: Given, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val) -> Data:
  match h:
    case Given{Ss.Here{+m0, +r, +g, +new, +old}, +a, +k}:
      Gc.And(Ss.Here.live(x, Ss.Here{m, Hp.Regs.at(r, e), g, new, old}), Gc.And(Same(Given{Ss.Here{m0, r, g, new, old}, a, k}, m0, m), Ah.Holds.list(Re.Val.tree(vs, True{}), m, new, old, Place())))

def same.trans(h: Given, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +o: List<&2, Nt.Wd>, one: Same(h, m, n), two: Same(h, n, o)) -> Same(h, m, o):
  match h one two:
    case Given{Ss.Here{_, _, _, +new, +old}, +a, +k} Tuple{ka, wa} Tuple{kb, wb}:
      (Ah.keeps.trans(m, new, old, n, new, old, o, new, old, ka, kb), Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(k, o, a), Hp.Mem.words(k, n, a), Hp.Mem.words(k, m, a), wb, wa))

# the word v goes to the next place, and holds the field u there
def Fill(+x: Ss.Fix, +h: Given, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +u: Fl.Val, +v: Nt.Wd) -> Data:
  +b = Nat.add(Fl.Val.length(vs), Place())
  +n = Nt.Mem.put([v], m, b)
  Gc.And({Nt.State.store(Ss.Here.state(At(h, m, e)), b, v) == Some{Ss.Here.state(At(h, n, e))} : Maybe<&2, Nt.State>}, Gc.And(Filled(x, h, n, e, Fl.Val.snoc(vs, u)), Same(h, m, n)))

# the sums: the places are below 24, where the cells start
def place.low(+l: Nat, +few: Gc.Le(1n+l, 15n)) -> Gc.Le(1n+Nat.add(l, Place()), 24n):
  L.lin([l], L.P{L.C{1n}, L.P{L.V{0n}, L.C{8n}}}, L.C{24n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.C{15n}}], (few, Unit{}), {==})

def place.four(+l: Nat) -> Gc.Le(Nat.add(2n, Rt.Bottom.frame()), Nat.add(l, Place())):
  L.lin([l], L.C{4n}, L.P{L.V{0n}, L.C{8n}}, Nil{}, Unit{}, {==})

def past.of(+hp: Nat, +a: Nat, h: Gc.Le(Nat.add(32n, hp), a)) -> Gc.Le(hp, a):
  L.lin([hp, a], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{32n}, L.V{0n}}, L.V{1n}}], (h, Unit{}), {==})

# the cells start at 24 or later, and so does hp
def start.low(+y: Rt.Layout, fine: Gc.Layout.fine(y)) -> Gc.Le(24n, Rt.Layout.start(y)):
  (low, _) = fine
  K.le.trans(24n, 32n, Rt.Layout.start(y), {==}, low)

def cells.low(+y: Rt.Layout, +layout: Gc.Layout.fine(y), r: Gc.Regs, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +b: Nat, +le: Gc.Le(1n+b, 24n), fit: Gc.Regs.fit(y, r, new, old)) -> Gc.And(Hp.Spots.apart(new, b, 1n), Hp.Spots.apart(old, b, 1n)):
  match r fit:
    case Gc.Regs{+hp, _, +from, +to, +top, _, _, _} Inl{Tuple{_, Tuple{fn, Tuple{_, Tuple{fo, _}}}}}:
      +start = Rt.Layout.start(y)
      +low = K.le.trans(1n+b, 24n, start, le, start.low(y, layout))
      (Hp.apart.below(new, start, hp, fn, b, 1n, low), Wr.old.below(from, to, old, Rt.Layout.old(y), top, fo, b, 1n, K.le.trans(1n+b, start, Rt.Layout.old(y), low, K.le.add(start, Rt.Layout.nursery(y)))))
    case Gc.Regs{+hp, _, +from, +to, _, _, _, _} Inr{Tuple{_, Tuple{e, Tuple{fo, _}}}}:
      +start = Rt.Layout.start(y)
      +low = K.le.trans(1n+b, 24n, start, le, start.low(y, layout))
      ((%Equal.sym(List<&2, Gc.Spot>, new, Nil{}, e) : Hp.Spots.apart(_, b, 1n); Unit{} : Hp.Spots.apart(new, b, 1n)), Wr.old.below(from, to, old, Rt.Layout.old(y), hp, fo, b, 1n, K.le.trans(1n+b, start, Rt.Layout.old(y), low, K.le.add(start, Rt.Layout.nursery(y)))))

def hp.low(+y: Rt.Layout, +layout: Gc.Layout.fine(y), r: Gc.Regs, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, fit: Gc.Regs.fit(y, r, new, old)) -> Gc.Le(24n, Gc.Regs.hp(r)):
  match r fit:
    case Gc.Regs{+hp, _, _, _, _, _, _, _} Inl{Tuple{_, Tuple{fn, _}}}:
      K.le.trans(24n, Rt.Layout.start(y), hp, start.low(y, layout), Wr.fit.le(new, Rt.Layout.start(y), hp, fn))
    case Gc.Regs{+hp, _, +from, +to, _, _, _, _} Inr{Tuple{_, Tuple{_, Tuple{fo, _}}}}:
      +start = Rt.Layout.start(y)
      K.le.trans(24n, start, hp, start.low(y, layout), K.le.trans(start, Rt.Layout.old(y), hp, K.le.add(start, Rt.Layout.nursery(y)), Wr.old.le(from, to, old, Rt.Layout.old(y), hp, fo)))

# the end of the memory is past the places
def end.low(+y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +spare: Gc.Le(Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), Hp.Regs.most(y, r))) -> Gc.Le(24n, Gc.Regs.end(r)):
  +fit = Wr.live.fit(y, q, max, r, g, new, old, live)
  +end = Gc.Regs.end(r)
  +hp = Gc.Regs.hp(r)
  K.le.trans(24n, hp, end, hp.low(y, layout, r, new, old, fit), K.le.trans(hp, Hp.Regs.most(y, r), end, past.of(hp, Hp.Regs.most(y, r), spare), L.snd(Gc.Le(4n, end), Gc.Le(Hp.Regs.most(y, r), end), Ce.end.of(y, layout, r, new, old, fit))))

def at.end(+y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +e: Nat, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Hp.Live(y, q, max, r, g, new, old), +spare: Gc.Le(Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), Hp.Regs.most(y, r)), +live: Hp.Live(y, q, max, Hp.Regs.at(r, e), g, new, old)) -> Gc.Le(24n, Gc.Regs.end(Hp.Regs.at(r, e))):
  %Equal.sym(Nat, Gc.Regs.end(Hp.Regs.at(r, e)), Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), Gr.live.pages(y, q, max, Hp.Regs.at(r, e), g, new, old, live)) : Gc.Le(24n, _)
  %Gr.live.pages(y, q, max, r, g, new, old, live0) : Gc.Le(24n, _)
  end.low(y, layout, q, max, r, g, new, old, live0, spare)

def fill.at(+y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +a: Nat, +k: Nat, +live0: Hp.Live(y, q, max, r, g, new, old),
  +spare: Gc.Le(Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), Hp.Regs.most(y, r)), +far: Gc.Le(Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), a), +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +u: Fl.Val, +v: Nt.Wd, +hv: Ah.Holds(Re.Tree.of(u), m, new, old, v),
  +live: Hp.Live(y, q, max, Hp.Regs.at(r, e), g, new, old), +flats: Ah.Flats(m, max), +same0: Same(Given{Ss.Here{m0, r, g, new, old}, a, k}, m0, m), +hl: Ah.Holds.list(Re.Val.tree(vs, True{}), m, new, old, Place())) -> Fill(Ss.Fix{y, q, max, st, ps}, Given{Ss.Here{m0, r, g, new, old}, a, k}, m, e, vs, u, v):
  +h = {Given{Ss.Here{m0, r, g, new, old}, a, k} : Given}
  +l = Fl.Val.length(vs)
  +b = Nat.add(l, Place())
  +r1 = Hp.Regs.at(r, e)
  +n = Nt.Mem.put([v], m, b)
  +xs = Re.Val.tree(vs, True{})
  +fit = Wr.live.fit(y, q, max, r, g, new, old, live0)
  +low = place.low(l, few)
  +ap = cells.low(y, layout, r, new, old, b, low, fit)
  +own = Ah.put(m, new, old, [v], b, place.four(l), L.fst(Hp.Spots.apart(new, b, 1n), Hp.Spots.apart(old, b, 1n), ap), L.snd(Hp.Spots.apart(new, b, 1n), Hp.Spots.apart(old, b, 1n), ap))
  +hp1 = K.le.trans(24n, Gc.Regs.hp(r), a, hp.low(y, layout, r, new, old, fit), past.of(Gc.Regs.hp(r), a, far))
  +own2 = {(own, M.put.high([v], k, m, b, a, K.le.trans(1n+b, 24n, a, low, hp1))) : Same(h, m, n)}
  +same = M.put.low([v], Gc.Tree.count(xs), m, b, Place(), (%Equal.sym(Nat, Gc.Tree.count(xs), l, Rf.tree.count(vs, good)) : Gc.Le(Nat.add(_, Place()), b); K.le.refl(b)))
  (Hp.store(y, q, max, m, r1, g, new, old, live, b, v, M.lt.of(b, Gc.Regs.end(r1), K.le.trans(1n+b, 24n, Gc.Regs.end(r1), low, at.end(y, layout, q, max, r, e, g, new, old, live0, spare, live))), Rk.not.flat(b, place.four(l))),
    ((Sh.live.in(y, q, max, st, ps, n, r1, g, new, old, live, Ah.flats.put([v], m, b, max, place.four(l), flats)), (same.trans(h, m0, m, n, same0, own2),
      Rf.list.snoc(vs, u, n, new, old, Place(), good, Ah.keep.list(xs, m, new, old, n, new, old, own, Place(), same, hl),
        (%Equal.sym(Nt.Wd, Nt.Mem.get(n, b), v, M.get.same(m, b, v)) : Ah.Holds(Re.Tree.of(u), n, new, old, _); Ah.keep(Re.Tree.of(u), m, new, old, n, new, old, own, v, hv))))), own2))

# LAW: the next field goes to its place
def fill(x: Ss.Fix, +fine: Ss.Fix.fine(x), h: Given, +live0: Ok(x, h), +room: Gc.Le(24n, Here.top(h)), +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +u: Fl.Val, +v: Nt.Wd,
  +hv: Ss.Here.holds(At(h, m, e), Re.Tree.of(u), v), fl: Filled(x, h, m, e, vs)) -> Fill(x, h, m, e, vs, u, v):
  match x fine h live0 fl:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Given{Ss.Here{+m0, +r, +g, +new, +old}, +a, +k} Tuple{+lv, Tuple{+spare, +far}} Tuple{+live, Tuple{+same, hl}}:
      fill.at(y, layout, q, max, st, ps, m0, r, g, new, old, a, k, Sh.live.out(y, q, max, st, ps, m0, r, g, new, old, lv), spare, far, m, e, vs, good, few, u, v, hv, Sh.live.out(y, q, max, st, ps, m, Hp.Regs.at(r, e), g, new, old, live), Sh.live.flats(y, q, max, st, ps, m, Hp.Regs.at(r, e), g, new, old, live), same, hl)

# the places are addresses that a pointer can have
def place.fits(-x: Ss.Fix, -fine: Ss.Fix.fine(x), -h: Given, -live0: Ok(x, h), -room: Gc.Le(24n, Here.top(h))) -> {Nt.Nat.fits8(Place()) == True{} : Bool}:
  {==}

def num.fits(-x: Ss.Fix, -fine: Ss.Fix.fine(x), -h: Given, -live0: Ok(x, h), -room: Gc.Le(24n, Here.top(h)), +l: Nat, +few: Gc.Le(1n+l, 15n)) -> {Nt.Nat.fits(Nat.add(l, Place())) == True{} : Bool}:
  Ft.fits.le(Nat.add(l, Place()), 24, K.le.trans(Nat.add(l, Place()), 1n+Nat.add(l, Place()), 24n, K.le.succ(Nat.add(l, Place()), Nat.add(l, Place()), K.le.refl(Nat.add(l, Place()))), place.low(l, few)))

# The code of Rt.fields
# ---------------------

# the words of a call: the rest t, the place a of the cell, i fields so far, the label k; d: the
# fields so far are Data
def Args(+t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool) -> List<&2, Nt.Wd>:
  [t, Nt.Wd.adr{a}, Nt.Wd.num{i}, Nt.Wd.lab{k}, Nt.Wd.num{Rf.Flag(d)}, Nt.Wd.num{1n}]

def Fields(+x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here) -> Nt.Res:
  Ss.Helper.run(x, n, Rt.Rt.fields(), Args(t, a, i, k, d), c)

def fields.start(+x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here) -> {Fields(x, n, t, a, i, k, d, c) == Rf.Runs(x, n, Rf.Fields.code(), Args(t, a, i, k, d), c) : Nt.Res}:
  Rk.fn.run(n, Nt.Fn.rt{Rt.Rt.fields()}, 6n, Rf.Fields.code(), Args(t, a, i, k, d), Ss.Here.state(c), Ss.Fix.fs(x), Rf.fields.found(x), {==})

# a test of the rest t, and one whether two locals are the same number
def rest.if(+x: Ss.Fix, +n: Nat, +b: Bool, +o: Nt.Test, +e: Nt.Ins, +f: Nt.Ins, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, h: {Nt.Test.run(o, t, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) ->
  {Rf.Runs(x, n, Rt.If1(o, Rt.L(0n), e, f), Args(t, a, i, k, d), c) == Rf.Runs(x, n, Sr.Pick(b, e, f), Args(t, a, i, k, d), c) : Nt.Res}:
  Sr.run.if(n, b, o, Rt.L(0n), Sl.Exp.any(), e, f, Args(t, a, i, k, d), Ss.Here.state(c), Ss.Fix.fs(x), Rk.test.one(c, o, Rt.L(0n), Args(t, a, i, k, d), t, b, Rk.exp.loc(c, 0n, Args(t, a, i, k, d), t, {==}), h))

def odd.run(+x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here) -> {Rf.Runs(x, n, Rt.Ins.odd(), Args(t, a, i, k, d), c) == Nt.Res.ret{Nt.Wd.odd{k}, Ss.Here.state(c)} : Nt.Res}:
  +ls = Args(t, a, i, k, d)
  Sr.run.ret(n, Rt.Op1(Nt.Op.odd{}, Rt.L(3n)), ls, Ss.Here.state(c), Ss.Fix.fs(x), Nt.Wd.odd{k}, Rk.exp.op(c, Nt.Op.odd{}, Rt.L(3n), Sl.Exp.any(), ls, Nt.Wd.lab{k}, Nt.Wd.none{}, Some{Nt.Wd.odd{k}}, Rk.exp.loc(c, 3n, ls, Nt.Wd.lab{k}, {==}), Rk.exp.imm(c, Nt.Wd.none{}, ls), {==}))

# the new word: no field, or a cell at a
def last.run(i: Nat, +x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, +few: Gc.Le(i, 15n), +fits: {Nt.Nat.fits8(a) == True{} : Bool}) -> {Rf.Runs(x, n, Rf.Fields.end(), Args(t, a, i, k, d), c) == Nt.Res.ret{Rf.Pack.word(i, k, d, a), Ss.Here.state(c)} : Nt.Res}:
  match i:
    case 0n:
      +ls = Args(t, a, 0n, k, d)
      Equal.trans(Nt.Res, Rf.Runs(x, n, Rf.Fields.end(), ls, c), Rf.Runs(x, n, Nt.Ins.ret{Nt.Exp.op{Nt.Op.build{}, Rt.L(3n), Rt.N(0n)}}, ls, c), Nt.Res.ret{Nt.Wd.ctor{k}, Ss.Here.state(c)},
        Rf.num.if(x, n, True{}, 2n, 0n, 0n, Nt.Ins.ret{Nt.Exp.op{Nt.Op.build{}, Rt.L(3n), Rt.N(0n)}}, Rf.Fields.last(), ls, c, {==}, {==}),
        Sr.run.ret(n, Nt.Exp.op{Nt.Op.build{}, Rt.L(3n), Rt.N(0n)}, ls, Ss.Here.state(c), Ss.Fix.fs(x), Nt.Wd.ctor{k}, Rk.exp.op(c, Nt.Op.build{}, Rt.L(3n), Rt.N(0n), ls, Nt.Wd.lab{k}, Nt.Wd.num{0n}, Some{Nt.Wd.ctor{k}}, Rk.exp.loc(c, 3n, ls, Nt.Wd.lab{k}, {==}), Rk.exp.imm(c, Nt.Wd.num{0n}, ls), {==})))
    case 1n+(+p):
      +ls = Args(t, a, 1n+p, k, d)
      +q = {Nt.Cell.ctor{k, 1n+p} : Nt.Cell}
      +new = {Nt.Wd.ptr{q, False{}, a, False{}} : Nt.Wd}
      +e = Rt.Eq(Rt.L(4n), Rt.N(1n), Nt.Ins.ret{Rt.Op1(Nt.Op.data{}, Rt.L(6n))}, Nt.Ins.ret{Rt.L(6n)})
      +made = Rk.exp.op(c, Nt.Op.build{}, Rt.L(3n), Rt.L(2n), ls, Nt.Wd.lab{k}, Nt.Wd.num{1n+p}, Some{Nt.Wd.ptr{q, False{}, 0n, False{}}}, Rk.exp.loc(c, 3n, ls, Nt.Wd.lab{k}, {==}), Rk.exp.loc(c, 2n, ls, Nt.Wd.num{1n+p}, {==}), Rf.build.fits(k, p, few))
      Equal.trans(Nt.Res, Rf.Runs(x, n, Rf.Fields.end(), ls, c), Rf.Runs(x, n, Rf.Fields.last(), ls, c), Nt.Res.ret{Nt.Wd.ptr{q, d, a, False{}}, Ss.Here.state(c)}, Rf.num.if(x, n, False{}, 2n, 1n+p, 0n, Nt.Ins.ret{Nt.Exp.op{Nt.Op.build{}, Rt.L(3n), Rt.N(0n)}}, Rf.Fields.last(), ls, c, {==}, {==}),
        Equal.trans(Nt.Res, Rf.Runs(x, n, Rf.Fields.last(), ls, c), Rf.Runs(x, n, e, Nt.Wds.snoc(ls, new), c), Nt.Res.ret{Nt.Wd.ptr{q, d, a, False{}}, Ss.Here.state(c)},
          Sr.run.let(n, Nt.Exp.op{Nt.Op.move{}, Nt.Exp.op{Nt.Op.build{}, Rt.L(3n), Rt.L(2n)}, Rt.L(1n)}, e, ls, Ss.Here.state(c), Ss.Fix.fs(x), new,
            Rk.exp.op(c, Nt.Op.move{}, Nt.Exp.op{Nt.Op.build{}, Rt.L(3n), Rt.L(2n)}, Rt.L(1n), ls, Nt.Wd.ptr{q, False{}, 0n, False{}}, Nt.Wd.adr{a}, Some{new}, made, Rk.exp.loc(c, 1n, ls, Nt.Wd.adr{a}, {==}), O.move(q, False{}, 0n, False{}, a, fits))),
          Rf.data.end(x, n, d, q, a, c, t, Nt.Wd.adr{a}, Nt.Wd.num{1n+p}, Nt.Wd.lab{k}, Nt.Wd.num{1n}, fits)))

def fields.last(+x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, +few: Gc.Le(i, 15n), +fits: {Nt.Nat.fits8(a) == True{} : Bool}, h1: {Nt.Test.run(Nt.Test.lab{Rf.Unit.name()}, t, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}) -> {Fields(x, n, t, a, i, k, d, c) == Nt.Res.ret{Rf.Pack.word(i, k, d, a), Ss.Here.state(c)} : Nt.Res}:
  Equal.trans(Nt.Res, Fields(x, n, t, a, i, k, d, c), Rf.Runs(x, n, Rf.Fields.code(), Args(t, a, i, k, d), c), Nt.Res.ret{Rf.Pack.word(i, k, d, a), Ss.Here.state(c)}, fields.start(x, n, t, a, i, k, d, c), Equal.trans(Nt.Res, Rf.Runs(x, n, Rf.Fields.code(), Args(t, a, i, k, d), c), Rf.Runs(x, n, Rf.Fields.end(), Args(t, a, i, k, d), c), Nt.Res.ret{Rf.Pack.word(i, k, d, a), Ss.Here.state(c)}, rest.if(x, n, True{}, Nt.Test.lab{Rf.Unit.name()}, Rf.Fields.end(), Rf.Fields.more(), t, a, i, k, d, c, h1), last.run(i, x, n, t, a, k, d, c, few, fits)))

# the ways through the tests
def fields.full(+x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, h1: {Nt.Test.run(Nt.Test.lab{Rf.Unit.name()}, t, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, h2: {Nat.is_eq(i, 15n) == True{} : Bool}) -> {Fields(x, n, t, a, i, k, d, c) == Nt.Res.ret{Nt.Wd.odd{k}, Ss.Here.state(c)} : Nt.Res}:
  Equal.trans(Nt.Res, Fields(x, n, t, a, i, k, d, c), Rf.Runs(x, n, Rf.Fields.code(), Args(t, a, i, k, d), c), Nt.Res.ret{Nt.Wd.odd{k}, Ss.Here.state(c)}, fields.start(x, n, t, a, i, k, d, c), Equal.trans(Nt.Res, Rf.Runs(x, n, Rf.Fields.code(), Args(t, a, i, k, d), c), Rf.Runs(x, n, Rf.Fields.more(), Args(t, a, i, k, d), c), Nt.Res.ret{Nt.Wd.odd{k}, Ss.Here.state(c)}, rest.if(x, n, False{}, Nt.Test.lab{Rf.Unit.name()}, Rf.Fields.end(), Rf.Fields.more(), t, a, i, k, d, c, h1), Equal.trans(Nt.Res, Rf.Runs(x, n, Rf.Fields.more(), Args(t, a, i, k, d), c), Rf.Runs(x, n, Rt.Ins.odd(), Args(t, a, i, k, d), c), Nt.Res.ret{Nt.Wd.odd{k}, Ss.Here.state(c)}, Rf.num.if(x, n, True{}, 2n, i, 15n, Rt.Ins.odd(), Rf.Fields.live(), Args(t, a, i, k, d), c, {==}, h2), odd.run(x, n, t, a, i, k, d, c))))

def fields.one(+x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, h1: {Nt.Test.run(Nt.Test.lab{Rf.Unit.name()}, t, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, h2: {Nat.is_eq(i, 15n) == False{} : Bool}, h3: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q1{}}, t, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}) -> {Fields(x, n, t, a, i, k, d, c) == Rf.Runs(x, n, Rf.Fields.take(), Args(t, a, i, k, d), c) : Nt.Res}:
  Equal.trans(Nt.Res, Fields(x, n, t, a, i, k, d, c), Rf.Runs(x, n, Rf.Fields.code(), Args(t, a, i, k, d), c), Rf.Runs(x, n, Rf.Fields.take(), Args(t, a, i, k, d), c), fields.start(x, n, t, a, i, k, d, c), Equal.trans(Nt.Res, Rf.Runs(x, n, Rf.Fields.code(), Args(t, a, i, k, d), c), Rf.Runs(x, n, Rf.Fields.more(), Args(t, a, i, k, d), c), Rf.Runs(x, n, Rf.Fields.take(), Args(t, a, i, k, d), c), rest.if(x, n, False{}, Nt.Test.lab{Rf.Unit.name()}, Rf.Fields.end(), Rf.Fields.more(), t, a, i, k, d, c, h1), Equal.trans(Nt.Res, Rf.Runs(x, n, Rf.Fields.more(), Args(t, a, i, k, d), c), Rf.Runs(x, n, Rf.Fields.live(), Args(t, a, i, k, d), c), Rf.Runs(x, n, Rf.Fields.take(), Args(t, a, i, k, d), c), Rf.num.if(x, n, False{}, 2n, i, 15n, Rt.Ins.odd(), Rf.Fields.live(), Args(t, a, i, k, d), c, {==}, h2), rest.if(x, n, True{}, Nt.Test.pair{Bk.Quan.Q1{}}, Rf.Fields.take(), Rf.Fields.q2(), t, a, i, k, d, c, h3))))

def fields.none(+x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, h1: {Nt.Test.run(Nt.Test.lab{Rf.Unit.name()}, t, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, h2: {Nat.is_eq(i, 15n) == False{} : Bool}, h3: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q1{}}, t, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, h4: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, t, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, h5: {Nt.Test.run(Nt.Test.is_ctor{}, t, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}) -> {Fields(x, n, t, a, i, k, d, c) == Nt.Res.ret{Nt.Wd.odd{k}, Ss.Here.state(c)} : Nt.Res}:
  Equal.trans(Nt.Res, Fields(x, n, t, a, i, k, d, c), Rf.Runs(x, n, Rf.Fields.code(), Args(t, a, i, k, d), c), Nt.Res.ret{Nt.Wd.odd{k}, Ss.Here.state(c)}, fields.start(x, n, t, a, i, k, d, c), Equal.trans(Nt.Res, Rf.Runs(x, n, Rf.Fields.code(), Args(t, a, i, k, d), c), Rf.Runs(x, n, Rf.Fields.more(), Args(t, a, i, k, d), c), Nt.Res.ret{Nt.Wd.odd{k}, Ss.Here.state(c)}, rest.if(x, n, False{}, Nt.Test.lab{Rf.Unit.name()}, Rf.Fields.end(), Rf.Fields.more(), t, a, i, k, d, c, h1), Equal.trans(Nt.Res, Rf.Runs(x, n, Rf.Fields.more(), Args(t, a, i, k, d), c), Rf.Runs(x, n, Rf.Fields.live(), Args(t, a, i, k, d), c), Nt.Res.ret{Nt.Wd.odd{k}, Ss.Here.state(c)}, Rf.num.if(x, n, False{}, 2n, i, 15n, Rt.Ins.odd(), Rf.Fields.live(), Args(t, a, i, k, d), c, {==}, h2), Equal.trans(Nt.Res, Rf.Runs(x, n, Rf.Fields.live(), Args(t, a, i, k, d), c), Rf.Runs(x, n, Rf.Fields.q2(), Args(t, a, i, k, d), c), Nt.Res.ret{Nt.Wd.odd{k}, Ss.Here.state(c)}, rest.if(x, n, False{}, Nt.Test.pair{Bk.Quan.Q1{}}, Rf.Fields.take(), Rf.Fields.q2(), t, a, i, k, d, c, h3), Equal.trans(Nt.Res, Rf.Runs(x, n, Rf.Fields.q2(), Args(t, a, i, k, d), c), Rf.Runs(x, n, Rf.Fields.split(), Args(t, a, i, k, d), c), Nt.Res.ret{Nt.Wd.odd{k}, Ss.Here.state(c)}, rest.if(x, n, False{}, Nt.Test.pair{Bk.Quan.Q2{}}, Rt.Eq(Rt.L(5n), Rt.N(0n), Rf.Fields.take(), Rf.Fields.split()), Rf.Fields.split(), t, a, i, k, d, c, h4), Equal.trans(Nt.Res, Rf.Runs(x, n, Rf.Fields.split(), Args(t, a, i, k, d), c), Rf.Runs(x, n, Rt.Ins.odd(), Args(t, a, i, k, d), c), Nt.Res.ret{Nt.Wd.odd{k}, Ss.Here.state(c)}, rest.if(x, n, False{}, Nt.Test.is_ctor{}, Rf.Fields.open(), Rt.Ins.odd(), t, a, i, k, d, c, h5), odd.run(x, n, t, a, i, k, d, c)))))))

# a pair of the quantity Q2 is no constructor for Rt.strict
def fields.two(+x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, h1: {Nt.Test.run(Nt.Test.lab{Rf.Unit.name()}, t, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, h2: {Nat.is_eq(i, 15n) == False{} : Bool}, h3: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q1{}}, t, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>},
  h4: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, t, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}, h5: {Nt.Test.run(Nt.Test.is_ctor{}, t, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}) -> {Fields(x, n, t, a, i, k, d, c) == Nt.Res.ret{Nt.Wd.odd{k}, Ss.Here.state(c)} : Nt.Res}:
  +ls = Args(t, a, i, k, d)
  +e = {Nt.Res.ret{Nt.Wd.odd{k}, Ss.Here.state(c)} : Nt.Res}
  +call = {Rf.Fields.open() : Nt.Ins}
  Equal.trans(Nt.Res, Fields(x, n, t, a, i, k, d, c), Rf.Runs(x, n, Rf.Fields.code(), ls, c), e, fields.start(x, n, t, a, i, k, d, c),
    Equal.trans(Nt.Res, Rf.Runs(x, n, Rf.Fields.code(), ls, c), Rf.Runs(x, n, Rf.Fields.more(), ls, c), e, rest.if(x, n, False{}, Nt.Test.lab{Rf.Unit.name()}, Rf.Fields.end(), Rf.Fields.more(), t, a, i, k, d, c, h1),
      Equal.trans(Nt.Res, Rf.Runs(x, n, Rf.Fields.more(), ls, c), Rf.Runs(x, n, Rf.Fields.live(), ls, c), e, Rf.num.if(x, n, False{}, 2n, i, 15n, Rt.Ins.odd(), Rf.Fields.live(), ls, c, {==}, h2),
        Equal.trans(Nt.Res, Rf.Runs(x, n, Rf.Fields.live(), ls, c), Rf.Runs(x, n, Rf.Fields.q2(), ls, c), e, rest.if(x, n, False{}, Nt.Test.pair{Bk.Quan.Q1{}}, Rf.Fields.take(), Rf.Fields.q2(), t, a, i, k, d, c, h3),
          Equal.trans(Nt.Res, Rf.Runs(x, n, Rf.Fields.q2(), ls, c), Rf.Runs(x, n, Rt.Eq(Rt.L(5n), Rt.N(0n), Rf.Fields.take(), Rf.Fields.split()), ls, c), e, rest.if(x, n, True{}, Nt.Test.pair{Bk.Quan.Q2{}}, Rt.Eq(Rt.L(5n), Rt.N(0n), Rf.Fields.take(), Rf.Fields.split()), Rf.Fields.split(), t, a, i, k, d, c, h4),
            Equal.trans(Nt.Res, Rf.Runs(x, n, Rt.Eq(Rt.L(5n), Rt.N(0n), Rf.Fields.take(), Rf.Fields.split()), ls, c), Rf.Runs(x, n, Rf.Fields.split(), ls, c), e, Rf.num.if(x, n, False{}, 5n, 1n, 0n, Rf.Fields.take(), Rf.Fields.split(), ls, c, {==}, {==}),
              Equal.trans(Nt.Res, Rf.Runs(x, n, Rf.Fields.split(), ls, c), Rf.Runs(x, n, Rt.Ins.odd(), ls, c), e, rest.if(x, n, False{}, Nt.Test.is_ctor{}, call, Rt.Ins.odd(), t, a, i, k, d, c, h5), odd.run(x, n, t, a, i, k, d, c))))))))

def fields.ctor(+x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, h1: {Nt.Test.run(Nt.Test.lab{Rf.Unit.name()}, t, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, h2: {Nat.is_eq(i, 15n) == False{} : Bool}, h3: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q1{}}, t, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, h4: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, t, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, h5: {Nt.Test.run(Nt.Test.is_ctor{}, t, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}) -> {Fields(x, n, t, a, i, k, d, c) == Rf.Runs(x, n, Rf.Fields.open(), Args(t, a, i, k, d), c) : Nt.Res}:
  Equal.trans(Nt.Res, Fields(x, n, t, a, i, k, d, c), Rf.Runs(x, n, Rf.Fields.code(), Args(t, a, i, k, d), c), Rf.Runs(x, n, Rf.Fields.open(), Args(t, a, i, k, d), c), fields.start(x, n, t, a, i, k, d, c), Equal.trans(Nt.Res, Rf.Runs(x, n, Rf.Fields.code(), Args(t, a, i, k, d), c), Rf.Runs(x, n, Rf.Fields.more(), Args(t, a, i, k, d), c), Rf.Runs(x, n, Rf.Fields.open(), Args(t, a, i, k, d), c), rest.if(x, n, False{}, Nt.Test.lab{Rf.Unit.name()}, Rf.Fields.end(), Rf.Fields.more(), t, a, i, k, d, c, h1), Equal.trans(Nt.Res, Rf.Runs(x, n, Rf.Fields.more(), Args(t, a, i, k, d), c), Rf.Runs(x, n, Rf.Fields.live(), Args(t, a, i, k, d), c), Rf.Runs(x, n, Rf.Fields.open(), Args(t, a, i, k, d), c), Rf.num.if(x, n, False{}, 2n, i, 15n, Rt.Ins.odd(), Rf.Fields.live(), Args(t, a, i, k, d), c, {==}, h2), Equal.trans(Nt.Res, Rf.Runs(x, n, Rf.Fields.live(), Args(t, a, i, k, d), c), Rf.Runs(x, n, Rf.Fields.q2(), Args(t, a, i, k, d), c), Rf.Runs(x, n, Rf.Fields.open(), Args(t, a, i, k, d), c), rest.if(x, n, False{}, Nt.Test.pair{Bk.Quan.Q1{}}, Rf.Fields.take(), Rf.Fields.q2(), t, a, i, k, d, c, h3), Equal.trans(Nt.Res, Rf.Runs(x, n, Rf.Fields.q2(), Args(t, a, i, k, d), c), Rf.Runs(x, n, Rf.Fields.split(), Args(t, a, i, k, d), c), Rf.Runs(x, n, Rf.Fields.open(), Args(t, a, i, k, d), c), rest.if(x, n, False{}, Nt.Test.pair{Bk.Quan.Q2{}}, Rt.Eq(Rt.L(5n), Rt.N(0n), Rf.Fields.take(), Rf.Fields.split()), Rf.Fields.split(), t, a, i, k, d, c, h4), rest.if(x, n, True{}, Nt.Test.is_ctor{}, Rf.Fields.open(), Rt.Ins.odd(), t, a, i, k, d, c, h5))))))

# A field
# -------

# the word v of the field goes to its place
def take.run(+x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, +v: Nt.Wd, +c2: Ss.Here, e: {Nt.State.exp(Ss.Here.state(c), Nt.Exp.load{Rt.L(0n), 0n}, Args(t, a, i, k, d)) == Some{v} : Maybe<&2, Nt.Wd>}, +fits: {Nt.Nat.fits(Nat.add(i, a)) == True{} : Bool},
  hs: {Nt.State.store(Ss.Here.state(c), Nat.add(i, a), v) == Some{Ss.Here.state(c2)} : Maybe<&2, Nt.State>}) -> {Rf.Runs(x, n, Rf.Fields.take(), Args(t, a, i, k, d), c) == Rf.Runs(x, n, Rf.Fields.jump(), [t, Nt.Wd.adr{a}, Nt.Wd.num{i}, Nt.Wd.lab{k}, Nt.Wd.num{Rf.Flag(d)}, Nt.Wd.num{1n}, v], c2) : Nt.Res}:
  +ls = Args(t, a, i, k, d)
  +ls7 = {[t, Nt.Wd.adr{a}, Nt.Wd.num{i}, Nt.Wd.lab{k}, Nt.Wd.num{Rf.Flag(d)}, Nt.Wd.num{1n}, v] : List<&2, Nt.Wd>}
  +to = Rt.Plus(Rt.L(1n), Rt.L(2n))
  +sum = Rk.exp.op(c, Nt.Op.plus{}, Rt.L(1n), Rt.L(2n), ls7, Nt.Wd.adr{a}, Nt.Wd.num{i}, Some{Nt.Wd.adr{Nat.add(i, a)}}, Rk.exp.loc(c, 1n, ls7, Nt.Wd.adr{a}, {==}), Rk.exp.loc(c, 2n, ls7, Nt.Wd.num{i}, {==}), O.plus(a, i, fits))
  Equal.trans(Nt.Res, Rf.Runs(x, n, Rf.Fields.take(), Args(t, a, i, k, d), c), Rf.Runs(x, n, Nt.Ins.store{to, 0n, Rt.L(6n), Rf.Fields.jump()}, ls7, c), Rf.Runs(x, n, Rf.Fields.jump(), ls7, c2),
    Sr.run.let(n, Nt.Exp.load{Rt.L(0n), 0n}, Nt.Ins.store{to, 0n, Rt.L(6n), Rf.Fields.jump()}, ls, Ss.Here.state(c), Ss.Fix.fs(x), v, e),
    Rk.run.store(n, to, 0n, Rt.L(6n), Rf.Fields.jump(), ls7, Ss.Here.state(c), Ss.Fix.fs(x), Nat.add(i, a), v, Ss.Here.state(c2),
      (%Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Ss.Here.state(c), to, ls7), Some{Nt.Wd.adr{Nat.add(i, a)}}, sum) : {Nt.Wd.plus(_, 0n) == Some{Nat.add(i, a)} : Maybe<&2, Nat>}; {==} : {Nt.Wd.plus(Nt.State.exp(Ss.Here.state(c), to, ls7), 0n) == Some{Nat.add(i, a)} : Maybe<&2, Nat>}),
      Rk.exp.loc(c, 6n, ls7, v, {==}), hs))

# the next call: t2 is the rest after the field, and b says whether the field is Data
def jump.run(+x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, +v: Nt.Wd, +t2: Nt.Wd, +b: Bool, +few: Gc.Le(1n+i, 15n), e: {Nt.State.exp(Ss.Here.state(c), Nt.Exp.load{Rt.L(0n), 1n}, [t, Nt.Wd.adr{a}, Nt.Wd.num{i}, Nt.Wd.lab{k}, Nt.Wd.num{Rf.Flag(d)}, Nt.Wd.num{1n}, v]) == Some{t2} : Maybe<&2, Nt.Wd>}, ht: {Nt.Test.run(Nt.Test.data{}, v, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) ->
  {Rf.Runs(x, 1n+n, Rf.Fields.jump(), [t, Nt.Wd.adr{a}, Nt.Wd.num{i}, Nt.Wd.lab{k}, Nt.Wd.num{Rf.Flag(d)}, Nt.Wd.num{1n}, v], c) == Fields(x, n, t2, a, 1n+i, k, Bool.and(d, b), c) : Nt.Res}:
  +ls = {[t, Nt.Wd.adr{a}, Nt.Wd.num{i}, Nt.Wd.lab{k}, Nt.Wd.num{Rf.Flag(d)}, Nt.Wd.num{1n}, v] : List<&2, Nt.Wd>}
  +f = {Nt.Wd.num{Rf.Flag(Bool.and(d, b))} : Nt.Wd}
  +dat = Equal.trans(Maybe<&2, Nt.Wd>, Nt.State.exp(Ss.Here.state(c), Nt.Exp.if{Nt.Test.data{}, Rt.L(6n), Sl.Exp.any(), Rt.L(4n), Rt.N(0n)}, ls), Nt.State.exp(Ss.Here.state(c), Bool.pick(Nt.Exp, b, Rt.L(4n), Rt.N(0n)), ls), Some{f},
    Rk.exp.pick(c, b, Nt.Test.data{}, Rt.L(6n), Rt.L(4n), Rt.N(0n), ls, Rk.test.one(c, Nt.Test.data{}, Rt.L(6n), ls, v, b, Rk.exp.loc(c, 6n, ls, v, {==}), ht)), Rf.flag.exp(b, d, c, t, Nt.Wd.adr{a}, Nt.Wd.num{i}, Nt.Wd.lab{k}, Nt.Wd.num{1n}, v))
  +sum = Rk.exp.op(c, Nt.Op.add{}, Rt.L(2n), Rt.N(1n), ls, Nt.Wd.num{i}, Nt.Wd.num{1n}, Some{Nt.Wd.num{1n+i}}, Rk.exp.loc(c, 2n, ls, Nt.Wd.num{i}, {==}), Rk.exp.imm(c, Nt.Wd.num{1n}, ls), O.add(i, 1n, Ft.fits.le(1n+i, 15, few)))
  +e6 = Rk.exps.con(c, Rt.L(5n), Nil{}, ls, Nt.Wd.num{1n}, Nil{}, Rk.exp.loc(c, 5n, ls, Nt.Wd.num{1n}, {==}), Rk.exps.nil(c, ls))
  +e5 = Rk.exps.con(c, Nt.Exp.if{Nt.Test.data{}, Rt.L(6n), Sl.Exp.any(), Rt.L(4n), Rt.N(0n)}, [Rt.L(5n)], ls, f, [Nt.Wd.num{1n}], dat, e6)
  +e4 = Rk.exps.con(c, Rt.L(3n), [Nt.Exp.if{Nt.Test.data{}, Rt.L(6n), Sl.Exp.any(), Rt.L(4n), Rt.N(0n)}, Rt.L(5n)], ls, Nt.Wd.lab{k}, [f, Nt.Wd.num{1n}], Rk.exp.loc(c, 3n, ls, Nt.Wd.lab{k}, {==}), e5)
  +e3 = Rk.exps.con(c, Nt.Exp.op{Nt.Op.add{}, Rt.L(2n), Rt.N(1n)}, [Rt.L(3n), Nt.Exp.if{Nt.Test.data{}, Rt.L(6n), Sl.Exp.any(), Rt.L(4n), Rt.N(0n)}, Rt.L(5n)], ls, Nt.Wd.num{1n+i}, [Nt.Wd.lab{k}, f, Nt.Wd.num{1n}], sum, e4)
  +e2 = Rk.exps.con(c, Rt.L(1n), [Nt.Exp.op{Nt.Op.add{}, Rt.L(2n), Rt.N(1n)}, Rt.L(3n), Nt.Exp.if{Nt.Test.data{}, Rt.L(6n), Sl.Exp.any(), Rt.L(4n), Rt.N(0n)}, Rt.L(5n)], ls, Nt.Wd.adr{a}, [Nt.Wd.num{1n+i}, Nt.Wd.lab{k}, f, Nt.Wd.num{1n}], Rk.exp.loc(c, 1n, ls, Nt.Wd.adr{a}, {==}), e3)
  Sr.run.jump(n, Nt.Fn.rt{Rt.Rt.fields()}, [Nt.Exp.load{Rt.L(0n), 1n}, Rt.L(1n), Nt.Exp.op{Nt.Op.add{}, Rt.L(2n), Rt.N(1n)}, Rt.L(3n), Nt.Exp.if{Nt.Test.data{}, Rt.L(6n), Sl.Exp.any(), Rt.L(4n), Rt.N(0n)}, Rt.L(5n)], ls, Ss.Here.state(c), Ss.Fix.fs(x), Args(t2, a, 1n+i, k, Bool.and(d, b)),
    Rk.exps.con(c, Nt.Exp.load{Rt.L(0n), 1n}, [Rt.L(1n), Nt.Exp.op{Nt.Op.add{}, Rt.L(2n), Rt.N(1n)}, Rt.L(3n), Nt.Exp.if{Nt.Test.data{}, Rt.L(6n), Sl.Exp.any(), Rt.L(4n), Rt.N(0n)}, Rt.L(5n)], ls, t2, [Nt.Wd.adr{a}, Nt.Wd.num{1n+i}, Nt.Wd.lab{k}, f, Nt.Wd.num{1n}], e, e2))

# What the loop gives
# -------------------

def Pack.says(+x: Ss.Fix, +h: Given, c: Maybe<&2, Fl.Val>, +m: List<&2, Nt.Wd>, +e: Nat) -> Data:
  match c:
    case Some{+vs}:
      Gc.And(Filled(x, h, m, e, vs), Gc.And(Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), Gc.Le(Fl.Val.length(vs), 15n)))
    case None{}:
      Filled(x, h, m, e, Fl.Val.nil{})

# r, a run of n steps, makes the constructor k of the fields c in the place that h has for it;
# or n is less than b
def Packed(+x: Ss.Fix, +h: Given, +k: List<&2, Word(8n)>, +c: Maybe<&2, Fl.Val>, +b: Nat, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(b, n, r), Hp.Ex(List<&2, Nt.Wd>, m => Hp.Ex(Nat, e => Gc.And({r == Nt.Res.ret{Rf.Pack.of(c, k, Place()), Ss.Here.state(At(h, m, e))} : Nt.Res}, Pack.says(x, h, c, m, e)))))

def packed.step(-x: Ss.Fix, -h: Given, -k: List<&2, Word(8n)>, -c: Maybe<&2, Fl.Val>, -b: Nat, -n: Nat, +r: Nt.Res, +q: Nt.Res, +e: {r == q : Nt.Res}, g: Packed(x, h, k, c, b, n, q)) -> Packed(x, h, k, c, 1n+b, 1n+n, r):
  match g:
    case Inl{(m, lt)}:
      Inl{(Equal.trans(Nt.Res, r, q, Nt.Res.more{}, e, m), lt)}
    case Inr{(+m, (+e1, (g1, s)))}:
      Inr{(m, (e1, (Equal.trans(Nt.Res, r, q, Nt.Res.ret{Rf.Pack.of(c, k, Place()), Ss.Here.state(At(h, m, e1))}, e, g1), s)))}

def packed.eq(-x: Ss.Fix, -h: Given, -k: List<&2, Word(8n)>, -c: Maybe<&2, Fl.Val>, -b: Nat, -n: Nat, -r: Nt.Res, -q: Nt.Res, e: {r == q : Nt.Res}, g: Packed(x, h, k, c, b, n, q)) -> Packed(x, h, k, c, b, n, r):
  %Equal.sym(Nt.Res, r, q, e) : Packed(x, h, k, c, b, n, _)
  g

def packed.more(-x: Ss.Fix, -h: Given, -k: List<&2, Word(8n)>, -c: Maybe<&2, Fl.Val>, +a: Nat, +b: Nat, +le: Gc.Le(a, b), +n: Nat, -r: Nt.Res, g: Packed(x, h, k, c, a, n, r)) -> Packed(x, h, k, c, b, n, r):
  match g:
    case Inl{(m, lt)}:
      Inl{(m, K.lt.le.lt(n, a, b, lt, le))}
    case Inr{o}:
      Inr{o}

# a heap whose place holds some fields holds none of them there too
def filled.none(-x: Ss.Fix, h: Given, -m: List<&2, Nt.Wd>, -e: Nat, -vs: Fl.Val, f: Filled(x, h, m, e, vs)) -> Filled(x, h, m, e, Fl.Val.nil{}):
  match h f:
    case Given{Ss.Here{_, _, _, _, _}, _, _} Tuple{a, Tuple{b, _}}:
      (a, (b, Unit{}))

# One round
# ---------

def round.none(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Given, +live0: Ok(x, h), +room: Gc.Le(24n, Here.top(h)), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +u: Fl.Val, +t: Nt.Wd, +v: Nt.Wd,
  +way: {Fields(x, 0n, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e)) == Rf.Runs(x, 0n, Rf.Fields.take(), Args(t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), At(h, m, e)) : Nt.Res}, +ld: {Nt.State.exp(Ss.Here.state(At(h, m, e)), Nt.Exp.load{Rt.L(0n), 0n}, Args(t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}))) == Some{v} : Maybe<&2, Nt.Wd>},
  +st: {Nt.State.store(Ss.Here.state(At(h, m, e)), Nat.add(Fl.Val.length(vs), Place()), v) == Some{Ss.Here.state(At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Place())), e))} : Maybe<&2, Nt.State>}) -> {Fields(x, 0n, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e)) == Nt.Res.more{} : Nt.Res}:
  Equal.trans(Nt.Res, Fields(x, 0n, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e)), Rf.Runs(x, 0n, Rf.Fields.take(), Args(t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), At(h, m, e)), Nt.Res.more{}, way,
    take.run(x, 0n, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e), v, At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Place())), e), ld, num.fits(x, fine, h, live0, room, Fl.Val.length(vs), few), st))

def round.run(+p: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Given, +live0: Ok(x, h), +room: Gc.Le(24n, Here.top(h)), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +u: Fl.Val, +t: Nt.Wd, +v: Nt.Wd,
  +way: {Fields(x, 1n+p, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e)) == Rf.Runs(x, 1n+p, Rf.Fields.take(), Args(t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), At(h, m, e)) : Nt.Res}, +ld: {Nt.State.exp(Ss.Here.state(At(h, m, e)), Nt.Exp.load{Rt.L(0n), 0n}, Args(t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}))) == Some{v} : Maybe<&2, Nt.Wd>},
  +st: {Nt.State.store(Ss.Here.state(At(h, m, e)), Nat.add(Fl.Val.length(vs), Place()), v) == Some{Ss.Here.state(At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Place())), e))} : Maybe<&2, Nt.State>}, +t2: Nt.Wd, +ht: {Nt.Test.run(Nt.Test.data{}, v, Nt.Wd.none{}) == Some{Fl.Val.is_data(u)} : Maybe<&2, Bool>},
  +ld2: {Nt.State.exp(Ss.Here.state(At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Place())), e)), Nt.Exp.load{Rt.L(0n), 1n}, [t, Nt.Wd.adr{Place()}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Rf.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{1n}, v]) == Some{t2} : Maybe<&2, Nt.Wd>}) -> {Fields(x, 1n+p, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e)) == Fields(x, p, t2, Place(), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Place())), e)) : Nt.Res}:
  +l = Fl.Val.length(vs)
  +d = Fl.Val.is_data.go(vs, True{})
  +c2 = At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Place())), e)
  %Equal.sym(Nat, Fl.Val.length(Fl.Val.snoc(vs, u)), 1n+l, Rf.snoc.length(vs, u, good)) : {Fields(x, 1n+p, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e)) == Fields(x, p, t2, Place(), _, k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), c2) : Nt.Res}
  %Equal.sym(Bool, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), Bool.and(d, Fl.Val.is_data(u)), Rf.snoc.data(vs, u, good)) : {Fields(x, 1n+p, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e)) == Fields(x, p, t2, Place(), 1n+l, k, _, c2) : Nt.Res}
  Equal.trans(Nt.Res, Fields(x, 1n+p, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e)), Rf.Runs(x, 1n+p, Rf.Fields.take(), Args(t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), At(h, m, e)), Fields(x, p, t2, Place(), 1n+l, k, Bool.and(d, Fl.Val.is_data(u)), c2), way,
    Equal.trans(Nt.Res, Rf.Runs(x, 1n+p, Rf.Fields.take(), Args(t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), At(h, m, e)), Rf.Runs(x, 1n+p, Rf.Fields.jump(), [t, Nt.Wd.adr{Place()}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Rf.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{1n}, v], c2), Fields(x, p, t2, Place(), 1n+l, k, Bool.and(d, Fl.Val.is_data(u)), c2),
      take.run(x, 1n+p, t, Place(), l, k, d, At(h, m, e), v, c2, ld, num.fits(x, fine, h, live0, room, l, few), st),
      jump.run(x, p, t, Place(), l, k, d, c2, v, t2, Fl.Val.is_data(u), few, ld2, ht)))

# the loop goes on with the rest t2, and gives c in b steps; or there is no step left
def round.go(n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Given, +live0: Ok(x, h), +room: Gc.Le(24n, Here.top(h)), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +u: Fl.Val, +t: Nt.Wd, +v: Nt.Wd,
  +ld: {Nt.State.exp(Ss.Here.state(At(h, m, e)), Nt.Exp.load{Rt.L(0n), 0n}, Args(t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}))) == Some{v} : Maybe<&2, Nt.Wd>},
  +st: {Nt.State.store(Ss.Here.state(At(h, m, e)), Nat.add(Fl.Val.length(vs), Place()), v) == Some{Ss.Here.state(At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Place())), e))} : Maybe<&2, Nt.State>}, +t2: Nt.Wd, +ht: {Nt.Test.run(Nt.Test.data{}, v, Nt.Wd.none{}) == Some{Fl.Val.is_data(u)} : Maybe<&2, Bool>},
  +ld2: {Nt.State.exp(Ss.Here.state(At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Place())), e)), Nt.Exp.load{Rt.L(0n), 1n}, [t, Nt.Wd.adr{Place()}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Rf.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{1n}, v]) == Some{t2} : Maybe<&2, Nt.Wd>}, +b: Nat, -c: Maybe<&2, Fl.Val>, way: {Fields(x, n, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e)) == Rf.Runs(x, n, Rf.Fields.take(), Args(t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), At(h, m, e)) : Nt.Res},
  ih: @+p: Nat -> Packed(x, h, k, c, b, p, Fields(x, p, t2, Place(), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Place())), e)))) -> Packed(x, h, k, c, 1n+b, n, Fields(x, n, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e))):
  match n way:
    case 0n w0:
      Inl{(round.none(x, fine, h, live0, room, k, m, e, vs, good, few, u, t, v, w0, ld, st), {==})}
    case 1n+(+p) w1:
      packed.step(x, h, k, c, b, p, Fields(x, 1n+p, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e)), Fields(x, p, t2, Place(), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Place())), e)), round.run(p, x, fine, h, live0, room, k, m, e, vs, good, few, u, t, v, w1, ld, st, t2, ht, ld2), ih(p))

# Pairs from Rt.split
# -------------------

def LinksAt(h: Given, +v: Fl.Val, +t: Nt.Wd, +m: List<&2, Nt.Wd>, +lo: Nat, +hi: Nat) -> Data:
  match h:
    case Given{Ss.Here{_, _, _, +new, +old}, _, _}:
      Rl.Links(v, t, m, new, old, lo, hi)

# the end of the memory
def End(h: Given) -> Nat:
  match h:
    case Given{Ss.Here{_, _, +g, _, _}, _, _}:
      Nat.mul(Hp.Eng.pages(g), Nt.Page.words())

# the two words of the pair at j
def pair.first(h: Given, +m: List<&2, Nt.Wd>, +e: Nat, +d: Bool, +j: Nat, +wa: Nt.Wd, +wb: Nt.Wd, +ls: List<&2, Nt.Wd>, w: {Hp.Mem.words(2n, m, j) == [wa, wb] : List<&2, Nt.Wd>}, +up: Gc.Le(2n+j, End(h))) ->
  {Nt.State.exp(Ss.Here.state(At(h, m, e)), Nt.Exp.load{Rt.L(0n), 0n}, Con{Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, j, True{}}, ls}) == Some{wa} : Maybe<&2, Nt.Wd>}:
  match h:
    case Given{Ss.Here{_, +r, +g, _, _}, _, _}:
      Rf.load.yes(m, Hp.Eng.pages(g), j, wa, K.le.trans(1n+j, 2n+j, Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), K.le.succ(1n+j, 1n+j, K.le.refl(1n+j)), up), Equal.cong(List<&2, Nt.Wd>, Nt.Wd, l => Rf.Wds.first(l), Hp.Mem.words(2n, m, j), [wa, wb], w))

def pair.second(h: Given, +m: List<&2, Nt.Wd>, +e: Nat, +d: Bool, +j: Nat, +wa: Nt.Wd, +wb: Nt.Wd, +ls: List<&2, Nt.Wd>, w: {Hp.Mem.words(2n, m, j) == [wa, wb] : List<&2, Nt.Wd>}, +up: Gc.Le(2n+j, End(h))) ->
  {Nt.State.exp(Ss.Here.state(At(h, m, e)), Nt.Exp.load{Rt.L(0n), 1n}, Con{Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, j, True{}}, ls}) == Some{wb} : Maybe<&2, Nt.Wd>}:
  match h:
    case Given{Ss.Here{_, +r, +g, _, _}, _, _}:
      Rf.load.yes(m, Hp.Eng.pages(g), 1n+j, wb, up, Equal.cong(List<&2, Nt.Wd>, Nt.Wd, l => Rf.Wds.second(l), Hp.Mem.words(2n, m, j), [wa, wb], w))

# the first pair of the chain t, and the rest wb after it
def Open(+h: Given, +u: Fl.Val, +v2: Fl.Val, +t: Nt.Wd, +m: List<&2, Nt.Wd>, +e: Nat, +lo: Nat, +hi: Nat) -> Data:
  Hp.Ex(Bool, d => Hp.Ex(Nat, j => Hp.Ex(Nt.Wd, wa => Hp.Ex(Nt.Wd, wb => Gc.And({t == Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, j, True{}} : Nt.Wd},
    Gc.And({Hp.Mem.words(2n, m, j) == [wa, wb] : List<&2, Nt.Wd>}, Gc.And(Gc.And(Gc.Le(lo, j), Gc.Le(2n+j, hi)), Gc.And(Ss.Here.holds(At(h, m, e), Re.Tree.of(u), wa), LinksAt(h, v2, wb, m, lo, hi)))))))))

def links.open(h: Given, +u: Fl.Val, +v2: Fl.Val, +t: Nt.Wd, +m: List<&2, Nt.Wd>, +e: Nat, +lo: Nat, +hi: Nat, ln: LinksAt(h, Fl.Val.tup{Bk.Quan.Q1{}, u, v2}, t, m, lo, hi)) -> Open(h, u, v2, t, m, e, lo, hi):
  match h ln:
    case Given{Ss.Here{_, _, _, _, _}, _, _} Tuple{d, Tuple{j, Tuple{wa, Tuple{wb, Tuple{et, Tuple{w, Tuple{range, Tuple{ha, more}}}}}}}}:
      (d, (j, (wa, (wb, (et, (w, (range, (ha, more))))))))

# the rest of the chain after a write below its cells
def links.next(h: Given, +v: Fl.Val, +t: Nt.Wd, +m: List<&2, Nt.Wd>, +lo: Nat, +hi: Nat, +ws: List<&2, Nt.Wd>, +b: Nat, +low: Gc.Le(Nat.add(M.len(ws), b), lo), same: Same(h, m, Nt.Mem.put(ws, m, b)), ln: LinksAt(h, v, t, m, lo, hi)) -> LinksAt(h, v, t, Nt.Mem.put(ws, m, b), lo, hi):
  match h same:
    case Given{Ss.Here{_, _, _, +new, +old}, _, _} Tuple{+keeps, _}:
      Rl.links.put(v, t, m, new, old, lo, hi, hi, ws, b, Inr{low}, K.le.refl(hi), keeps, ln)

def below.le(+l: Nat, +lo: Nat, +few: Gc.Le(1n+l, 15n), +low: Gc.Le(24n, lo)) -> Gc.Le(1n+Nat.add(l, Place()), lo):
  K.le.trans(1n+Nat.add(l, Place()), 24n, lo, place.low(l, few), low)

def made.fill(+n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Given, +live0: Ok(x, h), +room: Gc.Le(24n, Here.top(h)), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +u: Fl.Val, +rest: Fl.Val, +tu: Ss.T(Fl.Val.is_term(u)), +gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +lo: Nat, +hi: Nat, +low: Gc.Le(24n, lo), +up: Gc.Le(hi, End(h)), +b: Nat, -c: Maybe<&2, Fl.Val>,
  +d: Bool, +j: Nat, +wa: Nt.Wd, +wb: Nt.Wd, +w: {Hp.Mem.words(2n, m, j) == [wa, wb] : List<&2, Nt.Wd>}, +range: Gc.And(Gc.Le(lo, j), Gc.Le(2n+j, hi)), +ha: Ss.Here.holds(At(h, m, e), Re.Tree.of(u), wa), +more: LinksAt(h, Fl.Val.chain(rest), wb, m, lo, hi), +fi: Fill(x, h, m, e, vs, u, wa),
  ih: @+p: Nat -> @+m2: List<&2, Nt.Wd> -> @+t2: Nt.Wd -> LinksAt(h, Fl.Val.chain(rest), t2, m2, lo, hi) -> Filled(x, h, m2, e, Fl.Val.snoc(vs, u)) -> Packed(x, h, k, c, b, p, Fields(x, p, t2, Place(), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), At(h, m2, e)))) -> Packed(x, h, k, c, 1n+b, n, Fields(x, n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, j, True{}}, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e))):
  (st, (fl2, same)) = fi
  +t = {Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, j, True{}} : Nt.Wd}
  +a = Nat.add(Fl.Val.length(vs), Place())
  +free = below.le(Fl.Val.length(vs), lo, few, low)
  +top = K.le.trans(2n+j, hi, End(h), L.snd(Gc.Le(lo, j), Gc.Le(2n+j, hi), range), up)
  +w2 = Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(2n, Nt.Mem.put([wa], m, Nat.add(Fl.Val.length(vs), Place())), j), Hp.Mem.words(2n, m, j), [wa, wb], Rl.far.words([wa], m, a, lo, hi, j, Inr{free}, L.fst(Gc.Le(lo, j), Gc.Le(2n+j, hi), range), L.snd(Gc.Le(lo, j), Gc.Le(2n+j, hi), range)), w)
  +more2 = links.next(h, Fl.Val.chain(rest), wb, m, lo, hi, [wa], a, free, same, more)
  round.go(n, x, fine, h, live0, room, k, m, e, vs, good, few, u, t, wa, pair.first(h, m, e, d, j, wa, wb, [Nt.Wd.adr{Place()}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Rf.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{1n}], w, top), st, wb, Rf.data.word(u, wa, tu, gu, Sv.tree.word(Re.Tree.of(u), At(h, m, e), wa, Sp.tree.value(u), ha)),
    pair.second(h, Nt.Mem.put([wa], m, Nat.add(Fl.Val.length(vs), Place())), e, d, j, wa, wb, [Nt.Wd.adr{Place()}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Rf.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{1n}, wa], w2, top), b, c, fields.one(x, n, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e), {==}, M.ne.lt(Fl.Val.length(vs), 15n, few), {==}), +p => ih(p, Nt.Mem.put([wa], m, Nat.add(Fl.Val.length(vs), Place())), wb, more2, fl2))

def made.step(+n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Given, +live0: Ok(x, h), +room: Gc.Le(24n, Here.top(h)), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +fl: Filled(x, h, m, e, vs), +u: Fl.Val, +rest: Fl.Val, +tu: Ss.T(Fl.Val.is_term(u)), +gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +lo: Nat, +hi: Nat, +low: Gc.Le(24n, lo), +up: Gc.Le(hi, End(h)), +b: Nat, -c: Maybe<&2, Fl.Val>, +t: Nt.Wd,
  +o: Open(h, u, Fl.Val.chain(rest), t, m, e, lo, hi), ih: @+p: Nat -> @+m2: List<&2, Nt.Wd> -> @+t2: Nt.Wd -> LinksAt(h, Fl.Val.chain(rest), t2, m2, lo, hi) -> Filled(x, h, m2, e, Fl.Val.snoc(vs, u)) -> Packed(x, h, k, c, b, p, Fields(x, p, t2, Place(), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), At(h, m2, e)))) -> Packed(x, h, k, c, 1n+b, n, Fields(x, n, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e))):
  (d, (j, (wa, (wb, (et, (w, (range, (ha, more)))))))) = o
  %Equal.sym(Nt.Wd, t, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, j, True{}}, et) : Packed(x, h, k, c, 1n+b, n, Fields(x, n, _, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e)))
  made.fill(n, x, fine, h, live0, room, k, m, e, vs, good, few, u, rest, tu, gu, lo, hi, low, up, b, c, d, j, wa, wb, w, range, ha, more, fill(x, fine, h, live0, room, m, e, vs, good, few, u, wa, ha, fl), ih)

# the fields end, and the word of the constructor is made
def end.run(+n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Given, +live0: Ok(x, h), +room: Gc.Le(24n, Here.top(h)), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(x, h, m, e, vs), +some: Gc.Le(Fl.Val.length(vs), 15n), +b: Nat, +t: Nt.Wd, h1: {Nt.Test.run(Nt.Test.lab{Rf.Unit.name()}, t, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}) ->
  Packed(x, h, k, Rf.Total(vs, Some{Fl.Val.nil{}}), b, n, Fields(x, n, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e))):
  %Equal.sym(Maybe<&2, Fl.Val>, Rf.Total(vs, Some{Fl.Val.nil{}}), Some{vs}, Rf.total.last(vs, good)) : Packed(x, h, k, _, b, n, Fields(x, n, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e)))
  Inr{(m, (e, (fields.last(x, n, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e), some, place.fits(x, fine, h, live0, room), h1), (fl, (good, some)))))}

# r gives the label, with no fields: they are those of no constructor
def odd.packed(+n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Given, +live0: Ok(x, h), +room: Gc.Le(24n, Here.top(h)), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(x, h, m, e, vs), +b: Nat, +r: Nt.Res, eq: {r == Nt.Res.ret{Nt.Wd.odd{k}, Ss.Here.state(At(h, m, e))} : Nt.Res}) -> Packed(x, h, k, None{}, b, n, r):
  Inr{(m, (e, (eq, filled.none(x, h, m, e, vs, fl))))}

def made.full(+n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Given, +live0: Ok(x, h), +room: Gc.Le(24n, Here.top(h)), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(x, h, m, e, vs), +u: Fl.Val, +rest: Fl.Val, +lo: Nat, +hi: Nat, +b: Nat, +t: Nt.Wd, +sum: {Nat.add(Fl.Val.length(vs), 0n) == 15n : Nat}, +o: Open(h, u, Fl.Val.chain(rest), t, m, e, lo, hi)) ->
  Packed(x, h, k, None{}, b, n, Fields(x, n, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e))):
  (d, (j, (wa, (wb, (et, _))))) = o
  %Equal.sym(Nt.Wd, t, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, j, True{}}, et) : Packed(x, h, k, None{}, b, n, Fields(x, n, _, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e)))
  odd.packed(n, x, fine, h, live0, room, k, m, e, vs, good, fl, b, Fields(x, n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, j, True{}}, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e)), fields.full(x, n, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, j, True{}}, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e), {==}, Rf.full.of(Fl.Val.length(vs), sum)))

def chain.none(h: Given, +t: Nt.Wd, +m: List<&2, Nt.Wd>, +lo: Nat, +hi: Nat, ln: LinksAt(h, Fl.Val.chain(Fl.Val.nil{}), t, m, lo, hi)) -> {t == Nt.Wd.lab{Rf.Unit.name()} : Nt.Wd}:
  match h:
    case Given{Ss.Here{_, _, _, _, _}, _, _}:
      ln

# LAW: the fields of the pairs go to their places, when there are places for them
def made.run(rest: Fl.Val, p: Nat, +n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Given, +live0: Ok(x, h), +room: Gc.Le(24n, Here.top(h)), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +e: Nat, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(x, h, m, e, vs), +sum: {Nat.add(Fl.Val.length(vs), p) == 15n : Nat}, +gr: Ss.T(Re.Val.is_good(rest, Re.Place.fields{})), +lo: Nat, +hi: Nat, +low: Gc.Le(24n, lo), +up: Gc.Le(hi, End(h)), +t: Nt.Wd, +ln: LinksAt(h, Fl.Val.chain(rest), t, m, lo, hi)) ->
  Packed(x, h, k, Rf.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(rest), p), rest)), p, n, Fields(x, n, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e))):
  match rest p:
    case Fl.Val.nil{} +p0:
      +et = chain.none(h, t, m, lo, hi, ln)
      %Equal.sym(Bool, Nat.is_le(0n, p0), True{}, K.le.of_zero(p0)) : Packed(x, h, k, Rf.Total(vs, Fl.Fields.ctor(_, Fl.Val.nil{})), p0, n, Fields(x, n, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e)))
      end.run(n, x, fine, h, live0, room, k, m, e, vs, good, fl, Rf.all.of(Fl.Val.length(vs), p0, sum), p0, t, (%Equal.sym(Nt.Wd, t, Nt.Wd.lab{Rf.Unit.name()}, et) : {Nt.Test.run(Nt.Test.lab{Rf.Unit.name()}, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}; {==}))
    case Fl.Val.con{+u, +r2} 0n:
      made.full(n, x, fine, h, live0, room, k, m, e, vs, good, fl, u, r2, lo, hi, 0n, t, sum, links.open(h, u, Fl.Val.chain(r2), t, m, e, lo, hi, ln))
    case Fl.Val.con{+u, +r2} 1n+(+p2):
      +ok = Nat.is_le(Fl.Val.length(r2), p2)
      %Rf.total.next(ok, vs, u, r2, good) : Packed(x, h, k, _, 1n+p2, n, Fields(x, n, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e)))
      +one = K.and.i(Fl.Val.is_term(u) && Re.Val.is_good(u, Re.Place.value{}), True{}, K.and.i(Fl.Val.is_term(u), Re.Val.is_good(u, Re.Place.value{}), Rk.field.term(u, r2, gr), Rk.field.good(u, r2, gr)), {==})
      made.step(n, x, fine, h, live0, room, k, m, e, vs, good, Rf.few.of(Fl.Val.length(vs), p2, sum), fl, u, r2, Rk.field.term(u, r2, gr), Rk.field.good(u, r2, gr), lo, hi, low, up, p2, Rf.Total(Fl.Val.snoc(vs, u), Fl.Fields.ctor(ok, r2)), t, links.open(h, u, Fl.Val.chain(r2), t, m, e, lo, hi, ln),
        +q => +m2 => +t2 => +ln2 => +fl2 => made.run(r2, p2, q, x, fine, h, live0, room, k, m2, e, Fl.Val.snoc(vs, u), Rf.snoc.good(vs, u, good, one), fl2, Rf.sum.next(vs, u, good, p2, sum), Rk.field.rest(u, r2, gr), lo, hi, low, up, t2, ln2))
    case Fl.Val.lab{+k0} _:
      K.ff(Packed(x, h, k, Rf.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.lab{k0}), p), Fl.Val.lab{k0})), p, n, Fields(x, n, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e))), gr)
    case Fl.Val.rfl{} _:
      K.ff(Packed(x, h, k, Rf.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.rfl{}), p), Fl.Val.rfl{})), p, n, Fields(x, n, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e))), gr)
    case Fl.Val.opq{} _:
      K.ff(Packed(x, h, k, Rf.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.opq{}), p), Fl.Val.opq{})), p, n, Fields(x, n, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e))), gr)
    case Fl.Val.tup{+q0, +a0, +b0} _:
      K.ff(Packed(x, h, k, Rf.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.tup{q0, a0, b0}), p), Fl.Val.tup{q0, a0, b0})), p, n, Fields(x, n, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e))), gr)
    case Fl.Val.ctor{+k0, +vs0} _:
      K.ff(Packed(x, h, k, Rf.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.ctor{k0, vs0}), p), Fl.Val.ctor{k0, vs0})), p, n, Fields(x, n, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e))), gr)
    case Fl.Val.nat{+n0} _:
      K.ff(Packed(x, h, k, Rf.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.nat{n0}), p), Fl.Val.nat{n0})), p, n, Fields(x, n, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e))), gr)
    case Fl.Val.u32{+u0} _:
      K.ff(Packed(x, h, k, Rf.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.u32{u0}), p), Fl.Val.u32{u0})), p, n, Fields(x, n, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e))), gr)
    case Fl.Val.word{+n0, +w0} _:
      K.ff(Packed(x, h, k, Rf.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.word{n0, w0}), p), Fl.Val.word{n0, w0})), p, n, Fields(x, n, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e))), gr)
    case Fl.Val.odd{+k0} _:
      K.ff(Packed(x, h, k, Rf.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.odd{k0}), p), Fl.Val.odd{k0})), p, n, Fields(x, n, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e))), gr)
    case Fl.Val.fun{+f0, +vs0} _:
      K.ff(Packed(x, h, k, Rf.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.fun{f0, vs0}), p), Fl.Val.fun{f0, vs0})), p, n, Fields(x, n, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e))), gr)
    case Fl.Val.exp{+f0, +vs0} _:
      K.ff(Packed(x, h, k, Rf.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.exp{f0, vs0}), p), Fl.Val.exp{f0, vs0})), p, n, Fields(x, n, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, e))), gr)

# A constructor in place of pairs
# -------------------------------

# r gives the pairs of the constructor k2 of vs2, past the 16 words; the fields vs stay there
def Gone(+x: Ss.Fix, +h: Given, +vs: Fl.Val, +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +b: Nat, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(b, n, r), Hp.Ex(Nt.Wd, t => Hp.Ex(List<&2, Nt.Wd>, m2 => Hp.Ex(Nat, e2 => Gc.And({r == Nt.Res.ret{t, Ss.Here.state(At(h, m2, e2))} : Nt.Res},
    Gc.And(Filled(x, h, m2, e2, vs), Gc.And(LinksAt(h, Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k2}, Fl.Val.chain(vs2)}, t, m2, Here.top(h), e2), Gc.Le(e2, End(h)))))))))

# hp as a register at itself
def at.fits(+y: Rt.Layout, r: Gc.Regs, h: Gc.Le(Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), Hp.Regs.most(y, r))) -> Gc.Le(Nat.add(Fl.Split.room(), Gc.Regs.hp(Hp.Regs.at(r, Gc.Regs.hp(r)))), Hp.Regs.most(y, Hp.Regs.at(r, Gc.Regs.hp(r)))):
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      h

# the sums. l: how many fields
def fields.low(+l: Nat, +few: Gc.Le(l, 15n), +hp: Nat, +low: Gc.Le(24n, hp)) -> Gc.Le(Nat.add(l, Place()), hp):
  L.lin([l, hp], L.P{L.V{0n}, L.C{8n}}, L.V{1n}, [L.F{L.V{0n}, L.C{15n}}, L.F{L.C{24n}, L.V{1n}}], (few, (low, Unit{})), {==})

def gone.pair(+y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +a: Nat, +k: Nat, +live0: Hp.Live(y, q, max, r, g, new, old),
  +spare: Gc.Le(Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), Hp.Regs.most(y, r)), +far: Gc.Le(Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), a), +m: List<&2, Nt.Wd>, +same0: Same(Given{Ss.Here{m0, r, g, new, old}, a, k}, m0, m), +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(Fl.Val.length(vs), 15n), +hl: Ah.Holds.list(Re.Val.tree(vs, True{}), m, new, old, Place()),
  +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +n: Nat, +r0: Nt.Res, +t: Nt.Wd, c: Ss.Here, +e1: {r0 == Nt.Res.ret{t, Ss.Here.state(c)} : Nt.Res}, +ln1: Rl.Linked(Ss.Fix{y, q, max, st, ps}, 0n, Ss.Here{m, Hp.Regs.at(r, Gc.Regs.hp(r)), g, new, old}, c, Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k2}, Fl.Val.chain(vs2)}, t)) ->
  Gone(Ss.Fix{y, q, max, st, ps}, Given{Ss.Here{m0, r, g, new, old}, a, k}, vs, k2, vs2, Rs.Split.steps(Ss.Fix{y, q, max, st, ps}), n, r0):
  match c ln1:
    case Ss.Here{+mc, +rc, +gc, +nc, +oc} Tuple{+lc, Tuple{Tuple{+ka, Tuple{+eg, Tuple{+b, Tuple{+er, _}}}}, Tuple{Tuple{+low, +nd}, Tuple{Tuple{+wr, _}, +links}}}}:
      +h = {Given{Ss.Here{m0, r, g, new, old}, a, k} : Given}
      +hp = Gc.Regs.hp(r)
      +hc = Gc.Regs.hp(rc)
      +xs = Re.Val.tree(vs, True{})
      +e4 = Rf.hp.last(r, hp, b, rc, er)
      +low2 = {(%Rk.at.hp(r, hp) : Gc.Le(_, hc); low) : Gc.Le(hp, hc)}
      +nd2 = {(%Rk.at.hp(r, hp) : Gc.Le(hc, Nat.add(32n, _)); nd) : Gc.Le(hc, Nat.add(32n, hp))}
      +wr2 = {(%Rk.at.hp(r, hp) : Rl.Wrote(m, mc, _, hc); wr) : Rl.Wrote(m, mc, hp, hc)}
      +most = K.le.trans(hc, Nat.add(32n, hp), Hp.Regs.most(y, r), nd2, spare)
      +live3 = Hp.up(y, layout, q, max, r, g, new, old, live0, hc, low2, most)
      +kn = Rl.keeps.narrow(m, new, old, mc, nc, oc, ka)
      +fit = Wr.live.fit(y, q, max, r, g, new, old, live0)
      +own = {(kn, Rl.wrote.words(m, mc, hp, hc, wr2, a, k, Inr{K.le.trans(hc, Nat.add(32n, hp), a, nd2, far)})) : Same(h, m, mc)}
      +same = Rl.wrote.words(m, mc, hp, hc, wr2, Place(), Gc.Tree.count(xs), Inl{(%Equal.sym(Nat, Gc.Tree.count(xs), Fl.Val.length(vs), Rf.tree.count(vs, good)) : Gc.Le(Nat.add(_, Place()), hp); fields.low(Fl.Val.length(vs), few, hp, hp.low(y, layout, r, new, old, fit)))})
      +end = L.snd(Gc.Le(4n, Gc.Regs.end(r)), Gc.Le(Hp.Regs.most(y, r), Gc.Regs.end(r)), Ce.end.of(y, layout, r, new, old, fit))
      Inr{(t, (mc, (hc, (Equal.trans(Nt.Res, r0, Nt.Res.ret{t, Hp.State.of(mc, rc, gc)}, Nt.Res.ret{t, Hp.State.of(mc, Hp.Regs.at(r, hc), g)}, e1, Rf.state.at(t, mc, rc, gc, Hp.Regs.at(r, hc), g, e4, eg)),
        ((Sh.live.in(y, q, max, st, ps, mc, Hp.Regs.at(r, hc), g, new, old, live3, Sh.live.flats(y, q, max, st, ps, mc, rc, gc, nc, oc, lc)), (same.trans(h, m0, m, mc, same0, own), Ah.keep.list(xs, m, new, old, mc, new, old, kn, Place(), same, hl))),
          ((%Rk.at.hp(r, hp) : Rl.Links(Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k2}, Fl.Val.chain(vs2)}, t, mc, new, old, _, hc); links), (%Gr.live.pages(y, q, max, r, g, new, old, live0) : Gc.Le(hc, _); K.le.trans(hc, Hp.Regs.most(y, r), Gc.Regs.end(r), most, end))))))))}

def gone.at(+y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +a: Nat, +k: Nat, +live0: Hp.Live(y, q, max, r, g, new, old),
  +spare: Gc.Le(Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), Hp.Regs.most(y, r)), +far: Gc.Le(Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), a), +m: List<&2, Nt.Wd>, +same0: Same(Given{Ss.Here{m0, r, g, new, old}, a, k}, m0, m), +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(Fl.Val.length(vs), 15n), +hl: Ah.Holds.list(Re.Val.tree(vs, True{}), m, new, old, Place()),
  +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +n: Nat, +r0: Nt.Res, c1: Rs.Chained(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, Hp.Regs.at(r, Gc.Regs.hp(r)), g, new, old}, k2, vs2, Rs.Split.steps(Ss.Fix{y, q, max, st, ps}), n, r0)) -> Gone(Ss.Fix{y, q, max, st, ps}, Given{Ss.Here{m0, r, g, new, old}, a, k}, vs, k2, vs2, Rs.Split.steps(Ss.Fix{y, q, max, st, ps}), n, r0):
  match c1:
    case Inl{s}:
      Inl{s}
    case Inr{Tuple{+t, Tuple{+c, Tuple{+e1, +ln1}}}}:
      gone.pair(y, layout, q, max, st, ps, m0, r, g, new, old, a, k, live0, spare, far, m, same0, vs, good, few, hl, k2, vs2, n, r0, t, c, e1, ln1)

# Rt.split makes the pairs of the constructor v
def split.top(+x: Ss.Fix, +n: Nat, +w: Nt.Wd, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +a: Nat, +k: Nat, +m: List<&2, Nt.Wd>) -> {Rs.Split(x, n, w, At(Given{Ss.Here{m0, r, g, new, old}, a, k}, m, Here.top(Given{Ss.Here{m0, r, g, new, old}, a, k}))) == Rs.Split(x, n, w, Ss.Here{m, Hp.Regs.at(r, Gc.Regs.hp(r)), g, new, old}) : Nt.Res}:
  {==}

def gone.run(x: Ss.Fix, +fine: Ss.Fix.fine(x), h: Given, +live0: Ok(x, h), +room: Gc.Le(24n, Here.top(h)), +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(Fl.Val.length(vs), 15n), +fl: Filled(x, h, m, Here.top(h), vs), +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), +gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  +other: {Ss.Is.pair(v) == False{} : Bool}, +hw: Ss.Here.holds(At(h, m, Here.top(h)), Re.Tree.of(v), Sv.Val.word(v, a)), +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +ev: {Fl.Val.view(v) == Some{Fl.View{k2, vs2}} : Maybe<&2, Fl.View>}, +no: {Rs.Is.one(Sv.Val.word(v, a)) == False{} : Bool}, +n: Nat) ->
  Gone(x, h, vs, k2, vs2, Rs.Split.steps(x), n, Rs.Split(x, n, Sv.Val.word(v, a), At(h, m, Here.top(h)))):
  match x fine h live0 fl:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, +named} Given{Ss.Here{+m0, +r, +g, +new, +old}, +a0, +k0} Tuple{+lv, Tuple{+spare, +far}} Tuple{+live, Tuple{+same, +hl}}:
      +x1 = {Ss.Fix{y, q, max, st, ps} : Ss.Fix}
      +h1 = {Ss.Here{m, Hp.Regs.at(r, Gc.Regs.hp(r)), g, new, old} : Ss.Here}
      +one = Rf.says.some(x1, h1, k2, vs2, Sv.Val.word(v, a), n, Rs.Split(x1, n, Sv.Val.word(v, a), h1), Fl.Val.view(v), ev, no,
        Rs.split.value(v, a, x1, (layout, named), n, h1, live, at.fits(y, r, spare), term, gv, other, hw, Inl{no}))
      %Equal.sym(Nt.Res, Rs.Split(x1, n, Sv.Val.word(v, a), At(Given{Ss.Here{m0, r, g, new, old}, a0, k0}, m, Here.top(Given{Ss.Here{m0, r, g, new, old}, a0, k0}))), Rs.Split(x1, n, Sv.Val.word(v, a), h1), split.top(x1, n, Sv.Val.word(v, a), m0, r, g, new, old, a0, k0, m)) : Gone(x1, Given{Ss.Here{m0, r, g, new, old}, a0, k0}, vs, k2, vs2, Rs.Split.steps(x1), n, _)
      gone.at(y, layout, q, max, st, ps, m0, r, g, new, old, a0, k0, Sh.live.out(y, q, max, st, ps, m0, r, g, new, old, lv), spare, far, m, same, vs, good, few, hl, k2, vs2, n, Rs.Split(x1, n, Sv.Val.word(v, a), h1), one)

# A pair
# ------

def filled.live(-x: Ss.Fix, h: Given, -m: List<&2, Nt.Wd>, -e: Nat, -vs: Fl.Val, f: Filled(x, h, m, e, vs)) -> Ss.Here.live(x, At(h, m, e)):
  match h f:
    case Given{Ss.Here{_, _, _, _, _}, _, _} Tuple{a, _}:
      a

def holds.same(h: Given, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +e: Nat, +z: Gc.Tree, +w: Nt.Wd, same: Same(h, m, n), +hw: Ss.Here.holds(At(h, m, e), z, w)) -> Ss.Here.holds(At(h, n, e), z, w):
  match h same:
    case Given{Ss.Here{_, _, _, +new, +old}, _, _} Tuple{+keeps, _}:
      Ah.keep(z, m, new, old, n, new, old, keeps, w, hw)

# the second component comes after the first one went to its place
def pair.last(+n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Given, +live0: Ok(x, h), +room: Gc.Le(24n, Here.top(h)), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +q0: Bk.Quan, +u: Fl.Val, +b: Fl.Val, +tu: Ss.T(Fl.Val.is_term(u)), +gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +t: Nt.Wd, +v: Nt.Wd, +ld: {Nt.State.exp(Ss.Here.state(At(h, m, Here.top(h))), Nt.Exp.load{Rt.L(0n), 0n}, Con{t, [Nt.Wd.adr{Place()}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Rf.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{1n}]}) == Some{v} : Maybe<&2, Nt.Wd>}, +hv: Ss.Here.holds(At(h, m, Here.top(h)), Re.Tree.of(u), v),
  +st: {Nt.State.store(Ss.Here.state(At(h, m, Here.top(h))), Nat.add(Fl.Val.length(vs), Place()), v) == Some{Ss.Here.state(At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Place())), Here.top(h)))} : Maybe<&2, Nt.State>}, +fl2: Filled(x, h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Place())), Here.top(h), Fl.Val.snoc(vs, u)), +bd: Nat, -c: Maybe<&2, Fl.Val>, way: {Fields(x, n, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))) == Rf.Runs(x, n, Rf.Fields.take(), Args(t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), At(h, m, Here.top(h))) : Nt.Res},
  o: Hp.Ex(Nt.Wd, y => Gc.And({Nt.State.exp(Ss.Here.state(At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Place())), Here.top(h))), Nt.Exp.load{Rt.L(0n), 1n}, Con{t, [Nt.Wd.adr{Place()}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Rf.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{1n}, v]}) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Place())), Here.top(h)), Re.Tree.of(b), y))), ih: @+q: Nat -> @+m2: List<&2, Nt.Wd> -> @+t2: Nt.Wd -> Ss.Here.holds(At(h, m2, Here.top(h)), Re.Tree.of(b), t2) -> Filled(x, h, m2, Here.top(h), Fl.Val.snoc(vs, u)) -> Packed(x, h, k, c, bd, q, Fields(x, q, t2, Place(), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), At(h, m2, Here.top(h))))) -> Packed(x, h, k, c, 1n+bd, n, Fields(x, n, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)))):
  (+t2, (ld2, +h2)) = o
  round.go(n, x, fine, h, live0, room, k, m, Here.top(h), vs, good, few, u, t, v, ld, st, t2, Rf.data.word(u, v, tu, gu, Sv.tree.word(Re.Tree.of(u), At(h, m, Here.top(h)), v, Sp.tree.value(u), hv)), ld2, bd, c, way, +q => ih(q, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Place())), t2, h2, fl2))

def pair.first.go(+n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Given, +live0: Ok(x, h), +room: Gc.Le(24n, Here.top(h)), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(x, h, m, Here.top(h), vs), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +q0: Bk.Quan, +u: Fl.Val, +b: Fl.Val, +tu: Ss.T(Fl.Val.is_term(u)), +gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +t: Nt.Wd, +hw: Ss.Here.holds(At(h, m, Here.top(h)), Re.Tree.of(Fl.Val.tup{q0, u, b}), t), +bd: Nat, -c: Maybe<&2, Fl.Val>, way: {Fields(x, n, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))) == Rf.Runs(x, n, Rf.Fields.take(), Args(t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), At(h, m, Here.top(h))) : Nt.Res},
  +v: Nt.Wd, +ld: {Nt.State.exp(Ss.Here.state(At(h, m, Here.top(h))), Nt.Exp.load{Rt.L(0n), 0n}, Con{t, [Nt.Wd.adr{Place()}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Rf.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{1n}]}) == Some{v} : Maybe<&2, Nt.Wd>}, +hv: Ss.Here.holds(At(h, m, Here.top(h)), Re.Tree.of(u), v), +fi: Fill(x, h, m, Here.top(h), vs, u, v), ih: @+q: Nat -> @+m2: List<&2, Nt.Wd> -> @+t2: Nt.Wd -> Ss.Here.holds(At(h, m2, Here.top(h)), Re.Tree.of(b), t2) -> Filled(x, h, m2, Here.top(h), Fl.Val.snoc(vs, u)) -> Packed(x, h, k, c, bd, q, Fields(x, q, t2, Place(), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), At(h, m2, Here.top(h))))) -> Packed(x, h, k, c, 1n+bd, n, Fields(x, n, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)))):
  (st, (fl2, same)) = fi
  +ls = {Con{t, [Nt.Wd.adr{Place()}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Rf.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{1n}, v]} : List<&2, Nt.Wd>}
  +c2 = At(h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Place())), Here.top(h))
  pair.last(n, x, fine, h, live0, room, k, m, vs, good, few, q0, u, b, tu, gu, t, v, ld, hv, st, fl2, bd, c, way,
    Sh.load(x, fine, c2, filled.live(x, h, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Place())), Here.top(h), Fl.Val.snoc(vs, u), fl2), Nt.Cell.pair{q0}, {==}, Fl.Val.is_data(Fl.Val.tup{q0, u, b}), Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(b)), t, holds.same(h, m, Nt.Mem.put([v], m, Nat.add(Fl.Val.length(vs), Place())), Here.top(h), Re.Tree.of(Fl.Val.tup{q0, u, b}), t, same, hw), 1n, Re.Tree.of(b), {==}, Sp.tree.value(b), Rt.L(0n), ls, Rk.exp.loc(c2, 0n, ls, t, {==})), ih)

def pair.open(+n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Given, +live0: Ok(x, h), +room: Gc.Le(24n, Here.top(h)), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(x, h, m, Here.top(h), vs), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +q0: Bk.Quan, +u: Fl.Val, +b: Fl.Val, +tu: Ss.T(Fl.Val.is_term(u)), +gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +t: Nt.Wd, +hw: Ss.Here.holds(At(h, m, Here.top(h)), Re.Tree.of(Fl.Val.tup{q0, u, b}), t), +bd: Nat, -c: Maybe<&2, Fl.Val>, way: {Fields(x, n, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))) == Rf.Runs(x, n, Rf.Fields.take(), Args(t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), At(h, m, Here.top(h))) : Nt.Res},
  o: Hp.Ex(Nt.Wd, y => Gc.And({Nt.State.exp(Ss.Here.state(At(h, m, Here.top(h))), Nt.Exp.load{Rt.L(0n), 0n}, Con{t, [Nt.Wd.adr{Place()}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Rf.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{1n}]}) == Some{y} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(At(h, m, Here.top(h)), Re.Tree.of(u), y))), ih: @+q: Nat -> @+m2: List<&2, Nt.Wd> -> @+t2: Nt.Wd -> Ss.Here.holds(At(h, m2, Here.top(h)), Re.Tree.of(b), t2) -> Filled(x, h, m2, Here.top(h), Fl.Val.snoc(vs, u)) -> Packed(x, h, k, c, bd, q, Fields(x, q, t2, Place(), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), At(h, m2, Here.top(h))))) -> Packed(x, h, k, c, 1n+bd, n, Fields(x, n, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)))):
  (+v, (ld, +hv)) = o
  pair.first.go(n, x, fine, h, live0, room, k, m, vs, good, fl, few, q0, u, b, tu, gu, t, hw, bd, c, way, v, ld, hv, fill(x, fine, h, live0, room, m, Here.top(h), vs, good, few, u, v, hv, fl), ih)

def pair.step(+n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Given, +live0: Ok(x, h), +room: Gc.Le(24n, Here.top(h)), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(x, h, m, Here.top(h), vs), +few: Gc.Le(1n+Fl.Val.length(vs), 15n), +q0: Bk.Quan, +u: Fl.Val, +b: Fl.Val, +tu: Ss.T(Fl.Val.is_term(u)), +gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +t: Nt.Wd, +hw: Ss.Here.holds(At(h, m, Here.top(h)), Re.Tree.of(Fl.Val.tup{q0, u, b}), t), +bd: Nat, -c: Maybe<&2, Fl.Val>, way: {Fields(x, n, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))) == Rf.Runs(x, n, Rf.Fields.take(), Args(t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), At(h, m, Here.top(h))) : Nt.Res}, ih: @+q: Nat -> @+m2: List<&2, Nt.Wd> -> @+t2: Nt.Wd -> Ss.Here.holds(At(h, m2, Here.top(h)), Re.Tree.of(b), t2) -> Filled(x, h, m2, Here.top(h), Fl.Val.snoc(vs, u)) -> Packed(x, h, k, c, bd, q, Fields(x, q, t2, Place(), Fl.Val.length(Fl.Val.snoc(vs, u)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, u), True{}), At(h, m2, Here.top(h))))) ->
  Packed(x, h, k, c, 1n+bd, n, Fields(x, n, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)))):
  +ls = {Con{t, [Nt.Wd.adr{Place()}, Nt.Wd.num{Fl.Val.length(vs)}, Nt.Wd.lab{k}, Nt.Wd.num{Rf.Flag(Fl.Val.is_data.go(vs, True{}))}, Nt.Wd.num{1n}]} : List<&2, Nt.Wd>}
  pair.open(n, x, fine, h, live0, room, k, m, vs, good, fl, few, q0, u, b, tu, gu, t, hw, bd, c, way,
    Sh.load(x, fine, At(h, m, Here.top(h)), filled.live(x, h, m, Here.top(h), vs, fl), Nt.Cell.pair{q0}, {==}, Fl.Val.is_data(Fl.Val.tup{q0, u, b}), Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(b)), t, hw, 0n, Re.Tree.of(u), {==}, Sp.tree.value(u), Rt.L(0n), ls, Rk.exp.loc(At(h, m, Here.top(h)), 0n, ls, t, {==})), ih)

# A constructor
# -------------

def back.run(+x: Ss.Fix, +n: Nat, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, +t2: Nt.Wd) -> {Rf.Runs(x, 1n+n, Rf.Fields.back(), [t, Nt.Wd.adr{a}, Nt.Wd.num{i}, Nt.Wd.lab{k}, Nt.Wd.num{Rf.Flag(d)}, Nt.Wd.num{1n}, t2], c) == Fields(x, n, t2, a, i, k, d, c) : Nt.Res}:
  +ls = {[t, Nt.Wd.adr{a}, Nt.Wd.num{i}, Nt.Wd.lab{k}, Nt.Wd.num{Rf.Flag(d)}, Nt.Wd.num{1n}, t2] : List<&2, Nt.Wd>}
  Sr.run.jump(n, Nt.Fn.rt{Rt.Rt.fields()}, Con{Rt.L(6n), Con{Rt.L(1n), Con{Rt.L(2n), Con{Rt.L(3n), Con{Rt.L(4n), Con{Rt.L(5n), Nil{}}}}}}}, ls, Ss.Here.state(c), Ss.Fix.fs(x), Args(t2, a, i, k, d), Rk.exps.con(c, Rt.L(6n), Con{Rt.L(1n), Con{Rt.L(2n), Con{Rt.L(3n), Con{Rt.L(4n), Con{Rt.L(5n), Nil{}}}}}}, ls, t2, Con{Nt.Wd.adr{a}, Con{Nt.Wd.num{i}, Con{Nt.Wd.lab{k}, Con{Nt.Wd.num{Rf.Flag(d)}, Con{Nt.Wd.num{1n}, Nil{}}}}}}, Rk.exp.loc(c, 6n, ls, t2, {==}), Rk.exps.con(c, Rt.L(1n), Con{Rt.L(2n), Con{Rt.L(3n), Con{Rt.L(4n), Con{Rt.L(5n), Nil{}}}}}, ls, Nt.Wd.adr{a}, Con{Nt.Wd.num{i}, Con{Nt.Wd.lab{k}, Con{Nt.Wd.num{Rf.Flag(d)}, Con{Nt.Wd.num{1n}, Nil{}}}}}, Rk.exp.loc(c, 1n, ls, Nt.Wd.adr{a}, {==}), Rk.exps.con(c, Rt.L(2n), Con{Rt.L(3n), Con{Rt.L(4n), Con{Rt.L(5n), Nil{}}}}, ls, Nt.Wd.num{i}, Con{Nt.Wd.lab{k}, Con{Nt.Wd.num{Rf.Flag(d)}, Con{Nt.Wd.num{1n}, Nil{}}}}, Rk.exp.loc(c, 2n, ls, Nt.Wd.num{i}, {==}), Rk.exps.con(c, Rt.L(3n), Con{Rt.L(4n), Con{Rt.L(5n), Nil{}}}, ls, Nt.Wd.lab{k}, Con{Nt.Wd.num{Rf.Flag(d)}, Con{Nt.Wd.num{1n}, Nil{}}}, Rk.exp.loc(c, 3n, ls, Nt.Wd.lab{k}, {==}), Rk.exps.con(c, Rt.L(4n), Con{Rt.L(5n), Nil{}}, ls, Nt.Wd.num{Rf.Flag(d)}, Con{Nt.Wd.num{1n}, Nil{}}, Rk.exp.loc(c, 4n, ls, Nt.Wd.num{Rf.Flag(d)}, {==}), Rk.exps.con(c, Rt.L(5n), Nil{}, ls, Nt.Wd.num{1n}, Nil{}, Rk.exp.loc(c, 5n, ls, Nt.Wd.num{1n}, {==}), Rk.exps.nil(c, ls))))))))

# the rest of the code after a call that gives r
def After(+x: Ss.Fix, +n: Nat, +ls: List<&2, Nt.Wd>, +r: Nt.Res) -> Nt.Res:
  Nt.Res.then(r, w => s2 => Nt.Ins.run(n, Rf.Fields.back(), Nt.Wds.snoc(ls, w), s2, Ss.Fix.fs(x)))

def call.run(+q: Nat, +x: Ss.Fix, +t: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, +r: Nt.Res, e: {Rs.Split(x, q, t, c) == r : Nt.Res}) -> {Rf.Runs(x, 1n+q, Nt.Ins.call{Sl.Rt.split(), [Rt.L(0n)], Rf.Fields.back()}, Args(t, a, i, k, d), c) == After(x, 1n+q, Args(t, a, i, k, d), r) : Nt.Res}:
  +ls = Args(t, a, i, k, d)
  Sr.run.call(q, Sl.Rt.split(), [Rt.L(0n)], Rf.Fields.back(), ls, Ss.Here.state(c), Ss.Fix.fs(x), [t], r, Rk.exps.con(c, Rt.L(0n), Nil{}, ls, t, Nil{}, Rk.exp.loc(c, 0n, ls, t, {==}), Rk.exps.nil(c, ls)), e)

# the sums for the steps
def ctor.after(+q: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Given, +live0: Ok(x, h), +room: Gc.Le(24n, Here.top(h)), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +some: Gc.Le(Fl.Val.length(vs), 15n), +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +g2: Ss.T(Re.Val.is_good(vs2, Re.Place.fields{})), +p2: Nat, +sum: {Nat.add(Fl.Val.length(vs), 1n+p2) == 15n : Nat}, +t: Nt.Wd, +way: {Fields(x, 1n+q, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))) == Rf.Runs(x, 1n+q, Nt.Ins.call{Sl.Rt.split(), [Rt.L(0n)], Rf.Fields.back()}, Args(t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), At(h, m, Here.top(h))) : Nt.Res},
  gone: Gone(x, h, vs, k2, vs2, Rs.Split.steps(x), q, Rs.Split(x, q, t, At(h, m, Here.top(h))))) -> Packed(x, h, k, Rf.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{k2}, vs2}), 1n+p2), Fl.Val.con{Fl.Val.lab{k2}, vs2})), Rf.Bound(x, 1n+p2), 1n+q, Fields(x, 1n+q, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)))):
  match gone:
    case Inl{Tuple{+e, lt}}:
      Inl{(Equal.trans(Nt.Res, Fields(x, 1n+q, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))), Rf.Runs(x, 1n+q, Nt.Ins.call{Sl.Rt.split(), [Rt.L(0n)], Rf.Fields.back()}, Args(t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), At(h, m, Here.top(h))), Nt.Res.more{}, way, call.run(q, x, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)), Nt.Res.more{}, e)), Rf.steps.more(x, q, 1n+p2, lt))}
    case Inr{Tuple{+t2, Tuple{+m2, Tuple{+e2, Tuple{+e, Tuple{+fl2, Tuple{+links, up}}}}}}}:
      +r = {Nt.Res.ret{t2, Ss.Here.state(At(h, m2, e2))} : Nt.Res}
      +next = Fields(x, q, t2, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m2, e2))
      +one = {Equal.trans(Nt.Res, Fields(x, 1n+q, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))), Rf.Runs(x, 1n+q, Nt.Ins.call{Sl.Rt.split(), [Rt.L(0n)], Rf.Fields.back()}, Args(t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), At(h, m, Here.top(h))), next, way, Equal.trans(Nt.Res, Rf.Runs(x, 1n+q, Nt.Ins.call{Sl.Rt.split(), [Rt.L(0n)], Rf.Fields.back()}, Args(t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), At(h, m, Here.top(h))), After(x, 1n+q, Args(t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), r), next,
        call.run(q, x, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)), r, e), back.run(x, q, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m2, e2), t2))) : {Fields(x, 1n+q, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))) == next : Nt.Res}}
      packed.more(x, h, k, Rf.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{k2}, vs2}), 1n+p2), Fl.Val.con{Fl.Val.lab{k2}, vs2})), 2n+p2, Rf.Bound(x, 1n+p2), Rf.steps.le(x, p2), 1n+q, Fields(x, 1n+q, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))), packed.step(x, h, k, Rf.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{k2}, vs2}), 1n+p2), Fl.Val.con{Fl.Val.lab{k2}, vs2})), 1n+p2, q, Fields(x, 1n+q, t, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))), next, one,
        made.run(Fl.Val.con{Fl.Val.lab{k2}, vs2}, 1n+p2, q, x, fine, h, live0, room, k, m2, e2, vs, good, fl2, sum, g2, Here.top(h), e2, room, up, t2, links)))

# The rest of a list of fields
# ----------------------------

# the fields of a value that is no pair and no label are those of its constructor
def strict.view(p: Nat, v: Fl.Val, label: {Sv.Is.label(v) == False{} : Bool}, other: {Ss.Is.pair(v) == False{} : Bool}) -> {Ds.Strict.fields(p, v) == Ds.Fields.open(Fl.Val.view(v), p) : Maybe<&2, Fl.Val>}:
  match p v:
    case 0n Fl.Val.lab{+k0}:
      K.ft({Ds.Strict.fields(0n, Fl.Val.lab{k0}) == Ds.Fields.open(Fl.Val.view(Fl.Val.lab{k0}), 0n) : Maybe<&2, Fl.Val>}, label)
    case 0n Fl.Val.rfl{}:
      {==}
    case 0n Fl.Val.opq{}:
      {==}
    case 0n Fl.Val.tup{+q0, +a0, +b0}:
      K.ft({Ds.Strict.fields(0n, Fl.Val.tup{q0, a0, b0}) == Ds.Fields.open(Fl.Val.view(Fl.Val.tup{q0, a0, b0}), 0n) : Maybe<&2, Fl.Val>}, other)
    case 0n Fl.Val.ctor{+k0, +vs0}:
      {==}
    case 0n Fl.Val.nat{+n0}:
      {==}
    case 0n Fl.Val.u32{+u0}:
      {==}
    case 0n Fl.Val.word{+n0, +w0}:
      {==}
    case 0n Fl.Val.odd{+k0}:
      {==}
    case 0n Fl.Val.fun{+f0, +vs0}:
      {==}
    case 0n Fl.Val.exp{+f0, +vs0}:
      {==}
    case 0n Fl.Val.nil{}:
      {==}
    case 0n Fl.Val.con{+a0, +b0}:
      {==}
    case 1n+(+p1) Fl.Val.lab{+k0}:
      K.ft({Ds.Strict.fields(1n+p1, Fl.Val.lab{k0}) == Ds.Fields.open(Fl.Val.view(Fl.Val.lab{k0}), 1n+p1) : Maybe<&2, Fl.Val>}, label)
    case 1n+(+p1) Fl.Val.rfl{}:
      {==}
    case 1n+(+p1) Fl.Val.opq{}:
      {==}
    case 1n+(+p1) Fl.Val.tup{+q0, +a0, +b0}:
      K.ft({Ds.Strict.fields(1n+p1, Fl.Val.tup{q0, a0, b0}) == Ds.Fields.open(Fl.Val.view(Fl.Val.tup{q0, a0, b0}), 1n+p1) : Maybe<&2, Fl.Val>}, other)
    case 1n+(+p1) Fl.Val.ctor{+k0, +vs0}:
      {==}
    case 1n+(+p1) Fl.Val.nat{+n0}:
      {==}
    case 1n+(+p1) Fl.Val.u32{+u0}:
      {==}
    case 1n+(+p1) Fl.Val.word{+n0, +w0}:
      {==}
    case 1n+(+p1) Fl.Val.odd{+k0}:
      {==}
    case 1n+(+p1) Fl.Val.fun{+f0, +vs0}:
      {==}
    case 1n+(+p1) Fl.Val.exp{+f0, +vs0}:
      {==}
    case 1n+(+p1) Fl.Val.nil{}:
      {==}
    case 1n+(+p1) Fl.Val.con{+a0, +b0}:
      {==}

def ctor.call(n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Given, +live0: Ok(x, h), +room: Gc.Le(24n, Here.top(h)), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(x, h, m, Here.top(h), vs), +p2: Nat, +sum: {Nat.add(Fl.Val.length(vs), 1n+p2) == 15n : Nat}, +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), +gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +label: {Sv.Is.label(v) == False{} : Bool}, +other: {Ss.Is.pair(v) == False{} : Bool}, +hw: Ss.Here.holds(At(h, m, Here.top(h)), Re.Tree.of(v), Sv.Val.word(v, a)), +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +ev: {Fl.Val.view(v) == Some{Fl.View{k2, vs2}} : Maybe<&2, Fl.View>}, +no: {Rs.Is.one(Sv.Val.word(v, a)) == False{} : Bool},
  way: {Fields(x, n, Sv.Val.word(v, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))) == Rf.Runs(x, n, Nt.Ins.call{Sl.Rt.split(), [Rt.L(0n)], Rf.Fields.back()}, Args(Sv.Val.word(v, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), At(h, m, Here.top(h))) : Nt.Res}) -> Packed(x, h, k, Rf.Total(vs, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{k2}, vs2}), 1n+p2), Fl.Val.con{Fl.Val.lab{k2}, vs2})), Rf.Bound(x, 1n+p2), n, Fields(x, n, Sv.Val.word(v, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)))):
  match n way:
    case 0n w0:
      Inl{(w0, {==})}
    case 1n+(+q) +w1:
      +some = K.le.trans(Fl.Val.length(vs), 1n+Fl.Val.length(vs), 15n, K.le.succ(Fl.Val.length(vs), Fl.Val.length(vs), K.le.refl(Fl.Val.length(vs))), Rf.few.of(Fl.Val.length(vs), p2, sum))
      ctor.after(q, x, fine, h, live0, room, k, m, vs, good, some, k2, vs2, (%ev : Ss.T(Sg.Fields.good(_)); Sg.view.good(v, gv)), p2, sum, Sv.Val.word(v, a), w1, gone.run(x, fine, h, live0, room, m, vs, good, some, fl, v, a, term, gv, other, hw, k2, vs2, ev, no, q))

def open.if(+x: Ss.Fix, +n: Nat, +b: Bool, +w: Nt.Wd, +a: Nat, +i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +c: Ss.Here, known: Sk.Is.known(w), ex: {Nt.Test.run(Nt.Test.exact{Sl.Name.leaf(), 1n}, Sk.Seen(Sl.Tree.leaf{}, w), Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) ->
  {Rf.Runs(x, n, Rf.Fields.open(), Args(w, a, i, k, d), c) == Rf.Runs(x, n, Sr.Pick(b, Rf.Fields.free(), Rf.Fields.call()), Args(w, a, i, k, d), c) : Nt.Res}:
  +ls = Args(w, a, i, k, d)
  Sr.run.if(n, b, Nt.Test.exact{Sl.Name.leaf(), 1n}, Sl.Exp.tree(Rt.L(0n)), Sl.Exp.any(), Rf.Fields.free(), Rf.Fields.call(), ls, Ss.Here.state(c), Ss.Fix.fs(x),
    Rk.test.one(c, Nt.Test.exact{Sl.Name.leaf(), 1n}, Sl.Exp.tree(Rt.L(0n)), ls, Sk.Seen(Sl.Tree.leaf{}, w), b, Sk.seen.exp(Sl.Tree.leaf{}, c, Rt.L(0n), ls, w, Rk.exp.loc(c, 0n, ls, w, {==}), known), ex))

# a word that the test for a leaf does not take is no flat array of one element
def one.arr(k0: Nat, +a0: Nat, +s0: Nat, +u0: Bool, ex: {Nt.Test.run(Nt.Test.exact{Sl.Name.leaf(), 1n}, Sk.Seen(Sl.Tree.leaf{}, Nt.Wd.arr{a0, s0, k0, u0}), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}) -> {Rs.Is.one(Nt.Wd.arr{a0, s0, k0, u0}) == False{} : Bool}:
  match k0 ex:
    case 0n e:
      K.some.inj(Bool, True{}, False{}, e)
    case 1n+_ _:
      {==}

def one.arrs(+w: Nt.Wd, +ex: {Nt.Test.run(Nt.Test.exact{Sl.Name.leaf(), 1n}, Sk.Seen(Sl.Tree.leaf{}, w), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, o: Hp.Ex(Nat, a => Hp.Ex(Nat, s => Hp.Ex(Nat, k => Hp.Ex(Bool, u => {w == Nt.Wd.arr{a, s, k, u} : Nt.Wd}))))) -> {Rs.Is.one(w) == False{} : Bool}:
  (+a0, (+s0, (+k0, (+u0, e0)))) = o
  +e = {e0 : {w == Nt.Wd.arr{a0, s0, k0, u0} : Nt.Wd}}
  %Equal.sym(Nt.Wd, w, Nt.Wd.arr{a0, s0, k0, u0}, e) : {Rs.Is.one(_) == False{} : Bool}
  one.arr(k0, a0, s0, u0, (%e : {Nt.Test.run(Nt.Test.exact{Sl.Name.leaf(), 1n}, Sk.Seen(Sl.Tree.leaf{}, _), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}; ex))

def one.no(r: Bool, +w: Nt.Wd, er: {Sk.Wd.is_arr(w) == r : Bool}, +ex: {Nt.Test.run(Nt.Test.exact{Sl.Name.leaf(), 1n}, Sk.Seen(Sl.Tree.leaf{}, w), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}) -> {Rs.Is.one(w) == False{} : Bool}:
  match r er:
    case True{} yes:
      one.arrs(w, ex, Rf.arr.no(w, yes))
    case False{} no:
      Rf.not.one(w, no)

# a leaf gives odd{}; Rt.split makes the pairs of any other constructor
def ctor.run(b: Bool, +n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Given, +live0: Ok(x, h), +room: Gc.Le(24n, Here.top(h)), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(x, h, m, Here.top(h), vs), +p2: Nat, +sum: {Nat.add(Fl.Val.length(vs), 1n+p2) == 15n : Nat}, +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), +gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +label: {Sv.Is.label(v) == False{} : Bool}, +other: {Ss.Is.pair(v) == False{} : Bool}, +hw: Ss.Here.holds(At(h, m, Here.top(h)), Re.Tree.of(v), Sv.Val.word(v, a)), +k2: List<&2, Word(8n)>, +vs2: Fl.Val, +ev: {Fl.Val.view(v) == Some{Fl.View{k2, vs2}} : Maybe<&2, Fl.View>}
  +known: Sk.Is.known(Sv.Val.word(v, a)), +ex: {Nt.Test.run(Nt.Test.exact{Sl.Name.leaf(), 1n}, Sk.Seen(Sl.Tree.leaf{}, Sv.Val.word(v, a)), Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>},
  way: {Fields(x, n, Sv.Val.word(v, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))) == Rf.Runs(x, n, Rf.Fields.open(), Args(Sv.Val.word(v, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), At(h, m, Here.top(h))) : Nt.Res}) -> Packed(x, h, k, Rf.Total(vs, Bool.pick(Maybe<&2, Fl.Val>, b, None{}, Fl.Fields.ctor(Nat.is_le(Fl.Val.length(Fl.Val.con{Fl.Val.lab{k2}, vs2}), 1n+p2), Fl.Val.con{Fl.Val.lab{k2}, vs2}))), Rf.Bound(x, 1n+p2), n, Fields(x, n, Sv.Val.word(v, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)))):
  match b ex:
    case True{} +ex1:
      odd.packed(n, x, fine, h, live0, room, k, m, Here.top(h), vs, good, fl, Rf.Bound(x, 1n+p2), Fields(x, n, Sv.Val.word(v, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))), Equal.trans(Nt.Res, Fields(x, n, Sv.Val.word(v, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))), Rf.Runs(x, n, Rf.Fields.open(), Args(Sv.Val.word(v, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), At(h, m, Here.top(h))), Nt.Res.ret{Nt.Wd.odd{k}, Ss.Here.state(At(h, m, Here.top(h)))}, way,
        Equal.trans(Nt.Res, Rf.Runs(x, n, Rf.Fields.open(), Args(Sv.Val.word(v, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), At(h, m, Here.top(h))), Rf.Runs(x, n, Rf.Fields.free(), Args(Sv.Val.word(v, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), At(h, m, Here.top(h))), Nt.Res.ret{Nt.Wd.odd{k}, Ss.Here.state(At(h, m, Here.top(h)))}, open.if(x, n, True{}, Sv.Val.word(v, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)), known, ex1),
          Equal.trans(Nt.Res, Rf.Runs(x, n, Rf.Fields.free(), Args(Sv.Val.word(v, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), At(h, m, Here.top(h))), Rf.Runs(x, n, Rt.Ins.odd(), Args(Sv.Val.word(v, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), At(h, m, Here.top(h))), Nt.Res.ret{Nt.Wd.odd{k}, Ss.Here.state(At(h, m, Here.top(h)))}, Rf.num.if(x, n, False{}, 5n, 1n, 0n, Rf.Fields.arr(), Rt.Ins.odd(), Args(Sv.Val.word(v, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), At(h, m, Here.top(h)), {==}, {==}), odd.run(x, n, Sv.Val.word(v, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)))))))
    case False{} +ex1:
      ctor.call(n, x, fine, h, live0, room, k, m, vs, good, fl, p2, sum, v, a, term, gv, label, other, hw, k2, vs2, ev, one.no(Sk.Wd.is_arr(Sv.Val.word(v, a)), Sv.Val.word(v, a), {==}, ex1), Equal.trans(Nt.Res, Fields(x, n, Sv.Val.word(v, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))), Rf.Runs(x, n, Rf.Fields.open(), Args(Sv.Val.word(v, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), At(h, m, Here.top(h))), Rf.Runs(x, n, Rf.Fields.call(), Args(Sv.Val.word(v, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{})), At(h, m, Here.top(h))), way, open.if(x, n, False{}, Sv.Val.word(v, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)), known, ex1)))

def other.more(c: Maybe<&2, Fl.View>, +n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Given, +live0: Ok(x, h), +room: Gc.Le(24n, Here.top(h)), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(x, h, m, Here.top(h), vs), +p2: Nat, +sum: {Nat.add(Fl.Val.length(vs), 1n+p2) == 15n : Nat}, +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), +gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +label: {Sv.Is.label(v) == False{} : Bool}, +other: {Ss.Is.pair(v) == False{} : Bool}, +hw: Ss.Here.holds(At(h, m, Here.top(h)), Re.Tree.of(v), Sv.Val.word(v, a)), +ev: {Fl.Val.view(v) == c : Maybe<&2, Fl.View>}, +h1: {Nt.Test.run(Nt.Test.lab{Rf.Unit.name()}, Sv.Val.word(v, a), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>},
  +ex: {Nt.Test.run(Nt.Test.exact{Sl.Name.leaf(), 1n}, Sk.Seen(Sl.Tree.leaf{}, Sv.Val.word(v, a)), Nt.Wd.none{}) == Some{Ds.View.leaf(c)} : Maybe<&2, Bool>},
  h5: {Nt.Test.run(Nt.Test.is_ctor{}, Sv.Val.word(v, a), Nt.Wd.none{}) == Some{Rf.Is.some(c)} : Maybe<&2, Bool>}) -> Packed(x, h, k, Rf.Total(vs, Ds.Fields.open(c, 1n+p2)), Rf.Bound(x, 1n+p2), n, Fields(x, n, Sv.Val.word(v, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)))):
  match c ex h5:
    case None{} _ g5:
      odd.packed(n, x, fine, h, live0, room, k, m, Here.top(h), vs, good, fl, Rf.Bound(x, 1n+p2), Fields(x, n, Sv.Val.word(v, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))), fields.none(x, n, Sv.Val.word(v, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)), h1, M.ne.lt(Fl.Val.length(vs), 15n, Rf.few.of(Fl.Val.length(vs), p2, sum)), Rf.quan.no(v, Bk.Quan.Q1{}, a, term, other), Rf.quan.no(v, Bk.Quan.Q2{}, a, term, other), g5))
    case Some{Fl.View{+k2, +vs2}} +ex1 g5:
      %Equal.sym(Bool, Nat.is_lt(Fl.Val.length(vs2), 1n+p2), Nat.is_le(1n+Fl.Val.length(vs2), 1n+p2), Rf.lt.is(Fl.Val.length(vs2), 1n+p2)) : Packed(x, h, k, Rf.Total(vs, Bool.pick(Maybe<&2, Fl.Val>, Ds.View.leaf(Some{Fl.View{k2, vs2}}), None{}, Fl.Fields.ctor(_, Fl.Val.con{Fl.Val.lab{k2}, vs2}))), Rf.Bound(x, 1n+p2), n, Fields(x, n, Sv.Val.word(v, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))))
      ctor.run(Ds.View.leaf(Some{Fl.View{k2, vs2}}), n, x, fine, h, live0, room, k, m, vs, good, fl, p2, sum, v, a, term, gv, label, other, hw, k2, vs2, ev, Sk.known(v, a, term), ex1, fields.ctor(x, n, Sv.Val.word(v, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)), h1, M.ne.lt(Fl.Val.length(vs), 15n, Rf.few.of(Fl.Val.length(vs), p2, sum)), Rf.quan.no(v, Bk.Quan.Q1{}, a, term, other), Rf.quan.no(v, Bk.Quan.Q2{}, a, term, other), g5))

# no field fits
def open.zero(b: Bool, +vs: Fl.Val) -> {Bool.pick(Maybe<&2, Fl.Val>, b, None{}, Fl.Fields.ctor(False{}, vs)) == None{} : Maybe<&2, Fl.Val>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def open.full(c: Maybe<&2, Fl.View>) -> {None{} == Ds.Fields.open(c, 0n) : Maybe<&2, Fl.Val>}:
  match c:
    case None{}:
      {==}
    case Some{Fl.View{+k2, +vs2}}:
      %Equal.sym(Bool, Nat.is_lt(Fl.Val.length(vs2), 0n), False{}, Rf.lt.zero(Fl.Val.length(vs2))) : {None{} == Bool.pick(Maybe<&2, Fl.Val>, Ds.View.leaf(Some{Fl.View{k2, vs2}}), None{}, Fl.Fields.ctor(_, Fl.Val.con{Fl.Val.lab{k2}, vs2})) : Maybe<&2, Fl.Val>}
      Equal.sym(Maybe<&2, Fl.Val>, Bool.pick(Maybe<&2, Fl.Val>, Ds.View.leaf(Some{Fl.View{k2, vs2}}), None{}, Fl.Fields.ctor(False{}, Fl.Val.con{Fl.Val.lab{k2}, vs2})), None{}, open.zero(Ds.View.leaf(Some{Fl.View{k2, vs2}}), Fl.Val.con{Fl.Val.lab{k2}, vs2}))

# the test for a leaf
def and.swap(a: Bool, b: Bool) -> {Bool.and(a, b) == Bool.and(b, a) : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def exact.leaf(+v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v))) -> {Nt.Test.run(Nt.Test.exact{Sl.Name.leaf(), 1n}, Sk.Seen(Sl.Tree.leaf{}, Sv.Val.word(v, a)), Nt.Wd.none{}) == Some{Ds.View.leaf(Fl.Val.view(v))} : Maybe<&2, Bool>}:
  %and.swap(Nt.Label.is(Sv.View.label(Fl.Val.view(v)), Sl.Name.leaf()), Nat.is_eq(1n, Sv.View.count(Fl.Val.view(v)))) : {Nt.Test.run(Nt.Test.exact{Sl.Name.leaf(), 1n}, Sk.Seen(Sl.Tree.leaf{}, Sv.Val.word(v, a)), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}
  Sk.test.exact(v, Sl.Name.leaf(), 1n, a, term)

def other.at(p: Nat, c: Maybe<&2, Fl.View>, +n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Given, +live0: Ok(x, h), +room: Gc.Le(24n, Here.top(h)), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(x, h, m, Here.top(h), vs), +sum: {Nat.add(Fl.Val.length(vs), p) == 15n : Nat}, +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), +gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +label: {Sv.Is.label(v) == False{} : Bool}, +other: {Ss.Is.pair(v) == False{} : Bool}, +hw: Ss.Here.holds(At(h, m, Here.top(h)), Re.Tree.of(v), Sv.Val.word(v, a)), +ev: {Fl.Val.view(v) == c : Maybe<&2, Fl.View>}) -> Packed(x, h, k, Rf.Total(vs, Ds.Fields.open(c, p)), Rf.Bound(x, p), n, Fields(x, n, Sv.Val.word(v, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)))):
  match p c:
    case 0n +c1:
      +h1 = Equal.trans(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.lab{Rf.Unit.name()}, Sv.Val.word(v, a), Nt.Wd.none{}), Some{Sv.Is.lab(v, Rf.Unit.name())}, Some{False{}}, Sv.test.lab(v, Rf.Unit.name(), a, Nt.Wd.none{}, term), Equal.cong(Bool, Maybe<&2, Bool>, b => Some{b}, Sv.Is.lab(v, Rf.Unit.name()), False{}, Rf.lab.no(v, Rf.Unit.name(), label)))
      %open.full(c1) : Packed(x, h, k, Rf.Total(vs, _), Rf.Bound(x, 0n), n, Fields(x, n, Sv.Val.word(v, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))))
      odd.packed(n, x, fine, h, live0, room, k, m, Here.top(h), vs, good, fl, Rf.Bound(x, 0n), Fields(x, n, Sv.Val.word(v, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))), fields.full(x, n, Sv.Val.word(v, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)), h1, Rf.full.of(Fl.Val.length(vs), sum)))
    case 1n+(+p2) +c1:
      +h1 = Equal.trans(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.lab{Rf.Unit.name()}, Sv.Val.word(v, a), Nt.Wd.none{}), Some{Sv.Is.lab(v, Rf.Unit.name())}, Some{False{}}, Sv.test.lab(v, Rf.Unit.name(), a, Nt.Wd.none{}, term), Equal.cong(Bool, Maybe<&2, Bool>, b => Some{b}, Sv.Is.lab(v, Rf.Unit.name()), False{}, Rf.lab.no(v, Rf.Unit.name(), label)))
      +h5 = Equal.trans(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.is_ctor{}, Sv.Val.word(v, a), Nt.Wd.none{}), Some{Sv.Is.ctor(v)}, Some{Rf.Is.some(c1)}, Sv.test.is_ctor(v, a, Nt.Wd.none{}, term),
        Equal.cong(Bool, Maybe<&2, Bool>, b => Some{b}, Sv.Is.ctor(v), Rf.Is.some(c1), Equal.trans(Bool, Sv.Is.ctor(v), Rf.Is.some(Fl.Val.view(v)), Rf.Is.some(c1), Rf.ctor.view(v, term), Equal.cong(Maybe<&2, Fl.View>, Bool, o => Rf.Is.some(o), Fl.Val.view(v), c1, ev))))
      other.more(c1, n, x, fine, h, live0, room, k, m, vs, good, fl, p2, sum, v, a, term, gv, label, other, hw, ev, h1, (%ev : {Nt.Test.run(Nt.Test.exact{Sl.Name.leaf(), 1n}, Sk.Seen(Sl.Tree.leaf{}, Sv.Val.word(v, a)), Nt.Wd.none{}) == Some{Ds.View.leaf(_)} : Maybe<&2, Bool>}; exact.leaf(v, a, term)), h5)

# the label at the end of the pairs
def lab.run(b: Bool, p: Nat, +n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Given, +live0: Ok(x, h), +room: Gc.Le(24n, Here.top(h)), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(x, h, m, Here.top(h), vs), +sum: {Nat.add(Fl.Val.length(vs), p) == 15n : Nat}, +k0: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(k0, Rf.Unit.name()) == b : Bool}) -> Packed(x, h, k, Rf.Total(vs, Fl.Fields.end(b)), Rf.Bound(x, p), n, Fields(x, n, Nt.Wd.lab{k0}, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)))):
  match b p:
    case True{} +p0:
      end.run(n, x, fine, h, live0, room, k, m, Here.top(h), vs, good, fl, Rf.all.of(Fl.Val.length(vs), p0, sum), Rf.Bound(x, p0), Nt.Wd.lab{k0}, Equal.cong(Bool, Maybe<&2, Bool>, o => Some{o}, Sd.Name.is_eq(k0, Rf.Unit.name()), True{}, e))
    case False{} 0n:
      odd.packed(n, x, fine, h, live0, room, k, m, Here.top(h), vs, good, fl, Rf.Bound(x, 0n), Fields(x, n, Nt.Wd.lab{k0}, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))), fields.full(x, n, Nt.Wd.lab{k0}, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)), Equal.cong(Bool, Maybe<&2, Bool>, o => Some{o}, Sd.Name.is_eq(k0, Rf.Unit.name()), False{}, e), Rf.full.of(Fl.Val.length(vs), sum)))
    case False{} 1n+(+p2):
      odd.packed(n, x, fine, h, live0, room, k, m, Here.top(h), vs, good, fl, Rf.Bound(x, 1n+p2), Fields(x, n, Nt.Wd.lab{k0}, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))), fields.none(x, n, Nt.Wd.lab{k0}, Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)), Equal.cong(Bool, Maybe<&2, Bool>, o => Some{o}, Sd.Name.is_eq(k0, Rf.Unit.name()), False{}, e), M.ne.lt(Fl.Val.length(vs), 15n, Rf.few.of(Fl.Val.length(vs), p2, sum)), {==}, {==}, {==}))

# LAW: Rt.fields gives the constructor of the fields vs and of those that the pairs of v hold
def fields.at(p: Nat, v: Fl.Val, +a: Sv.Ad, +n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Given, +live0: Ok(x, h), +room: Gc.Le(24n, Here.top(h)), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +fl: Filled(x, h, m, Here.top(h), vs), +sum: {Nat.add(Fl.Val.length(vs), p) == 15n : Nat}, +term: Ss.T(Fl.Val.is_term(v)), +gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +hw: Ss.Here.holds(At(h, m, Here.top(h)), Re.Tree.of(v), Sv.Val.word(v, a))) -> Packed(x, h, k, Rf.Total(vs, Ds.Strict.fields(p, v)), Rf.Bound(x, p), n, Fields(x, n, Sv.Val.word(v, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)))):
  match p v:
    case 0n Fl.Val.lab{+k0}:
      lab.run(Sd.Name.is_eq(k0, Rf.Unit.name()), 0n, n, x, fine, h, live0, room, k, m, vs, good, fl, sum, k0, {==})
    case 1n+(+p1) Fl.Val.lab{+k0}:
      lab.run(Sd.Name.is_eq(k0, Rf.Unit.name()), 1n+p1, n, x, fine, h, live0, room, k, m, vs, good, fl, sum, k0, {==})
    case 0n Fl.Val.tup{+q0, +a0, +b0}:
      odd.packed(n, x, fine, h, live0, room, k, m, Here.top(h), vs, good, fl, Rf.Bound(x, 0n), Fields(x, n, Sv.Val.word(Fl.Val.tup{q0, a0, b0}, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))), fields.full(x, n, Sv.Val.word(Fl.Val.tup{q0, a0, b0}, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)), {==}, Rf.full.of(Fl.Val.length(vs), sum)))
    case 1n+(+p1) Fl.Val.tup{Bk.Quan.Q0{}, +a0, +b0}:
      odd.packed(n, x, fine, h, live0, room, k, m, Here.top(h), vs, good, fl, Rf.Bound(x, 1n+p1), Fields(x, n, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q0{}, a0, b0}, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))), fields.none(x, n, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q0{}, a0, b0}, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)), {==}, M.ne.lt(Fl.Val.length(vs), 15n, Rf.few.of(Fl.Val.length(vs), p1, sum)), {==}, {==}, {==}))
    case 1n+(+p1) Fl.Val.tup{Bk.Quan.Q1{}, +a0, +b0}:
      %Rf.total.map(Ds.Strict.fields(p1, b0), vs, a0, good) : Packed(x, h, k, _, Rf.Bound(x, 1n+p1), n, Fields(x, n, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0}, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))))
      pair.step(n, x, fine, h, live0, room, k, m, vs, good, fl, Rf.few.of(Fl.Val.length(vs), p1, sum), Bk.Quan.Q1{}, a0, b0, Rf.tup.a(a0, b0, gv), Rf.tup.ga(a0, b0, gv), Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0}, a), hw, Rf.Bound(x, p1), Rf.Total(Fl.Val.snoc(vs, a0), Ds.Strict.fields(p1, b0)),
        fields.one(x, n, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0}, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)), {==}, M.ne.lt(Fl.Val.length(vs), 15n, Rf.few.of(Fl.Val.length(vs), p1, sum)), {==}),
        +q => +m2 => +t2 => +h2 => +fl2 => Rf.by.word(b0, t2, At(h, m2, Here.top(h)), w => Packed(x, h, k, Rf.Total(Fl.Val.snoc(vs, a0), Ds.Strict.fields(p1, b0)), Rf.Bound(x, p1), q, Fields(x, q, w, Place(), Fl.Val.length(Fl.Val.snoc(vs, a0)), k, Fl.Val.is_data.go(Fl.Val.snoc(vs, a0), True{}), At(h, m2, Here.top(h)))), Sv.tree.word(Re.Tree.of(b0), At(h, m2, Here.top(h)), t2, Sp.tree.value(b0), h2), h2,
          +j => +hj => fields.at(p1, b0, j, q, x, fine, h, live0, room, k, m2, Fl.Val.snoc(vs, a0), Rf.snoc.good(vs, a0, good, K.and.i(Fl.Val.is_term(a0) && Re.Val.is_good(a0, Re.Place.value{}), True{}, K.and.i(Fl.Val.is_term(a0), Re.Val.is_good(a0, Re.Place.value{}), Rf.tup.a(a0, b0, gv), Rf.tup.ga(a0, b0, gv)), {==})), fl2, Rf.sum.next(vs, a0, good, p1, sum), Rf.tup.b(a0, b0, gv), Rf.tup.gb(a0, b0, gv), hj)))
    case 1n+(+p1) Fl.Val.tup{Bk.Quan.Q2{}, +a0, +b0}:
      odd.packed(n, x, fine, h, live0, room, k, m, Here.top(h), vs, good, fl, Rf.Bound(x, 1n+p1), Fields(x, n, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q2{}, a0, b0}, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))), fields.two(x, n, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q2{}, a0, b0}, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)), {==}, M.ne.lt(Fl.Val.length(vs), 15n, Rf.few.of(Fl.Val.length(vs), p1, sum)), {==}, {==}, {==}))
    case +p0 Fl.Val.rfl{}:
      %Equal.sym(Maybe<&2, Fl.Val>, Ds.Strict.fields(p0, Fl.Val.rfl{}), Ds.Fields.open(Fl.Val.view(Fl.Val.rfl{}), p0), strict.view(p0, Fl.Val.rfl{}, {==}, {==})) : Packed(x, h, k, Rf.Total(vs, _), Rf.Bound(x, p0), n, Fields(x, n, Sv.Val.word(Fl.Val.rfl{}, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))))
      other.at(p0, Fl.Val.view(Fl.Val.rfl{}), n, x, fine, h, live0, room, k, m, vs, good, fl, sum, Fl.Val.rfl{}, a, term, gv, {==}, {==}, hw, {==})
    case +p0 Fl.Val.opq{}:
      %Equal.sym(Maybe<&2, Fl.Val>, Ds.Strict.fields(p0, Fl.Val.opq{}), Ds.Fields.open(Fl.Val.view(Fl.Val.opq{}), p0), strict.view(p0, Fl.Val.opq{}, {==}, {==})) : Packed(x, h, k, Rf.Total(vs, _), Rf.Bound(x, p0), n, Fields(x, n, Sv.Val.word(Fl.Val.opq{}, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))))
      other.at(p0, Fl.Val.view(Fl.Val.opq{}), n, x, fine, h, live0, room, k, m, vs, good, fl, sum, Fl.Val.opq{}, a, term, gv, {==}, {==}, hw, {==})
    case +p0 Fl.Val.ctor{+k0, +vs0}:
      %Equal.sym(Maybe<&2, Fl.Val>, Ds.Strict.fields(p0, Fl.Val.ctor{k0, vs0}), Ds.Fields.open(Fl.Val.view(Fl.Val.ctor{k0, vs0}), p0), strict.view(p0, Fl.Val.ctor{k0, vs0}, {==}, {==})) : Packed(x, h, k, Rf.Total(vs, _), Rf.Bound(x, p0), n, Fields(x, n, Sv.Val.word(Fl.Val.ctor{k0, vs0}, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))))
      other.at(p0, Fl.Val.view(Fl.Val.ctor{k0, vs0}), n, x, fine, h, live0, room, k, m, vs, good, fl, sum, Fl.Val.ctor{k0, vs0}, a, term, gv, {==}, {==}, hw, {==})
    case +p0 Fl.Val.nat{+n0}:
      %Equal.sym(Maybe<&2, Fl.Val>, Ds.Strict.fields(p0, Fl.Val.nat{n0}), Ds.Fields.open(Fl.Val.view(Fl.Val.nat{n0}), p0), strict.view(p0, Fl.Val.nat{n0}, {==}, {==})) : Packed(x, h, k, Rf.Total(vs, _), Rf.Bound(x, p0), n, Fields(x, n, Sv.Val.word(Fl.Val.nat{n0}, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))))
      other.at(p0, Fl.Val.view(Fl.Val.nat{n0}), n, x, fine, h, live0, room, k, m, vs, good, fl, sum, Fl.Val.nat{n0}, a, term, gv, {==}, {==}, hw, {==})
    case +p0 Fl.Val.u32{+u0}:
      %Equal.sym(Maybe<&2, Fl.Val>, Ds.Strict.fields(p0, Fl.Val.u32{u0}), Ds.Fields.open(Fl.Val.view(Fl.Val.u32{u0}), p0), strict.view(p0, Fl.Val.u32{u0}, {==}, {==})) : Packed(x, h, k, Rf.Total(vs, _), Rf.Bound(x, p0), n, Fields(x, n, Sv.Val.word(Fl.Val.u32{u0}, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))))
      other.at(p0, Fl.Val.view(Fl.Val.u32{u0}), n, x, fine, h, live0, room, k, m, vs, good, fl, sum, Fl.Val.u32{u0}, a, term, gv, {==}, {==}, hw, {==})
    case +p0 Fl.Val.word{+n0, +w0}:
      %Equal.sym(Maybe<&2, Fl.Val>, Ds.Strict.fields(p0, Fl.Val.word{n0, w0}), Ds.Fields.open(Fl.Val.view(Fl.Val.word{n0, w0}), p0), strict.view(p0, Fl.Val.word{n0, w0}, {==}, {==})) : Packed(x, h, k, Rf.Total(vs, _), Rf.Bound(x, p0), n, Fields(x, n, Sv.Val.word(Fl.Val.word{n0, w0}, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))))
      other.at(p0, Fl.Val.view(Fl.Val.word{n0, w0}), n, x, fine, h, live0, room, k, m, vs, good, fl, sum, Fl.Val.word{n0, w0}, a, term, gv, {==}, {==}, hw, {==})
    case +p0 Fl.Val.odd{+k0}:
      K.ff(Packed(x, h, k, Rf.Total(vs, Ds.Strict.fields(p0, Fl.Val.odd{k0})), Rf.Bound(x, p0), n, Fields(x, n, Sv.Val.word(Fl.Val.odd{k0}, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)))), term)
    case +p0 Fl.Val.fun{+f0, +vs0}:
      %Equal.sym(Maybe<&2, Fl.Val>, Ds.Strict.fields(p0, Fl.Val.fun{f0, vs0}), Ds.Fields.open(Fl.Val.view(Fl.Val.fun{f0, vs0}), p0), strict.view(p0, Fl.Val.fun{f0, vs0}, {==}, {==})) : Packed(x, h, k, Rf.Total(vs, _), Rf.Bound(x, p0), n, Fields(x, n, Sv.Val.word(Fl.Val.fun{f0, vs0}, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))))
      other.at(p0, Fl.Val.view(Fl.Val.fun{f0, vs0}), n, x, fine, h, live0, room, k, m, vs, good, fl, sum, Fl.Val.fun{f0, vs0}, a, term, gv, {==}, {==}, hw, {==})
    case +p0 Fl.Val.exp{+f0, +vs0}:
      %Equal.sym(Maybe<&2, Fl.Val>, Ds.Strict.fields(p0, Fl.Val.exp{f0, vs0}), Ds.Fields.open(Fl.Val.view(Fl.Val.exp{f0, vs0}), p0), strict.view(p0, Fl.Val.exp{f0, vs0}, {==}, {==})) : Packed(x, h, k, Rf.Total(vs, _), Rf.Bound(x, p0), n, Fields(x, n, Sv.Val.word(Fl.Val.exp{f0, vs0}, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h))))
      other.at(p0, Fl.Val.view(Fl.Val.exp{f0, vs0}), n, x, fine, h, live0, room, k, m, vs, good, fl, sum, Fl.Val.exp{f0, vs0}, a, term, gv, {==}, {==}, hw, {==})
    case +p0 Fl.Val.nil{}:
      K.ff(Packed(x, h, k, Rf.Total(vs, Ds.Strict.fields(p0, Fl.Val.nil{})), Rf.Bound(x, p0), n, Fields(x, n, Sv.Val.word(Fl.Val.nil{}, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)))), term)
    case +p0 Fl.Val.con{+a0, +b0}:
      K.ff(Packed(x, h, k, Rf.Total(vs, Ds.Strict.fields(p0, Fl.Val.con{a0, b0})), Rf.Bound(x, p0), n, Fields(x, n, Sv.Val.word(Fl.Val.con{a0, b0}, a), Place(), Fl.Val.length(vs), k, Fl.Val.is_data.go(vs, True{}), At(h, m, Here.top(h)))), term)
